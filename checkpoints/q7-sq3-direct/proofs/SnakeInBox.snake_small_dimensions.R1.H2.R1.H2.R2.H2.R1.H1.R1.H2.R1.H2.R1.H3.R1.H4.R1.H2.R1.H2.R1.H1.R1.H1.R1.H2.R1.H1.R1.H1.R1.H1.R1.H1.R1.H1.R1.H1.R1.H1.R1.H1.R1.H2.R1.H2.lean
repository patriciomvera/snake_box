import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (leaf 43432789794823) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465)))) (.fork (.fork (leaf 114909770817679) (leaf 97316510998665)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346057) (leaf 48929945329673)))))) (.fork (.fork (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 88520954929289) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31338833158153))) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 61026049810471)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 105015105904783) (.fork (leaf 131403384938639) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 31339638464533)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 35738221912093)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 1630279)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 48933166964745))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57730333745161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518730313922) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 114912858267791) (leaf 122609573945487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405666967695) (leaf 113813078204559)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 114912858284177)) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 134704470319301)) (.fork (leaf 134704470319253) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 122609976631495) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 66528306044981) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543))) (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 2039929) (.fork (leaf 66528305946681) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554745) (.fork (leaf 141303956283625) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227385) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4407703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4407751) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4522455)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 37716295688))))) (.fork (.fork (.fork (leaf 37984780302) (leaf 38521847846)) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39058980934)))) (.fork (.fork (leaf 39193231434) (.fork (leaf 39730249820) (leaf 40133034092))) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5046879) (leaf 42149421623)) (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985)))) (.fork (.fork (leaf 5456447) (leaf 5472915)) (.fork (leaf 5538459) (.fork (leaf 5554845) (leaf 5620291))))) (.fork (.fork (.fork (leaf 46176444995) (leaf 46310679107)) (.fork (leaf 5702319) (.fork (leaf 5718705) (leaf 47116083781)))) (.fork (.fork (leaf 47518786119) (.fork (leaf 5800635) (leaf 47921488455))) (.fork (leaf 48324190793) (.fork (leaf 5931723) (leaf 5980881)))))) (.fork (.fork (.fork (.fork (leaf 6013653) (leaf 6062811)) (.fork (leaf 6095583) (.fork (leaf 6144741) (leaf 6177513)))) (.fork (.fork (leaf 6226671) (.fork (leaf 51143107153) (leaf 6259443))) (.fork (leaf 6308601) (.fork (leaf 6324987) (leaf 6341373))))) (.fork (.fork (.fork (leaf 6390531) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6570777) (leaf 6587163))) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x317bb748cc5eee32d7199a13200a641daac5ee8f17717ba14c80ed485a4c61162f7453301ce00ea80779077b03dac1eec07be318017965117c62f742d203c5dc5eee30803b5210f8172c049c717ba257814cc0738039d01d501d560779077b03dac0f6c0f7603df03df89abe8614ba5562f7453301ce00ea8077907b583dd80f7d2cbac5ee8a66039c01de41dec07b607bb01ef80b496676c5de8e5e074b01de80f02078630b105c3af7ac10050938e2bf440f8104010fc04ae03960397c0e72073c03a103a381d1e6162045f18b49086062d6421f0396d0e6484c8029617c22ef641cf90b4c599d23e98732832301690b33a5d0e072da14c8c584e2c1430701cc9279a8d6a466701ac46c4cdab9a7155e56bcdf0afa05cb4fb3b15e21d600f8b7c72178c8652711fa17a817ac0c5e062f818c00c640cab032b01d140ec0076207d598900b5726266426302638131e04c8054d82a7c0aa21415476fa33d919ee867c4667019a00cd40674034301a400cec0d270334989f90860626a03c8a10f86a368f9b46cda1b413c1e05a623dc21b380da20b7b038d038f81b9c072414f9844509e30e06a1ecd04006d5c819180a645e7707cda1698c4da8b7b02df189b10c1c500003c8a3d5961442ba513cd47d00f235ab905bdacb5876fa1e45087c06151f3705a41ef621838c4c2858eab435ab903e8a79681f368791430a18911087c21fe443d0366d0da08da7436701b440da80dbe070381c241c340e3e070781c901c5c11140b5cb6ae40a6205c8b3fb5ab92bb9b56d916f721720a121e46c388623c4284e15c82d216e0cbe5861d6311821d000eb80f860838a3b6d1accda971e3d0400449bb6ae4c408880f0204821fc08800947072b81d040e8c0e5a473db6ed516f607316f9a98870904b881ab57221fe443d0366d0da08da7436701b440da80dbe070381c241c340e3e070781c901c5c111408170d12d0a6259fd073f355cd29641918c39261ff43ab01ed30e5587dd1d4e0769478b321a10a580cce034c9bf4addaa2decc3da61eb4218187c1b7313f36ba1c07654ea547f483b0974383b856ae4c3c68eba03acb79dd0ab4482512978eb6ad5c974380ed8876e03b2b79ddbe620a4f02ad014c414be0ecf6b5d8768820022f19b572081702670267809a0072e03a503a5c0ef00effb6b15d0e1dad08d7072b83aa81d765d0e0e930401424e2246cc33c846e046f025681cae0e97075503aec1d8c61622d5c82668c3428b4702d2816981d6e875a421f014c8172c092e4370a371d0dc886ce06d301b501c4e0e46038301c8a65dd66740c8c6166bb950ca64323014c8c2e6865a03a301d840f0a0f7b03e403ea8c2c408be04cd01690b33a58b345bd81e49c31261640f9d0afa021f13e190c1c13cd5bff235a91c7c8722466701b380da806b106cd81b940dc834d31d2483d5d1eced63a249d384184cd18585172e0741075d01e000f740f8730b103c7d0b48599d30b2a2e5af83c1f31bcac84308fdd0552bd2b5f1d308f83c6d0b4c615a42a903c7af4ac1dc4b572078c074d01cc41e2c0f1e2cce979b1ae74df5c0218010f00874351b45bd816f81b368d9e43682369d920c4f1843670367c0da206d4280001b840dd2071a071f039381bbe06f6038801c781b9c06f10392038b80f129114303517bdc0f14b98542c701668b60c49366d86813d0962e528e0fe521e21a2260541140f0bc66d5c81424c070898e04c782a6c153e05511a979843917ae0e7603da03e18b2bc85a6b33b040045e338264c20684ce04cf01cb80e94077802782c958a0ac1001126edab9306da21fc0880044104a3839ed0b4c51d445bd93c61a0000e6a6b34839990a185e45421e010e86a36c15a06cda36790da08da743670367c0da206d4037081ba41c7c0e4e038801c90b60c0e7e68914cf782d2024dd0ca4dab92caea29a814d60ea707b734751bb9c0b7b278c340001e8ee0c36989226a8280690cf421b030ec13ccb216c13707b868d6146500f28e09b433403438c154528b26ba0b3590dc286e246e321b381b3e06d103728387c1c8c072a06d581ba81b76070cbf375ab902180d46d09e4c53506cda26f80f5886ce03220f5ec8f5a871a071f0155b0354361818deb596178c86526d5c832b80e80075c077f83e5d0b4c51d445bd93c61a00007a87033210c06a368d9b43682369d0d9c06d1036a01c000e340e3e0727037380e480e2e088a181a80f60e048229aa3e790d0cd1ac28ca033380f308d6a0286017b10c0406262d8c0f3f824e36ae49dfa048ab51d5ab92945935d059ac86e14371237191b8e86e443670367c0da20da6036a01b941c3e0e460395036ac0dd40dbb0386038dc0e441114301e181201f3cdf9b28d6079885e321638c07a89aa29910500d086c4f5e4687a19a81afe42b263b61e620938dab9277e841a9694d80bd0e800eff07c303e5dbe5285a602a60153a8ef56ae4be566014429482958c048d95e43d2a3d6d0b4c4f87b6cf601a2fa5979596a36e01e03acdfda82d301854b01c8b7bbee95ab9073da1cd91cd485a627c3d80e8200224dd178e8ca66d5c97f810812087f02200251c093c04a1073db7959be6a352f02d3160390860351b45bd8366d0da08da7678c340000d9c06d1036a039a91bcc0700071f039381b9c06f10392038b89fe8111407332da75197c0cba431d029fc193c8c0f05f5b6c6017f60bff6b535fd407b703dfc0eb25e565a8da1690b572578265c8a2dec0c1c5b0a08008bc66d5c816980c2a5b6745bd816f8beec8abf02b0015840eac07b40202817989e30d00003d2b7de0a5164d74166b21b850dc48dc643670367c0da206e5037c01bf81c3e0e460395036ac0dd40e4f06dd81c300a1c11142fc281f05bf2a5f9b0795a18782030853a19f9235f9154c84490334167dd19d411da09388c5a05dd16ae40a185e25968306526d5c81a651a6e869c4667033580cd806ca036001ad0195e862e480c01870a0323cae0b1c530644d51746515540a171f2f03ced1eb6854204df87f29a6be13c20860511020295f744753c7aaad5c979590860043c1a8db1f4d1b368d9e43682369d9ffa06ce06cf81b440da85df143a721b840dd20e3e072701c400e480e2eb60d05a6039883c78be560f1603c616ae41d345b856f3622dec6a36cf1846cda36790da0df410da55ab904cd17c741e2c8f6e452b01698b6ca8f4745bdd00083670367c0da20da6280016a590dc20e3e06ff01c901bec090f921d050c050b83999a6e81cd2156c04cc04cb179dd10f53d8a0b4d6e121df485a6bb6f09374329217301734075c077f83e181f545f1d07cba1698a3921782087d79de08028bc7455f01588158c0e77075703bdc1ed407c403e481f28be1684c802a903b5db17777c2b5725e9502d258e5830a5f05821f014caee1c10010b8452ed697d14bb00cd4092a424a213c913cc8d97041b02138a5e81032178e860913af040145e3a266c09a209a6072f01cc01d2c074c03bd01df00f040f0e03b937a74bd3e8afa2f632185014b45ed8278f01d9113340b8e297283bf90b484d1199f50937421813c848f4a876442d281708a5dad2a3297d14a680cd4049446cb94bd0688a52ff27b084a6a7ada1838279a8d6a435b235b9199c066a066b01a400d3206b106cb8347c0b4858386e8702dec0ec8dab9279082668bd50de971c0083bf90adc1dcb0adeb765c3bb43b9d0a185ea419f78efe824e2114022fccc0b44a71103877da18567adc293c0b485838429901d910b8574220b5452811dfd0a0e0507814200a120772074d83c58bd1885a4b76d078c039901cc4b6965ab90323179f10a640f1f0f0c23a681e1e8f1a2e62a16940b4d2b260f240f1a078f979dc1d3579d6b5720afaac570f1b42d314a01ba1c0b7b2eaedd61aef8179641e3685a6294036d5d16f60732078f96ae413345e6043c913c610c1d344a0f245ab90787b3c610a18060e2397cdb787b7b77a50b4d6aa60a1205c40200224ddb5725e11443f021fc08800738073b81d040e8c0e7b42d316deda7e4d28b024e2316817745ab904cd1400059accd74073521b850dc48dc66b3481b381b3e06d1073321b941c3e0e460395036ac0dd40e4f06dd81c080e18050c269424450bc3a0b566807a226c08f8305c459f022d89712257e09388ca66d5c94b98315ac1152941ac5fc12be865802ee02618f99c24ddb5725df02ef721cb00ea80eba03b0824ec094007595a9781698b5305b7b44cd0b3590dc286e246e321b381b3e06d10372839181c9e0dbb038104450bbe2858e26ddd8faa8030eb683e02169ac79577ad0c8c05a4ba1d5de926bbdde687b7a1698a50974d2bbb0dde042d311f4db6ce8aff9e475ab9039f01f380ed8899a02d2134490c1ccf46b5725dd142c7136440e7c07ce2ee6876c82d213644b0923e5a0b4d6a629e3085a403075aa4846b8395c1d2e0eaa075783a6db6a01d6a15f45dba2edf01690bb2976eeb5720b97075dd35eaedbddb5ad5c83abc1f0f58ae0e5c0778ae63049c6d5c976ad11ae095a072b83aa8ba1c1a474d805d76824e36ae4ac568741075d01ee809540f1f6e87014240edc88be265aa1838279a899a06b5233380d624dc3bb2b053a0238dd13905d8f9f824e23299b5720a0e055d175d8ac568b9702e702e7c0ba00741075d01e000f740f8702550255c0cb25d0e03b7222f8996a860e028601e65baf052811f3f5ab902c7375f824e22f1d194cdab9046b825681cae0e97075503aecba1c1a474370a1b910d9c06d40713839180e44102e1a723f35ad5c81cc81e3e4f180ecb0792074d81cc808028c5a05dd16ae49f408788478f81d9513345d36457d0b359a51606e14371237190d9c0d9f0368836bc0dca0e460375036ec0e04070c25a0a4450abf40827424481160a52219280c5692dd85ab56ae4ac403c6e0938895e039d03aac0f6c0f7e03b5214c8b8d08b7b2e9321638ba4658491e2f5d1807b7b74890a123c5e9b885d1e421811f4c78bc2668a3f85ab90795214326dbc27ae719c2be81e2e85092c2fa10fae88c29589f0b743ea9be1d4b9ab30a1b9c69091b2e62a14240a585d0847b5cb2eadc212cb908008bc66d5c82af8157e056002b081cf01d5e077c07c381f20080a080e02f303dfdb7208b7b05bf967bd08605a82429c9141443fc8d9b43682369d0d9c06d1036a01ba41c7c0dce0392038b82228102e1a25b3be80a620a5f03d2b70d01eb6853a053b01f051e56966069348333819dc06b102f0217444c38849c6d5c812e80904458b44afa124908cd16f2b8dc078c2d5c83c5cb8d48b7b03b901e480e640e9b078f83c681e36dc72452781568156e0531242121e25b8ee08be241281e39ab82dc67454d02a78174e08e602003721d123c5c954358a1ac91acc8cce0334019a80ccc0cfe28412223c0818842403128313a843c10010bc0dbbd42ec8223c306286ca46cba33380cd40cde021ca10900c4b421eb9085bbd6de585e0820021ac50d648d664667019a00cd40666067f019e0a10496874447dbbeae1192d150c1c5c342993078ead5c9588908605c23b5195b8442e096dc81ed771a2b76ad821b0715821b0bf0400449bb6ae41e2e077203c901cc81d360f1f078d01e30b7085b89478da2dec16fe5c3d2b1037079149e055a029892109117c482503c4a1e39ab828508054d170f9123c5314420a8337d199c0666067b14b7508188456094d5269b7c95ab902181708c968ada8c430702adc0a625c246d5c821e843fc8d9b43682369d0d9c06d1036a036f81c0e0709070d038f81c1e0e2eb3fb5c220f1d0a0eb841055a2ae0a283c0a116c16b57256204527815680a62484243c4b20940f1cd5c1454f149a4080089376dfa817810d6286b246b3233380cd0066a0333033d80d00069106a7036180cf004a667b02120808ac040c423a01249105e082e0595a28b9187431beb7e65bf2968b5326450782eec0ca486250627032bda5b4168046cb219a00d0206850362031f8cf9d6f640bc0966046670337c19dc044a423a03138092484822d0109374358a1ac91acc8cce0334019a819ec0670033c0129908948482023a04928200219490bb252694657a223c0d948d974667019a819dc06690b43a2418206419490bc085d92934a32bd11cc526d12d7072eae6304006dd02102410fc0e57073b81d040e8c0e5a473db6ea50a121cc60e62852c2d5c81918aee684300a73817850bb2da76b71485092c7916e40b72e874842961428d2cc233bab572544e03230396c0ee0074903b75782ad5c81cf00eac0eaf07c381f22bf441e30b70e8e9ab04358f2039903a6ac0bc2beadbdc13200aa40e5a076b83b1c0ed20edb03b2599dada796d5cb6de076543c601dc41d340731078b581e84cd81de80ef95cea0a125b6744cd839781d2c077a03be151383b256d950f695eca08008bc66d5c96039099c099e026801cb81cbe074a074b81de01dee0780b53305c1072d01d201d8e0ed603b481d950a1336461dfe0f861aa016a6876dd6c1515f405a6078b81dc8194cdab9078d01e300ee20792074d01cc41e3c07884787a1cc80f220e9b078f83c58af628b7b02e081d950a64099a278c210e86a36c15a06cda36790da086ce06cf81b440e000e3e072701bd81b9c0724088a16c61190c0c9e431d032e90a94317fa5b1049c45e3b6ae417d69e55463b82fec14fe065e42af21758874c2f1d194c8c5a2d5c8303818ac86583cab5ab9a2b50791078d01e300ee2077203c903c5c1d340731078f03c6d0f108f0f439903a6c1e3e0f16021f021d810f421fe46cda36790da08da743670367c0da206d406df0376c1bcc0e070384838680e380e3e06ef81bd80e3c0e5606e701bc41c1e0724071716b540b49605e194cdab905bd840b82d84911402aa02ab80a620a5f2cfe81668b57819ab6d62232180c5464aa178e8ca6462d16ae417d68c56463b8196128756ae408b408c78b170bc74653217c817cc0cb7074383af81e0c0f7703e303e981f5c05a409ea96674b5516a9e9e2b4a0a9b221e429de4858e2c24879083b623e591e5c853202d60ce7914ac052907a733e547af41706c0c41e16d41c16fac07419aa462412710f12852803c52191009143d7b21f28257d11ed1c4a15f45a8863d2b6a12ae0558ad672c076565a2a1839acc42f3ab8fc24ddb47284ba049d169380f82da3d2282887f910ec087a06cda369d8ac286ce036a01ba41c5c102e1acc22ab80a620a5f03d2a3d6d150c0482055321a650d348d364667019a00cd4068a03380346c1a9c067806878124908e25a530795a1128113c47cb164f061e04d50760113be89ff13cf5a3a2282887f910ec087a1acc24c941b3686d062b0a15680d9c06d1036e0381c0e120e0f8a5305da04558ba59ac6ce514817568d80f4a85318be3093743292287c43fc8876043d0366d1b3c86d046d3a1b381b3e06d1036a036f81bb60de6070381c241c34071c071f0377c0dec0e5606e701bc41c1e0724071704450205c3598677d01550155c0a5f07adb67f40f82da04055321508150e0f3b6d03a12c0aa45158508b40c4733570699434e233380cd806ca0802a1ad1ad4415b80b5457bd458722eac11fee3fa0d7c8d7e4667019a00d1c06ca034883619ad3d57010ab40ab60557014c414be07a547adb20940f82b80e049ba12710ca4d9c8454b829d80a740f2b4b8681299097455304241040b9189c0e27438aa32bd0d9c06d106cb21b701b9c066804afa1a04325088a7906f06526cdf21af90d808cce066b01b281a6e0caf45438aa6849ba18b92030061c0795a31380c5016604b8683ced199c067e034801a640d4c06c20553231bc150c04a64b400239812d68a2e42220135009fc8de646f3a1b381b3e06e506dd5544820022f19098c098e04c78132009920a9b054f81544b2ba8abf02b0015840e780756075783dac1f0e07c603e401014101c05e6076b25055200a867c4667019a819be0674034801a800d4c06be0361034780c8c053203c6365acb2bc87c1501d816012028901802ef14c50593c19180a64595e501d8160116f605be023b14000a60c87a544d5031be935d65207bfd63cdb2b2595843aa170e875d170eacab21d84b8745c3908008937446b811b011b408db039603af80e90864602991651d15f4043eab8107595a97960390b7c0b7b280001d41b23c8430021d010f06a36c49a06cda36790da08da743a721b381b3e06d1036a0143082b406e10374838f81c9c071003921649ca2b43ada0b1c53020b7416481199c0d6a03654b30834801b0a8c84b3590dc286e246e321b381b3e06d10372839181c9e0dbb038104450b20cd90943340349c1afc16e80a0f94482802c1a441b0c35e7144d0bc6475b363e90d7c8d7e4667019a01ad406910312817b1135e289a99f2062803a723a7d0a18528358bf98ad874d170e8200a2f1d157c05620563039e81d5c075803db01f141f1c07ca0b87162e916f60f1a6c6f96128b1b61f0a0b8247ee476ba10c284b41f010b5458d72c5d8ed7848d92d159188852c243421838279a8c262413819a8199c0b0e46b5a35bd6ffe867c069b033b80cd0066c02988297ca4b68d27066b81e990f5c95446b0f043ea55306462c57a3c69a89c580e076ba10f83e042f1d194c8c660633d812ac3da1838b0f8d44e2c0704f350c200c2606b521ad9697a8cce0335017600d3206b1033e0365c0bc4b49927d18174490b258952c45b219439f410050938841204ad03b180e92c15542990d2dd9f0b485608028bc76c43a158a88ed62100ee0076eafd10bc74653214c8b0fa8c6606338196ac07d2106bf455ceac3c56060968a5872039901e481e340790074d83c7ebc141271823ad7752c35212a00e7c8e5b45cb4d02ac33a1d60aef23b5e0938d81f6c30a253c0e928b96999d577903b74f86824e225780e740eab03db01ef01efc04a9078bb51380ed485322c21160381ede8b962c2621838b0873216172c584842c7155f4dd4c1ee51334373266e1a2aeac1fd5dd608ec10c08fa6043e1edf0bc74703a1c190d9c0da6071381c8677bc1005178e84d104d301cc00e980ef603c101dc9a89c076444cd13d6d0c2a0efb432922e589e9093cd435b2d2f50cd40d972e13050903b9581d83ad581aa42d5818878b83c680e65605e1f3407ceb0270afaa4a7079203c803a6c1e3f5ec60f995fa20a6457ef03c93603115f40615a4a707ce6bbca2e580c1c13cd430803098193ebe7306b521ad91c7c87224667019a80d9c06d40358819f01b3606e5037213e8ca6063a4903e9325051eaed63a1ecf043003c931fb88f4a87ce430702e59a9441001af628405040701e31af640f7f432301949aee684302bda03b590a5857d002f0a198060fe8caf46670366919dc066c067dc7a68358a3599199c066a033c012511254d7c310ff2369d0da80e2e081747d482988297c0f4a8f5b447301208802c12710b54056e1a9282c39163638fe4597212d847fc14c8172c810eae72194aaf528afa2929a183890b4061503b2a2e3e78c55e0d141c0a0f02848142815340a9e02a813e810f108f1b432315dcd43fcb59f46cda1b411b4e86ce036881b500db80dce0717050ec205c05c823ea214c414be078943c534b300f1c845002d5011a508b5162e0c8c576c2bb983c6da89c076c429915de50c1c3499a7e534992689129910b1d3faeaa5615c79579562b452781568156c053102990297eb63c10c0ae7a0f1b6bb292d140b8845d10ecb0bc645e3a32990c1c573f46238301833d485f610ff2366d1b3c86d046d3a1b381b3e06d1036a038f81cac072407170445017d6c7d445278155014be078a45c3832181936863a065d2331d0bb005e16411aeb183b2ad28d9cb51e950c200c26684f0afaa501203b2415a1a810d448cce033501b281accd0f208008bc6440b8266c099c099e02680397c0e940e9703bc83bdc0f000f0603c282f38ae3e85090ee356ee45bd81dc5ae18843023d2b1fb80c1c490662e883b1d0a584827240ea1a19199c52ab07772297dacc41918adee0ec745bf817040a580efa6a5d358ad0c1c0531052f9209c1dd68eee6955a33380d0c0690036106e0a40ec14c8ade8559d1df5061504cd140001dd68a560d4904f083b8a14240b4856da0763b5b85149e0529052b03bb91dd6899a05c7a9f5aa38218500a640615077d22e588ba358ae12364f15029603be9a8e0860e030a15b4108604817903b55c042ad0297c1ddc85c6241394aad199c06b1706556b4076d81d951d9e9e0f03b421da40e900ed6072d014240b4808be27c124f351ad4d63a0667154883b3424dd0ca4d6a82b50a17301734074003ae03e180fa80f1e4284d348873783a9c0f680f7a078b21424a6d46fd2126e8bc64329359e10bd40630031901d140ec0079147b323d590a1205a41ef621838904e5681025321208150c217446932349d0d288cce0334019a819dc3b28466781a0a959c100119ee867c63e5219a00cd404740693819a51bdc1001126ed6634204821fc088007314735214240b8c05a42b348399993c856661cfd053a04d514fb44f7555f40bc2b7f79f69565542848142815340a9e27d021e301d34078943c5217180b4849e42966078e820035901102c0e9a43a83428d0ea485c60677219e1199c066a06b501b281a6c4f8509e681d3993c80eb642d2cfcbab1e01e30ac6085a49c7f563402d2544e86b521ad9199c066a034c8365e7c2c17180b484825294907c182e4016909600860e29934904a9af157000f180771039883a681e2c079102e3158810991570a0b4855c845070283c9f40878864f20100509388ca66282957c1205c8e27438a21c551c5c86ce06cf81b440da806dc037481c000dd80dce03920369c222855fa0413a11603250095f42a4824580abcc7ed5919049c46532226c119c845a18bf8257d19748a7e047db3f08200a2f1d475a4f17293391f50abae881a02bc811608ba088ce42b80227817d6b4322ad02273c0a920916296bb20d90b6206ce071f417e8200a2f1d104e8571044d81621119c8578022d02fadab40c5ba447d81b381b552d5aab88d5c265a2a183a9c541e39ab8253f40ecb5326968b0bc6432921424ab3a8c5f0319019580e8a076002d201718ab4807d16ad3a13200aa21415476fa33d9a7ce4a3d066703d591e6c86905ac53dec43071499db9941638ab3e3dec462db575a72d849c826414fd076fc1690a95454dd2ac3a1320ab2cd3f50ed3349b2ac9b4fd072d556450eac5c3aab1ad57e0a0ab23ae7d0d56252e1c874e651e8eb683b33279076d41001aa16551c2abda20580e9c85c612979279075b54fd03a441ac5a6c9259e0800d5724204839990b8c49e4073f2d5d5187533de08008bc66a96a2afc0ac20f2b42e3155a493c81f060b1c050c1abaa18702cc08cce03531557d13343bb8a6c5049c476b31414aa7c902e4b868389d0e2a8e2e4627018a00d9c06d1036a03ced0db80de60380037380de2072406d384450aa8884ba04afa29f9388c24dd093884a64b40012c0aa622c9e9e2e5530049ba12712e1a0c4e0314012992d000f3b425802c9d4a0c044435310937425d024ea77552cb8a9bf54a6a610d311279b551e03b333e190a1813cd46b5233380d62349922a886ea476d42e58a7e73e1a1cde0ea703da01e5137e88699469ba333819ac0d6a243401b00279a076945c7128f421461ee20a580529052b14e14a72053892a8121da5a9943d1ea9ec860e08172389d0e2a8e2e436701b440da806e106e70369e9c155398117c536303b32d2649f5e8610061304f350a18455106b521ad91db48cce0335508185bd93928a4ce54df27d7a4f3527914fbe31de343f8f4b040045e32205c099c099e026801cb80e940778020201018179c0ee66a59153250a580a560763a3bad172d4f9ea924891b2a5d218380a1854bf45bf817188aa252920efd05c81b9893c2892088c5b4cb747a54278351c1123e068646872343d16ff5212099004c902a88505519ec8cce066f01a18d8541001178c89eb2a2c2205c099c099e04cf813400e5c074a03bc01010179c549344c781324153e1415467b2333819be0d1a6959549129fa8ec7848d814b00b8c54772a3d218388f4a84f06a382247c0d0c8d0e4687a33380cd0066a256701b280d220d5e06c3035981aff04a2a4ce37322940877e85bf94aa0a8e088be2a2f151b9199d51be7c5e13c20d6256da0d5215a54359235990cd0066a03380346c1a760d5706c30343c0ad809df6a2e8316e3e74163a940c29dc174c08e70e8f338d031c54e6ca7f084c82a27a39bc1d4e07b40dfa24f4e4344171aa26d3c765a2c1001a888881629ef14fada86c52671b9914a0475b41001126ed43c4204821fc088053ed2982ccf7a59722f190bcc542303d2b507d205c8e27438b21b381b4c0ddb06fb838f81bec0c7a20bf210053e4e8644029f028780a348a36441f9057829d026a8a838860e29338dcc8a5021f060b5854120329350310d6286b44667019b00d94069c823f1661034301a400d8409e6448fd08483292f8bc0bc485e142782c1fd0cc00cce0657a34680d3206ae035f01b31154c862e466b014046890068c279d53d729f823b59172c312c9c95060e9c9533da105c2cb59ac7cd129b99069dc76d43469a7b8346e0800893742360236e8014d4617f9a102e4713a1c550d9c06d1037083739a8d41a410d228cce0334035a80d940d7e288b0400449ba194914ce0a6a0535839bc1d4e07b4049f01da5172c53ab4263013247f96139147a3a1808135453b849e6a35a9199c0cdf068d01a4013de89ee671a2187887042f19a52610cf43dc230ec0b544c8c02f6224d91ad48471066701a4271a46fd10d32869a469ba33380cd00cd606b50346c0d8013cd23fa34264203053130312912182a8814b00a520a5629c294e24a720538c43d621da595383d1e69440e5a439b2ff60735422f86b1f3e1a0b554d860e90875043a92d285fec43b590f4aca9c1eb708be0a1d94ddca6f44f86476b21e95172d4c0e0e9087505a50d3039a5103969a60639aa0ca4d36f435b219a81b2e5b32178c862602f634c158494346a0d328d364667019a81ad413cda5db10e7279b0b9604cd4e4182e41499ca50c4fe069b41949195c074003ae03bfc1f0c07d4078f21424a692902e438aa1b441b9c534d076da2e59dfd413200b48486848a2907182d25345a992a2efd27904f36a68084c6026403b6d172d390620e286b1435923599199c06680335019980d14068e06b5121a01a360691068784f341db68b961a8c01ea114ac532703cc328f4278c3e7a0a753cbe6e8720ba099052ed49e08bbf86b521ad91adc8d6f4667019a819ac066c0343034680d200d17068f8335e797c5b9c20042d3a3d8ccf8c3ca435a90d6c8d6f4667019a80cd80672033e0335d9f551e95967254ea67c63cae09ac0c3b09f1053069a73575461d11748d41d4bb50cd40d971ad134bd0aa2433b90cf48cce0336035a80d954bba0ccc8cd74667019b00d8c0d6fa4ed06c9a4ed06698f67068643442333819ac0d6a0365528f82864f4482c7016940a12061423d2b3f2c9672153a9fe10937467b01a02841c19493596349e672a2f1e178e89cf042fa1b650db486d106d3037b80e220506430505bca96406a151accc82329c70400449ba6a150d6286b246b3233380cd0066a0333033d80d000cfe033c14acd0904048e042381299a4e6888fa1050400449ba249d082c08e6020621299108d20de19ec0d26494b50961daf06904348a33380cd006b22b4b0cf6433e233ed199c066a033601b180d6c0d9aa4ed06b146b3233380cd40d6a03650363e93b41878867c313a40242f1d0c134a320d9149da0a842b829a3d060810bf0d9b436821b380da206e106e7082e166b4169a930542b46534170694041879abad494d183e0612129e235a90d6c8cce033501ac40cf9497a0ca4c7f5465f8caf8200210310ccc8cce066f033b9291c1b29199c19fa0a2cc9b6145d09374aa506528703a1c190d9c0da6072301c8422293bfa0b800c27a4a7525a44c70263e92bd496449bd49542f0c39dc1d5c129a126e8731a4a905d95d990e9a094d51d44527815400aa2054e291f221f81cae0e5e039c039dc0e820e8703a3017100e62852c052b039691cd4899aa001522f446b81cb01d2c0754075d03af80ec2523412980748874d214a414ac075267ca8750a8fd948b10c4b1f02126e86526903b485914d6093e078b31f5510dc133e078b31f55086c09db03332333819be0d1a06bb81af8112c109d0c5d4c0fa41d0401424e211c00e928b8f07532266a6b5544496860c967035f25b990bc28ccea3c70bc668fe817850d628d664667019a81ad406a21a2b85ec9a49d12da7918f17a8f7a30ec0c5c86be43602333819ac066606b391f5420e20f16981f51e2435f21b01199c0cd603330359c8faa107102f1217851e2c16dfa2250bc6431725ba00bf547720a520a569f2951da68ec47d5878f03c5a88941999199c06a00358cdf1849ba19490c8c51c842e602e680e80075c05df347250a123c7a60e43c7a126e865268c42299814ce05340535839bc0e720ea707b501ee81ef651ab428403c59178cd19328d813e99178c860403029463c58342f19086c1403426b10699a02901883ca34654a3420769478b3464ca346b405214707b842d633e3826402a990d328d364667019a80ccc067803510e91c1254d0a9092905091e2d34052dd10d6f684f219b23d9431bc28a41a811a8e8cce0336019980d1230a209e5511e45070283c0a1205522894a17d81e2e0731074d03c680f200792039903c7c1d36077227d021e21a2e6513c0ecb053204cd02e3ca2a684301a8da10e808780d9b46cf21b411b4ec15a03670367c0da206d4037081ba41c7c0e4e038801c90a2b0078e648c304565abc2b38160e86a2433503598d42c2f1d194cacce05f5a3218188e4f18566b218240dc28dc64d52a1b380da20c9a031d01b941bd60e4606dd81c081974b17f21db513a6416d12c8329344b1199c0cee035701ac40bc485e14adb017640ba88caf4ad347c188cf8bc68333033d8748f429299ecd124466701ac460c21786178c8d6a2da10c3a056733f285e3342ac329416b2887c1005178e8ac60563815901cf407c507c701f28a0fe3b5e142e1e227c5e4b45a18716610d41183a0200224dd0c5cd0be286a21318131e04c8054f943b59f4296e8046b811b011b6072c074b01d501d5c0eba075f01d840e90853202e50428d1ad48cce034801b0818de051428000750a86e05c39080088072873a63fa870d3ea1281286ca4667034e80d4142a2178c85fa0b3081a800d5d42c20ca48d6a435b233380cd406ae03588365d88d4d0c02cbe893743652365d199c066a067701a180d5c06b10334817890ba8893b23e09303c951a4aea476b81d900e932ba2126e8652424f03138195e86ca466701a800d5c06b1267b22f192dd005fa02ea016010b382efa19748a7f96790cbf0603aecca3f9040085e3217b115b606040b0147db8fd90400449ba11b011b409270e910d6a46b7a33380cd80cd78f7104004417010544f741005178e8abe02b102b18158e056405f5039dc1d5c0ef707c701f28a0fe85091e3506940362831f8291431bc517520dc25342e9c4b5c1ac40cf93e8e0a640b8f04cd01690a0ec860e22e801f010c2a3c6aa04407c24b87140dc31fc183a0653218b999f2061c0627018a00f2cca8c43cf2b4740f5cd04902f02176008a05056280821b850dc486ce06cf8387c1c8c0e1b02dd34084ca1c32990dca86e6437421b381b3e06d4038481c400e4c059842dd22ea8ca1c24dd178c865242e882eec945acfa84657a5c9908e208fa05fb017e40d94896a03d3233380a505b3e31fc06524627032bd0d948cce035f018b90c38502902f1216f80f80ccf98c0f05d1281281f010b7d38fe0b540b0f4a9b859682c73414824e218e816ce85d102eb0178112be85d8984b06524653232f80cc00cba42f0229fc0c7405d10cbd106d0939040145e3a209d15ec04590244920d93250060996ed059a9f890e9f42900b4743a941d410a7538d211f40c7a1f0c472882180d46d1b368e9a436701b849fe8075042984ff3852b449a847d031e87c311c829fbe891b27d993fad5b592e468e5e88d7074b01d501d5c0eba075f01d840eb2899a27e2215da5ddd3ebd968a88d7039603a580ea80eae075d03af80ec2075967e693f410c3c059a4a73074e67e2214327e0c10c06b423a6a19dc86784667019a81ad406ca06bfcb3085e326498210c94e60b524f0a48172389d0e2a8e2e436701b440da806dc06e70369c28772d060bb26a0e0938872c025412e4668141db11cb6074803a481d901dae4b919abf41704312339082f6230ec09ac433e0bc4c7bc0bc34f9e282b050802848f0f867b219f119f68cce0335019b00d7c06b606cd4f4382e53e1883a001d7020e286b146b321ad1199c066a0336019981a56069c23eab4ae85bda9f59a4ccd56832927f29150e32be0ab40532278f03b781dae077027b903b699ed686dc43670366c9b22076c50ff016aa7b1c16948f4a843027b601db1693735169ac91f569ed24d910ed90afa27b201d9922fc85a4972305a49a2505c68a8908768ac304bc9de90a860241097e827922799135513d208028bc74268826981d2c077a03be01e040f0c4f4c42e501d9109904f1502e30efba7a42131813344f1e0ec908be279a81d919e6f3d0a0b5045f60b4b2cc20b48343e0b87012719e4247d5077db3409129c4f3426890ee7850b818a07754132278f42278220608d648bf02d1dc91c1001135404f0532e0279908188416020a938d113dc8a1b44df89e782d30571a3eac10c0087c47d31df705a4968b13cd4296120191ade92c02a89099a67a306dc48774f1382d3021be3f742f1d0db88dbb436f21b380da206d4072301c815ddd2d191c0e87064367036980dca0e460390850ec22284b4842ad1393c328c1910122e39e9193d0bc7455d015680ca0865146431876a77631eda77743a1c1e0c0f7702d2484386af83599ab841ab80d62d5c208008bc642b0015840e780f6b07c383e3c0bd00b87276f01692726c17080b484eda4296078ca282939380bb44e5a2767215680a1837ff0795adcc80f82861e4a73383103e0a94e50c3c0f2b4b30233380d2c0699035882a990bc08539029e21744143e4e134329339a01eb68482274522adc0aa845a86750a31ec190c064c0627032bd1b2c86680340825f9114e4ea5069381489137c0c470a0d0deb5102a1b380b0865e2178e86524627032bd1b2c866803408349c0d88097e463f0229c188e052244df014199ca886f642bc815e01b3e198d038a0beb832931f5068a44e7c0627139e1195e855602a50365932788668045381aa02cf4d0c90ae0194945b7c5d0832923138195e8d96433401a041a4e06c404bf231f8114e0c47029128c25137c06ce8f570401424e2297c0c880a8e23ea0d148475a37ff0b8e117e0104ec53c1283095f849ba25e80b3c86a843340365a6b2c14191bdca205436881c6460dc18ea43fd39325a3463f8b7bd2d210ab4d67a9c828abb105c21b950dd086ce036a038f80e4d2e4a178eb4ef194d0937432925c34189c0caf4365233380d6205e242f0a2e989e8c26a8513412719c1c8f6b03e301f2059ac86e14371237190d9c0d9f03688366c0dca06f006f581be01c8c0dab0377036ec09e833a2670933850119c889f04afa311c0c5014a41e77045803140f3b8200a2f1d104e844e9bcd040045e333741099c099e04cf81cb80e940779078301e1459ac86e14371237190dc886ce06cf81b440da80d9b037281be00dfc0e4606d581bb81b7607229be130bc0bc3040145e3ace892228077143071376c119ccddc0413a2b9808f84b7e0210ab4a417d689ba450f0303c18f44eba08b06b5a126e849c42220227c12be84ba1cd483bb90a5211ef453ba549a6e4a3a1c1d7c48594a0b857188faa1e429a24860e26e03370c1ede86151e2f04015b99216aa6474b3590dc886d403910dff9014c1af9199c06ca0c189723a6da936443c741271194ccd9242d4136510a6c0a6e0537814e01e548450046b21b711b748dbb43670367c0da20f1746cd81bf81bce0dc623d2a10d87cbc09f644fd2d30809a8061c182792e40317440495b72b35a9b20b43e8fab049c478b83c3d4052acd6422801b850dc48dc643670367c0da206e5072301ba81b760702088a10454119c895f44c301168130e2be20abd07cc5a1f11f5478fc10051c4e8e2e436701b500dc20da7049b2126908f895960c88048a024d22ddd31e41b866afa194a0cd28cd75a02819a80cd92cca09388afa26ac9355909544ced0edd049c4254933b43b5534d00ee00ede032311cbc1db4c99e4a6f10d30904a8a1707672508d0d7c8cce02d602e198404293c0ab40a5f029881da10eca8ecf63d2b34ec8e5f267a96cc4b52476d226fc0b5445441a500ece824e22668999c894e268911cbc90b2053226949349c9a303cbe0b55346a0a192d060a18089e046b236ed0da20dc6049b2126909132566284686be4667054f8b91c1f080fa51542113e08f605d58b6f5126c8aaf2e23183a99f308f6049b21b891b8c8d9f036881ba81b76472f077f216a8113e0bab046b22abc25cd33b50e60074c077b01e081df6899a1c91a16b267ac18b918760c4e0312aecc8323014c898164cef0773a14308bf50d30170d303e0802849c45e3b33390820044204430221c0e880e8f039f22668999e85aa0467a1b711b748dbb43670367c0da20e27038501c1499a0856e0587a2cbd0af0441e97282f1e8e5e39fe0802849c665aa104808dc08de075f83b180eb4899a0497a1b851b8e86ce06d30389c0e0c3bf923978eb785e3af6fc22280589480b0ce4c32841271194ccc8542e702e78173e05d003e283e9c0cb207cc44cd11cbc1f3e85aa029902f1d18b4056e2516a11f099264c9743670381c0e12071c02c52165917f6311a08028d9b070f853c0413c143022fc845006dd2635059744154208055a60dc28dc74367036981b360e270383453da61e21ed80f780f7e07b7a26680a644c7b42d511cbc3dcd31c4093486e146e3a1b381b4c0d9b071381c18205d20860912048a07ad331810a180a17078ba3ca91e748529218a026fc284684f0435f21358199c44a608028bc76624a15e00aec472f03dcb313c104e8d9b46d3a1b380da80e07071702fad205c405a178e905565fca113817f610f011ad04016620a1b381b360827423e015c460b224da08028e0725be816252728209e0802849c45e3a2668984485620563015900f80cc240587a381d0e0acbc2436701b440ab406e5070f836ec08d4895f44c38243c5bb416a88e5e1f0a973ecc0403e703e688e5e0f9642990b3590dc286ce024e21b9412be890f024d32e5d86984c0f43231bcd85e32f8080c5c99262157049c436e236ed0d9c06d1037283718b0a52e788e5e4bff03c721e4a4a551e9597ce858602bc92fdc0a64eee2089c398411ad07d265f5a11380a64062803d12285c11acadbd46ddb25650da262fa0802cb570413b2e8c6cdc100509388bc7465332f0d149e2cce25e112f110b540b0f45ff02b7c96ae049a4370a37190d9c06d106cd836bc0dca0dde070f836ec104e895f4822a22bc142e085f430482fad09d486348e0707d277714bba9777049c4703a1c190d9c0da603728371cb0a414ca2e7c1001178e8ca64633818d00fa485aa25d2a105015be4ba24587b178408480706479ba369896a40dc707aba14c9a7cd2d5c8aac85322257040042062439421c52e758e5f216667a287ce639781f497062c9446e650f2e42860114195b4405831e0162674da329a96b32666080086be46bfa33380cd406660687b3f385e3a2268119c8b3f25bf02fad190c4b640d52a16e90b6012e696f02f1e080286dc070382359107c2c3e17fe0bfe08430401424e231681b3606e506eb838381c2c0e3b0413a257d16340af6022c82edc73dcb2f696a489c696ab0ca6455781564154e0540182e2235919748b3f02d001914663c10c08f4ad3060913235a113716ee862809aa132e4b50a18a026a8278410012030861e04d5014e825448d7e420a93c38200a16a646ac16a643b4246c96008b7b02e0cb3e824e2235972a25b4e965c0790965f0ca6465d218ea169419990cd28cd74667019a80cd806be06cb835bc92d218ba959d2cb6324b2312126e8f1703c903c7c0e640f1a074d81dc81e36cb0a4a090129996224b154527814c414be078943c5214e8150c0aa6434ca537069bcdd086ffe373e5b99249e8817238b90da80da710ff0d9e0904ae6161e1e850c242c024dd31fc383c42d50dcc58b1684ba4a933e2f257d3259c92d605e245d3c85ba57825378282405e14ae312bcd748ed25e126e85da256704a6a57492b880e640f0f474d81dca571d2a343b352b8878d52b8d1cbe4ae465710732a5468e5b82864ae0a429a559e56652ac095724aba6563216b0178c86524c7f0f8080bc485e14317219800b3805fa182801600909284b01cf84827a434214b0677123121e36879223e1078e83b501db80ee00ede076d21d95823ac950021812aec3b6528ba53d4d2662a8cc4c655a41001178c84ce04cf0e688763c17857c0405d919c8062e820022f1912364a8d4267026780ef20780078301e14951c0771608ea13c108600a56029483bad1ddc8a7a95370b967fb1099a0d6b22a38171e34e0088a015790e008702436701b441b3606e58bd90a4f353d05c50200a127194f24a6442210221c1cfe8e676540a10c08f4a1cca0e64c950039f215b81334050c02d54a38a52109378200a1271082204120237023780958095a075f83b180a644a66024ca1b850d9c0e27074db254067041d6a086047a51d374a4c251ca1e080f8a0fa703eb01e651f3e8532252c210c08f4a3c7e13344a4e24ea108c50f528a3a053d023e818f4472e126d4a3d251787cc877b01ed80f780f7e03dca3ca994760f1764a8128f47b7cc49d909284b424de062e845fc26680a1918ee086047a51e2f4a2b945108d646dd2367c0e140b2f4597218700ba216e60c5d18fe92bd49b5624f09365f3f85b4878d325408c0e1f0208028bc7650621344134c0f0e077f23b9d941c053204cd0143008a0077265099254067c68efb452b0b6f511f41dda68764951031723bed0c38cd9e086047a50ee505ac24ea1276c93fe879243e923cdd1eae850c0298023e892a034590f9d49e8029901e251e1e878e43c8023e814f4045004cd0143031fc093642f121b850ba2062824c4a1b3856ec8788454b0375e46d414c892a0485924f1c9d782d54945a4f003d3d7c523e5a1334050c022812528656ccb26086047a503c72266a49b43cb91e5e899a9295093745e32194931fc3e0202f1217850c5cc8444c632198012cc096a1a1eace41199c0d9745fb017e40d20066a028b228b91a3d26da0ce48ce64667033580d940d67687b052814370ba624d9063f9a1ec1001126e86ca46cd233380cd80cdf033901ac419f605e15a21b2684094cc99744bd810589e7c2d5d0d54866a6939077003b323b690a184551421811e943b2d25cd199c06ca24c8a1b01686e5b9a178c862e5a1ea1ac96262866802fd017e5fd841005194cb4f95a7001b850dc48dc6465d21b381b3e06d103108366c0dca06f006f3836ec09fc89fa4c56a1368328427aa178c8d5606bb81af80c5c8c3e42fc817e85af4174892ce178a178cb4060ca50bc6432921ac51ace8cce066b035a80d9406c0680f0bc642f0a1789174c30c32a7d0401424e22359204c06dc4413a1b3808f28a1a0b7c47d54333219a5199c066a0358b49c857d016a890b205321ddc493e8286454e82ad01c192b7524160c2a4859249d33d1966705b0831f495bb69c307ce479ba16a80a1853de0860043e1a8da366d1b3c86d046d3a1b381b3e06d1036a01b840dd20e3e072701c401b9c072407171247d8f4ac7ee03e74906824e21e480f200f0f608a8257d121e0bc74299044506748849858cca1820181e05bc42d90c9e85278126111f40789429401e2922280a8f5aa9060e6b2f34a7126d0401424e22f1d90fc486c2461123a50ac40ac602b201f090b1085aa0703a1c150d9c06d103728387c1b76143b046b211a9113e486e12bf067c576513cd9c18839f80fa207c103bf01e390f700eb607cf014240b4848d9246d9233876d426699d4c243e3f6c1318099033a91db5090f8ac348765a100381d0e0ab921436701b463fcd21a1199c48c44335019f01b2e47c30329232bd90645c960cd206b690cd0401424e22f1d194c841202370237808e00e97075503abc1d7607620207025581d368eb74284816a80adc37324703a1c110e0a870643670367c0da20da606db837781c4e0e2f072301ca81c360dbb06e38dce916d685d105d5032e990fe8ab6055b8155008d4917e049783a790e9284c8063b8193014be0beb6441811790b48062a0a2605ed0663c45f00c520aee02748c1b863b98e48200a127108840886073fa16a86e64903008d1040145e3a16290b12857102b802bb815de43e6130e04c016ed0bc745f383b1870621f4a0ccc0d6a09e6c8538200a127108840887073fa16a80adc14a14a9b8b2e82ad38318d42c84982e0c8339eff8ca68817238b90da80da710ff48528aa247a5874d81cc81e2e07920787a1dc81e34050c2298b985a422017510bc28d5e433406b2982a153e9eff0ca6852f878a824e23299173e05d003af03e9c12ae065903e621721bafc17684bf410051b360daf4de748308fcd093745db3aba929e24b05d23c1639296433380d626a1608008bc6455f815802c0424dd1274ea5e0b54056e8a1b0482048348108200a16250b14857945f9040045e321338133c0771428489df83432343d0d108cce03350335819ed1f5e080089374358a3599199c066a0333033d80cf0143e081947f4640134bd83292d934d42c14248fe894e706b521ad9199c066a0677019f23d34366c1b760827444d08d688408c96828484f363d2c2c1d160c88370427840c8284c7d2822d10fa85e331f98160e8b064302016723f2c1849ab541001178c85e15a5e8bac50d6285ec4427833380ad24c7e0d448d464335033581acc06798fa330a28fa705c840df05a6030ac7a5a3d305e1830a8c289db14277810d4089609f105d109730cf6433e233380cd40cee033485510495504a449bc1722298ce91cb2f42f191f0c107149e405ec849ba2e9c5d988bb6094d068603503b608667019a80ccc154476610cd7614504c90dfa31e95608a1a661b3ca11f0da50deb0a0d1bf463d2a1a655746c28a6a4024de126e8652608ea2dec8f2684a5053301ce41d54077803bd01ee81eee0f7b0655104317f8e8a4f7f69412f23c122e5c0e840ebb03c083dd81f4c0faa0838afd3929ce8532052b014a40f50be180f61049c465330fe08e6e85ce05cf02e7c1d0c075e03c101f141f4e07d6239f01db90a64476f03d4a2959c004287c8ea207b14245031e808028bc7447d02da91c348e1b470f21b381b3e06d406cd8387c1c4e06e206fd82dd916ee8498424ca305c0ab0085605f5a147109b8209e126e85290a7391468890c04a645430e00408008bc655728279909e489c602710c67d17ec04d821b8062e849ba14b02b3814e72243012997003177e89e245eb4527829680a580a56029491c050b1c78d60dc286e243670367c0df006fc376d47204370a1b890d9c0d9f037c10c8d0df86ede093089364487812246a36843c22b0a366d0da48a7b0367036981bee0df6376d0ca654f8212610c7406e143722b2a10d9c06d4064d01be00dfc0e4603910e9216aa412280c8816f2126e849c46533190913d6431421a605048094c84ba233b31ba914dc0a6f039d03aac1eb4899a20b5212287cbc843a0b94049aa0b6010050938c6d54209011b811bc08df075f83b1810360ea643a8a2668093086e256542367c0ddc06fc082bb464824e226688d3e45ef231211afc1e8c8f4f43d5012280c8841cd04afa227c11ec0bab14f8212615b02863a0370a2a9e0ebd18908d7845ed1ebf049c635781ec811f40c7a23558257d86468dce436701b440dc206d087490bc754faa2f6c8d490572113e0a7b05d585c512788b51b484106e982450227c14f6047a05d5ad81857d010f88d1a8401424e22f1d0ac40ac603e121e990b540b0f4703a1c190d9c0da603728371d64842f1d194cc67946330319c0fa48f6747aba4ee90b542c970244012690dc286e4436701b500dca0722213790459aed8f9bc87cc3d1a09388ede03a481dc01dae076a072d83b690ed08ecf632fa16a87f9a21fe22a210fc012be943b044f82359142e0ece4c1d142383b6216f80c880c7a22f99196117570e7a0938c64b064fa32797af60559088a2257d1c8c889f023f01b380dd212e609388e3e471fa1b381b3e06e503750257d113f17d2126ea549424e23299097405da2105463988bf216aa2a250bfc8c04c16c230c917bc8c48462f03cd03c993fd23c9e8bea0f9a07cb23d791e9c845004cd0143009143d20195b34f985e3a329918cc0c6702f803d9d1eaec09f1f39812287a40d3e615f4460704cd010f88c1c35db23088f9bc793414307cde45511e9f07d2479ba3d5d08a005aa02860b25c46b41005178e85620563117c03cb43b780ee00ed7072d83b691d9e876662fb216a80a1917ca091804e6149d076c42df1726823f13c49cdf16dea2a72ff350ff517843e143e380f94f86e0fa0a7d61b8ce926126e94e7228d11218094cb8011b4ea2ed80bc085ac8bb7050c021f394485bf9176c0bc08bb66d3b0bc645dd8da752e46054503173144464528bf613cd06245b1d0532408737ff0b110bc75667040b82d8434e14370a371d0dc89da54367036980da80e46038301c8822280588432821804c78c11c425cc26dc210c1005178e8d9b071383918104e8beb488a023ec136e0c770210a36ad1b5c8d9f06d3038fc0e1ce3e60802c50522c5916450af24597444f023590db88dbb436701b441b360e2703828209d205c4f1e0938c56144afa15c40dca86ce8abf4568422c1159c11ac889e044dc56185e3a10f810ec087a10ff315851b368d9e43682369d113c0a7e03670367c0da206d4070381c701c7c0e4e037001c400e480e2e088a040b86b308531052f824688a4499b0031d017586b1c2fae08d486dc46dda1b380da20e270382b0578200a402824e41005093886dc070382359161e889e044d815e4805410051b360e1f0413a12242de416aa2a74127189f0b2d68a88117e4a1da1b951b9c86ce03688381c0da007158a7b06dc46dda1b380da20d9b071381c14205c63ea0ae208fb02c4216d90b68863a05b7361484f3213c9135e09ae258f04501b98a16a88a16102e4a1d8389d2220235a0adc05aa05d582cb908d28b0e42d08b1b85e3a31684a1c8c7705f5ab611336085aa0c450652618a0516d13cc8cce026b01af86470101889f506864687a33380cd5047a7278102e706306e546e721b380da20e07038abbf9855b01570287684cc06e721b440da0071510ff040b87062941a5d9886615add102e5edfa1c5511ec7d3a1e8c84d604d592c78200a2f1d104c04d1026902698134e073003a603bd81e0e0f0e040f02f780be244a4452781568156c0aae0a73913581dce959c224d01d910a601dda126e849c44f591218094c84ba225281d9114be0eef424102a18896e04924238912f412be86e543670379813ee861c031721af95746df4e88ba889e06f5236981bac445e09730cee4677a19e10cf28cce0334019a819ac066606b50341c1a5c0d36034402a9913cc9fcc0d3e1067848dc49ca22a01dd914ac14e7224c2246c89340ee742d60cf8da0f426a88628279a126e87644ace03b9d0a1844860253212e8891cc48b2877049c623f8257d0dca86ce06f30e52d08a110ee19ec8cfb4667019b00d7c0d9a209d062e824e23299129c0a7e044f111751bcc8de746f521b381b3e0da606df81bf81c3e0e460380837580e521114222e015791234445e025cb11810c7405b2065d21904198c2dde194cc43e82e90bab8877050c88750ca643220149115540548065d218e882e910ea194c8a1f221c81d910a58159c0a7383b9d18f40a7a028d237dd0df88dfa43670367c0da20e46071f81ca022280c9e4320832e985a41ba91dfd089e13ed091b062d110b011f40c7a051ba37dd0df886ce06cf839181c6c0e3f817f44174487910a11257106e093888fa220ea1b380dca095f453d814650df88d9f0371441c8370810f849b41560417085195a1a06e584cd1104914f6047a13598519a207823e818f47e56126e849c463d819101dde852921fd21b380dca095f425d012996d3a8cf7433e22a1c0cd0066a033b0349c1a3cc39a0dc2043e093504b020ab2293c14b4052c052b014a40b590f760dca8dce437421b380da206d4071f01c540e4c102e69f53bb8591f0aab105c21b991b9c8d9f0368837f80df4b16e09388ca66184b0c50869843c942e702e7c1d0c075e03c101f140edc87a9463d023e813340b6a470d30ea070dd0f1d0e990b720938c3bf425603afc1d8c0751475327fa43a4d0edc8774c34a47bf10ee03d241dc01d9e8c7a876b07b621a50ed7824e2329987468536053781ce80ed487a4447d02668146c8df7437e21b381b3e0d9b03710d46c49b50d281dbc0e5b0767a1da186dc88fe020021005093886441f6802e1915f4437c4367038f8193c8c9f42ab01564157411145ebd85c700e48895f51da21b44137c06d00278a209d135604220273010311d9c950c0ccd04004200a366c7244882744df0108809cc04f14767226ac2846840c55d186be8200a1271178e8ca643220fb40170c8afa1f8ba1b380dca0e06070f839180e54392244afa4450137c0a8f048b8327909e28e3f426a0367c0df8051c429f032e90bb80cc75aebb0c5c5bd41ab18624356e09388bc7465330cd117ce0c660633831a81d1e05ee02f803d5d1ecebe73047d109250d9c06e5037f0257d151e090e0a4b430d2198a3e39f0dd05b00938c31b03d903d1911f4099a2191a1b380dc20498566b2243c2012d46e194c8d9b0723106d16a3634c2429f0650cd52c2f1d86308bdb82b9064484890c1a042f016882be41a191a1e8cce0335035a80d940d7f2813427c063d0c13d0f4d09fe846242ff216e10bc40ed08f5a07b3839b81e8c8c7a83890401424e211b811bc08df03a8a1d251d3c8a7a063d028d90df88d9f03711fe4824e2329985b842e9429b029b814de3e650ed50401424e22f1d85b68562073d01e991dae8c7a047d106a91c34be061c373e140ec9429503b803b781cb607664767a31e814f4064485a306218303417a20ba10b2d15760c9e4a9a0e3e8200a1271178ec2a2215621b381bee0e3e064f2327d0aac0aba03328445173b0171c0f9381c9112bea3b44368818240da00beb44db02fec0a3889f7447f027a909cc209e093886e507230257d22280a8f064f21c810da20702852d049c60bf238f90e4086ce036881b941c8c070204afa4450151e050c0abd0bc7465330a0518cc0c67063503a3c0bdc05f007aba3cdd7ce60a7a047d028d9849286fc43670367c0dc508f284f6c27c063d018e80f55079e18f439ae82d80644213703c990f541aa51f39908f183c406ce20d2a38f81574327a09388bc74653309110c340c3705ed82f7c0f34be73047d029e8849286ce0372908f112be86e2437222a3c121c0d9f036a0d74d0df8072204df01471193c84d4026d02ae809e2c1ec034321e81199c5b3a18b406e1038d038f8840cc11e7ce61aa5211e21b381c7c0c9e42ac8122a100c100509388d9b037281bf87492895f454782438149cb04383db0401424e22f1d194c85ce05cf83a180ebc078203e283e9c0fac076e43d4a1ec50f328c7a053d023e816d48e1a470da38790d9c0d9f036a0366c0dfc0e27071f837ec0a3889b6026d02fad104e8c870244013a1ffa414d814dc0a6f1f33076a824e21261126c890e0804949c8200a6a947ce6049a5821907c10d9c0e3e064f21558157411144b8e01c91149c86d102152b958200a366c7244842a104f040146cd837ac104e84e6140f41e060f1282e11b9cb05167b533a949cfc1ac824e2191009142d6020e68257d151e2c6360ea21b380df0050e692306e1038d038f8608639e920e6215643284e7619ed4100573d20a8f1b1281941104e8aba02152a4b824e23c9d1e8c8a7a047d106d10d9c06e106fb828d9143c86fa43688373812bea0b86081049c437281be012bea0b8050f0243c4d6628da672c1929607f040145e3a15900f4c88fa16d7049c4d528f9cc83228e3e439021b380da206e5037c01bf81c8c070204afa4450151e090e02af2149514f4143a09388c9f464f2e7600aac0559088a2257d2e380724448701b4409308525437d023e828743299222817e919750c9e464fa4451691a40ba0de086f24367036981c7c0725353f0de646f3a1b381b3eb6fe178c8c3e42f62439c6bbc127112b7059a09388ca6453781eda0b241d101d1ef7ee0f488f5a463d01910091408fa04cd04eb824c42f1d17bef92e1c5c90cb436a0369da8dc539e0a6c10050938846e075ba3a790eb485320286345982d6064910cd40d0f035b0279909e4c13b031721af9199c06ca209f8c20c2f0424dd1776096a05d3b7368a470bc685e3219490d0c323804f322fd88260866103300b6ad914c32bc32941001178c84ce04cf03bfc352413c61274ef7a0ca4953e02f021751195e8c6f080c019840a2aab962a0232be2a7ccd3e08008bc6608a21338133c0778077f8f8bc278c11499c94fd2c821c8a4f02990fd388218f7be806a05c482110652465501da50a58ff1e8132c10145cb81e041eec07c407d54029a07da29980ef40f6a03dd03dedfed41271178e8ca65ef7a29580a5240d845cf02e7c0f0407c507d381f580f5287b143220122816ee8e1f438821c490d9c0d9f036a01b841c7c071406ff8526515760aab064f2d3d5149c863c5aa1040145e3a3168817c882602690269c1dec0f07078702f780be207764777b022c0c88048a029321bf91bfc86ce06cf81c681c7c0e47030c34fa824e23299815a40324537029bc0f488f5a5f2f21910091406fe436701b841c7c1499455d9bb885e3a329917ce0c660633832d81d1e05f007aba3d9d81163e730245052651b8e86e446d301b501c6e0722609b3f4e2047102408124403247bd902303b841de881181d9214cc408c0ed507ba03b7214b1ef7c1271194cc07845cb82e78173e0e8603c101ee81f4e07d61ef7a14a40f628644024502ddd1c3ec03e0e210bc74653301950be80c660633818d018d40cb6074783dec1f543e731ef7a29580a520f5747b3a1229f3d41005178ec04f42690269c0e60077a077b01e041e0e3def452b014a40eec8eef4322012280a4c8dfe46cf81b984170a7d609388ca66014a299814dc0a6f039d03dd80f783def429483d690c88048a1f2f21bf91bfc86ce06cf81b841c7c0d9e038a05270205c16cb09350eaa075d8d231ef7d00a51ed407c407c70f7bd0a580a5602948f86c76bcfebd8028874207d3041c50d628d664a73a33380cd40a560294835a81a1e06a203d421ec17fb00f974583affb45834ff687bde8a5602948ff997fe4400c1efdb12e85e3a1d1017b60bdf03d921ea918f408fa0322012287c90be73053d81261561086e14372213500d9c06d40278a1bf80e4409be064f2155852741a191a1e8cce033503598ad141001178c909c4302010a00bd885fc09e306525ff021ad9697a866a033014fd9fef03e69fedcf9490d62ad6c7ef7073e7c3d073907bbbfbd9fe6852706a30902e4713a1c550d9c06d10370837384170e9261b4e939369f9099a021f04e45185cd462178c9bf4434ca34d9199c066a06b50b5e41a1e32360bd9312e07b72fed037e88699469b233380cd4066676c50a56029483d1d7c301eb21aae2d7a7e9c3fa543b4a14b037e88699469b233380cd4066676613def4296029581dbc0e5b0767a31e87ef286b146b32539d28980cce0335029580a52076646b501b281a1e0ecf43b4229e80c880c471fbd81db17d3ebeba471f238fd08fc06ce06cf8389c0df8102e028e21350136c04f144df1bc585e32f7d9f29c17890bc285d102ec0dfcd7ee434970ed90401424e229580a520ecf43b4219107d3e8e3e471fa1c850d9c0d9f06d30366c0dca0e1f07138386c0e0c102e1faa816d908fc08fe04afae489104e842a70d5040145e3a15c00ae20beb4413a2bdcdd9c3b6d20e2852c29cf0937449f024fc09603def4527814b014ac05291a46017107c5e3e9c03b423b3d0ec80ede03b501dc01dae076e072dbf32871383918205c44aa0802849c45e3a191018f43eba1f680fc207e2e86ce03728375c1bbc0e06070f8e4897db8895f440d02a3c122e3ea105bd213151834057c445d89d6824e237dc1c7c0c9e464fa15580ab20aba1cec05c700a38895f426a08ed1137c13c60802849c45e3a23f87db886ce06f3038f8193c8c9f42ab0156415740665088a2e7602e381f270723a1c910e4a895f46cf81b441b4c091711da21bb00da006f20292a1824104e851805f5a139808580bfb04f50131513ee05d803b3253782f0c100509388d9b03728375c7244882744afa245808580a8f1f5084c58200a127115760558064f238f91c7e86ce06cf8366c0dca0e1f1c9121bf012be89be048b825fc09e28b7a426a02179af2410050938be9f471f238fd0d9c0d9f06cd81b941c3e0e271c9121bf012be902e04df02a3c122e04f1426a0fa8416f4b6b142bc81561af24176031fc1786193c8c9f4332a569824e232997d1a85ce05cf02e7c0f6287a943220122816ee8c7a047d0387d61ce2daa178e8ca65f36a2f9c0be80c660633818d018d40cb6074783d5d1ecebe737cfb06e246cf8e1b9f38012280f9c88fa024c21b85275c86ce02bc8387c2de42aec417096db193d3e59178d204318963518824e232997c283e5c429b029b814de0f5a43d2231e811f40a3646fba1b380dfc06440245052585e32f9447c2cbe524358af7d8199c0d6a03650d0cc2f64d25c2f0c2f1d0be4074405ed82f7c0f6487aa463d023e809388c5a0322012285ac004984370a371d0dc886ce06d301b500dca06f8037f0d74d1c6e072204afa26f8193eb9a94278a18610ab2ac260d0c8d0f4667019a80d940d66687b20a0047d0d461205c8e27438aa1b380da206e106e7082e049b4c4b81e9cbe181ebd0e7a03d721e9909142d6053eb3dfb1efebdf98200a1271178e84d104d381cc01dec0eef43bb231e811f40a3746fba1bf10d9c0d9f037281b89dba41b0119ac0d672f5d0cb7032e35db83d727fa43d3439b93fd239ae625c0f4e4ff48f5e85e3235991ace866a066b01a880d80d1fe0ca494e71bf905e185e3219490bd40bd6062f0317c0c6006310319032ac0cac0e8e03b001d880f0c07be03e483eac1f5c05e505e78329c0f22bb7b5e448f71916f63dcd5ee602e3c762a3b7e7b96852c7b8f3dc805c78f6dc76fcecd0171e3b7e7a503dc14527814c87b76783e7aa03d237b7b102e421f10aa9ecf83b7d7b6e84b01d8aa1705d2341001126e84a6467b219f1752c0cce03350b51d19dc0686034b01a640d7c0669080c0279909e48aa64fe6014f10818851204270492848d82668126ead4f5ebe0129919ec8cce034801af80c50351b43d0a366d0da086d2450b81b380da20da606fb81c000e480df61672244500b1c101815c023cd90a820a9702af2af8414fcb8360960f5ea0c88e7620938b51b5706a366d1b3c86d04369223e80d9c0d9f0368836981eac8e3e06ff037380e480df6053b0257d22282be15cd481a410d22869247b3233380cd0066a0333033ac19ec0d260697834380d640cff14f9a279909e4bcad5c73049c452d019250d8c8d8f43642ed19199c066a066b017080b800cf60693035980d100edf47cda417909e484b00623818a0137c07a1450b82668087c2cd64370a37190d9c06d103728375c1b76095f5d5b05bd85976d29609743d0803230f4287a34852c02948f22c76fcd46d08740d9b565501b380dc2126276680edf5d26219a80cd23b6207cda40b90e2a8e2e436881b501b9c0da7105c052716a7c293c7668783e0938bca7076fa14b00b820f9b4817230b8185e0e27438a21c550e2c8e2e43670367c0da20da6036a036a80db80ddb06f301c001c7c0ddf06ff037380de2072406fb0369c12be91141e70a14c414be0f565d700f6690ff050ec79a43cbe4693233380d3206be16a3a2a990c5c9018029c818704e223cda0802849c42a082a180a880f6643d0a19105aa88a17064f212300abc8c7a0413a25bc12dc0a7e02b8826e8210c329942e80f6643220327918f4063a0287032e90a900525429221230137c09d648bd2285cc7ec1504152e2e8b03172311c0c38c0c21236049c4323014c8791abc9104cd0d46d1b3686d0436701b440dc20dce1d30a257d0b1c08f615c021261150c048a1ecd05291d3223d99092cb58274ee85291d322b5a07b3424dd093884301df822dec787484ba049d0f19c1dbe9e0f189603e6d614485be03332333d199c066804cd01ab80d6206be06938b35974c806e1436701b9412be88f61dfa8aeb1097c17820938852c0aa2221bc123c091f03332333d1f368cce0334040b90d2006be06938389d0e2a8e2e43172b4700d9c06d1036a018701ecc86dc06f301c001c7c0dce037881c901b4e0a5f03220257d28761114064f231e81eacad62028a23cd90a729c4678640edf4aa2221bc0cd2866a033e0ef7882f424dd0938891b02990c4b01f36b0a242df0219c0ccc8ccf4334a33380cd0066a04cd034680d5c06b106bb81af80cec0d27033e0345c59acba6403172241c20bc86e14372212c00d9c06d4037281be00dfc0e4603910257d22282cbb04878e6a477ee0f6642f0214810a42b44804b502e9c0a8404ec09e70c3e905c2cce82d5015b99bc417603da4d75e0ba205d4480c03cd914fcadda77d0bbec45c78ece076fcece01dbe9e0f1d9bbbbb849baee8077ba0edf4aa2221bc0cd2866a033e012990960e91a12361e0f02e5024dd777e86b14359233380cd00666067b01a44614404a647cda2668205c8e27438aa38b90d9c06d1036a01b841b9c0da7049b2d34c08e235e51ead05e242f0a1744776e30a207cda2668599c40ba126e86664334ae954199c066a0348034e80d40067c0253225a812cc0ba715f0814500fa2ba4b07ab231e8749c902e42b730e9849ba293c0a9c052c052b014a413b60edf47b321728770686664334a33380cd40d1a0358835dc0d7c067c068b817890c5c84a6425a02e9c187c89ee431409e7985103e6d1334102e4713a4e810d9c048823fb3afa1db72293c0a580a56076faedc47ab482e012be890e09310b8f1d3aad3f1a8dcecec1dbebb3f1daf2783c171e0646170e03e6d7498866a03348343c0d4409e65da384f29da3019203c1e0b8f1daa233380d4006b102f0ab21570ec24dd0ccc0cf602532ec2d0cd40d0f03510279909e4bb4707cdace59d38cc2c0200424dd0d8c8d8f4667019a819ec3b0b094d04300f07817281334b2d612363b255d9a255110ccc8cce035896f79d94233380ccc3a4d0200219e01a1e092a424a2279909e488364f770937467701ac4a51cec00762a105e467b2ea58199c0cee034301a580d3206be16a3a24a913cc8aa6480c27d082002ec2d0cd40669033c0343c125484944279211c93ddc24dd1a6c0d6606bf817890c5c896a062381870154c8541606109374aa2221bc0cd2866a033e3aba820022dec75a28a4f0f07a14c414be053202e083d591eccbae01d4b8417919ec8cf7433e233380cd0066a03430349c0cd2224b0d3c226b820642a180904217446932349d199c0668067701a180d320ccf05532551034f08512092509375d348e9d4755aa029076fa17042a88891e07cda1999199e86694667019a00cd406b10693819f0188e062803d0aeae4752e129a09742d1c02ed288c824e212c0174e095f42f02243c0a92045a02ec04c583230e9dd123605c107cda81bc6b3c37331b9901f454858861e030e03cd90a183a911d4b84179752c282e4a1da1331283412c1c90433d9199c068604f32bb68279424dd093884ba049d01768502c85410543015101ecc87a14623819104612a16c50a9a1b380e4086e5072301b4412be943b088a01c080970157a1dbe899a5a9f052c052b03b7d6a303d5a1dbe891b16a7acf6905c419450ca086410b519a2992e883b7d0b820f9b5037a1fe852b014a453ec3d5a093884ba04afa23d809308480024503d99150c0529168e242b56a3c24dd0ccc86694667019a80d62067c60b730bc1f37066a06b316f78200220bc56dcb6bc200c152065d444a02004100509388bc643292e4810c1c39f045eb0317818be06300318818c81d1c076203c301ef80f920fab07d701794179e0f9b45c3830b8185e102e43c8a389d0e288715438b238b90a5806ce06cf81b441b4c06d406ed837dc0e000e07071f01b601bbe0dfe06e701c901bec0da704afa50ec222821fe1cd4828781eccb9f803e8a8fe81eac8531063d07c9d0a7c0a36428d223f8104e89bb4457824580af2050c042fa15790a9213aa0b54056e0587ae4f10aec055a050b8b4a94f74e6a01df4e7ae0a920a96062b8b46878da14b1c5ec2f1d194c8c5a02ff018e80c308609030408ed11bfc8dff46cf81b501c8e0712065d217705bd42f1d194c8c5a0372a1b991b9c86e843670367c0da206d4038d038f81bfc06fa039304450193c8c7a02ff018e80a1c0618465d218240a901492178e8c5a055d82aac287686e54373237390d9c0d9f036881c681c7c0dfe037d0327918f405fe0287018610c12149214bee49608008bc65cd021338133c1a9203b8a14b02784171009388bc75cc02293c0a58052a078f81cc81d360c2e061781e291e2e079203c801dc81e340beb4713a1c510e2a871643670367c0da20da672591e350f1d06dc4a1c21b381c1c2c6e0802849c45e3a329918b40c2e06178e2f41e2e079203c801dc81e340e9b039903c7c17d68e27438aa38b90d9c06d1036a01b701c0e0709038e037381c1e0da704afa50ec43fc395242d5015b872a20b0f42bb015e4163608274227050c1165c8cbb188d1a8f0f1d040142860235908d4889b0457882784fb250a10a720aa7030e0de5c317443dd0ff416a8161e8e074382a1b380da206e506dd96ed8200a389d0e2a8e2e436701b440da806dc0703837381b4e0b0f4a1d815e411ac844e104f0e3e06ff037380e480df604afa4450151e09175aa91e351dfd36fe0939383a093938a3452781568156c0ab71c6f210c00a620a5f02e20e3e01e36879103c901e400ee40f1a074d81cc843fc887a06cda369d0d9c06d406df0381c1c340e3e0717023fc31fc38fe1b4f383c85e3a15e00b0a0beb463b84f0864dc1001178c86525c6fa2f5818be0630031903d591ecc88e6053b014510d2086914667019a00ccc0ceb0693033bc1a1c069a11258d6285534e339c004e371170ee3661f360efa1c5e8f1b9c5d8e33c1e3e0f170c7f01dc81e340e9b03990e2a1c1e4e2f508008bc64267013400a620a5f0775a3bb914ec2522434821a45199c0668034d02a99150e596e687c154470010bc6432922f5818be0630031903a380ec4078603df01f241f560531052f81e451eac8f6651fd01f456e64856e02d50555d089c411e0802849c45e3219496f92852a1c32a2f5818bc0c5f0318018c81d1c076203c301ef80f920fab07d703e6d170e206f1bff8d6606e66373203e8a90b14a0c061c030f0257d28760f36428601e4547f40f56463d029e870e0082742bc8e1a90b1084c402b80d0c8193e8e3e4893072082b8823f809b4089b0210a441427f424580af2358042c4215c1a1941710194cb82603b88e169196e065c1aeda163831fc1a7235e70f1a1c29ae1540f980f6f70770f1f078bb745878b83c7c70928f0e077dadffc6e640efe4f1aa63f8d3bce1010f9cb7fe4c7f01c851b4c07061b9906ea43e9463f81e36b59e1b9906ea43c74dd1478dc381d0e0a86ce036881b941b76095f4a1db3eb9c032dcc90b540e074382a1b380da206e506dd850ec11ac844e2aaf040045e32e015133604ce04cf0397c1d2e0779077b81e001e0c0785077d2e0350860380846b3219a81a1e04f05acf0dcc80efc8c5b4a5909df4687a19a81acc35981acf0dcc837521dfa6ccc343e0aa20539dbfd41638dd4c3139b4ecdfc465342f1d194c8c6606338c9f9bf3a2e9c6fe61782279a86b643350365cc18c19490cc0da761c0e87064367036981c8c0721088a019410ca28641315d1660466701a180d3206be1bec24f350d6c866a06cb8df69152e1831669f0aa64543b69d85e32567064701a7859b0862e8200235fd0cd40d0f0279269e1138c04e216c72136020641271194c85c41ba40dd286e98852c1a1f055106e9cb7801ba3229b814de073a075583bd80f6c0f5a43220de5443fc37a54703ade8d0d9c0cee433ca1bf8199c0cd60292235a80d1009be09e684f29b99090c43dcc381d0e0c86ce06d301bf80e420525464fa120018f40492447307a483602ba2c88b4366d1b3c86ce06cf838f81bfc0c9f4292a31ac18f4048003d22239814ec04924677233bd199c0668034701a45ad1c1271178e8ca642e702e78173e05d0074301d780f0407c507d381f5812ae065903d8a19106ec2a1fe46cda36791b4e86ce06cf81b501c7c071007170327d0b748c7731e1375f42c72431862d03e7d0b54373242b70381d0e0886ce06cf81b940e140e1b071d02cb90b2c99490b790c4683e603dbdba343c7c1e2edd1a0ef207806e8d07be07d583139b95c1e480f20dd0a1874d2fa0ee40f1a074d81cc9acc41e390ee40f1a1acf37328200a127108dc047068a9335642a08ba2d9ab416a5a8cc16a8afe416a80adc045002c52411d2a68381e09388ca643230dab86e048e8e03b101e180f920fae07cda3d992d8421fe0322065046b3c36365175038f90e4086ce036881b940df006fe072301c0812be943b088a08ed1122e36b14292a17700a1c8cba429f01579142e7b466df88f061b52a14b03c841b940dfca69e08028bc751d68dbb9133604d204d381cc00e980eef43220d9940eec8a576d4b36ea1b73a397c6dd01cca1dee0f1a429636a58b610d6786dc036a542960295c1d36da4608008937424e22f190ca48ca642670267c1d2e0eee477d2191043fc36365175038f90e4086ce036881b940df006fe072301c0812be943b088a0245c4768852542872dac50bb005dc065d214f8195e855e436521430199c0ee6468d01ac414ee09ee425a05e09b0528bd5140cd75e09388bc746532319818ce0c6a074783b186bc63d9e6cc236701b50ada8074dcda45687c15446d3b05aa6a3906524657a1b291b2e8cce033501af80d6c13cd191c018b9606abb320938878943c521e400e640c7a032208ba8193e96de071f21c810d9c06d1037281bf81c8c072a03810257d222823b45b3b214f80abc8a170314078885e3a3299197485dc0663a3059ae741005178e84d204d381cc00e980f0703bb23bbd0c88d99631f8523245d40c7a029227e5064fc1005178e8a1f0473029d86c9e365142690269c0e60074c078383bbd0c8822ea1abd85249b260d7dc78dc1949291896ea0d63049c42d60d7dc0f148790074d81cc81e3406441b1288eb46b3c21fe11750d8d91c7c86ce037281be00dfc095f428716d9824e22f1d193e8650463b8445117d69a290723a15e012be8d9f02c42245c0e2005b10b791ba91cff049c46cda36790da086d243670367c0da20da6071f037f81b9c0df603282257d0a1c05562db30bc7463b8d0c817d685781039216210da805b1038905ba824e22f1d0c8822e3117aa1b381c7c0c9f4328231dc22289a2905f5a391d12be857806cf8245c0e202dea0ca48caf43652365d199c066a034301a400d3206c2033483478154c9544050d8d6310a2889af18df0a760a2935dc0a390c9f471f21b380dca06fe04afa2a3cb6cc23f8413c2f1d0be40be603a235aa824e21b941bae04c512bf049c437281bf812be8a8f149d049c45e3a3c6d0f200e9b078f81cc81e34078943c5281bc318a0644063d02fad45d40c9f471f238fd0d9c0d9f03728375c0dfc22f5437e0257d45c6891711da26341140c08fe026e013150ab014721d7ed2b613d427de174e6be60ca48caf463782a1c143614520b48597a0e90852c5b69043e0ecb0e07438321b381b4c0e460390b44c8b6121fe9a9e0d5f10c2a0f9b07b703dfc1f2e0efa0c9313cd861f865e85a7046084efa54fc5134b6e0081889ae13bf0482054301249154c8510023a04b1c51f4327d16f498f21c7d0545195f35746a8b06fe46ff21b381b3e0e3e0723912c82cd265b83c881cc40ee2356f1e3705d4177f05a60309017046a800e9a6ad335664a790f1603c60d4c51ad48d6b435b2d2f5199c06680335033b81a7406a00358819d80cf80d9702f12d520080089375aa4a24e8174e09660b2f224990a54048542010213c15b6160627a224de126e86524a461528878b81e400eca8772029925d187c303e5d20e293c84a79098e04c78d4bc0ee20791049ba3c581e3c0731074d055041e36878c4a790c260308018541f360e7b077d01d659d44d4900f9c86150f250b4f6a3b0c9f471f21b381b3687fa0928965e025e04a682bb015b8587494ec200c82e1a69c15d82c4c2f1d6a188abb105c21b951b9c86e8436701b440da80e3e038ab4c69a7004450699a34d705e3a1b841c7c34d34328a37390dd0863c063b01b440da80715575d06d0495334cd888a34f4824d224d9121e0489595534c5178f0ca64328219450c820c7619752cce0b610d3850dc286e44ed2a1b380da80e460391044500ca08641064316a4964e0401872321c910e4c86ce036881b500dc206d0037434d3836701b941c4e34c00200a127109348936447b811e8a9ac2f1d1b368da7436701b501c7c0e2e1a350651832821945190cb2364ad01006087c3c6e0dc886d468d934af33d50d6a435b233380cd406b1033e16e9875f81d45348e86e1437221b380da80e2768d90c06178d052e154d335d0fa1040045e321338133e040421c7047c047b15d28378037ad439c2e583b2c2e5872d42e583a4411a911ac845a022c132586cbb43d82e5017203b642e3c0b8c1db20ca486600657a1b29199c06a0590b0ca6437f0391826061496220c1c920802849c42088104808dc08de046f812b012b40ebf07630206c0b88d1f6160e85fa0c5d345603a4ad18c133404984370a1b890dc886ce06cf81b501c4e06ee037e0d1a068b4075145e3a769518ec063c575d0e9b482b829580ea28c7a146f099a024c21b891b3e06fc074da29580ea28a7a6843052868ab045004cd2dbd83020b0682960e9b96540ea682da215b875bc38691c3686ce06cf839181c7e111403282194518eed0ca126e84b402c905d4849ba53b4a79417890bc28ba615bc953e8a9d26494334c194929f817860d7c86c04b732333819ac0ba606b395a283670df78a02065285e3a8eb4c78c2f190ca4862e4b740d09d0c4806040657ab5b141ac2f190ca485ec5766235a90cc05b5e18f428da15de04592065077a03be03bf90f02341449e6a1ad90cd433ef433e141585e3219493c6a9415467b219f119f68cce0335019b00d7c06b606cd018b91874501608008bc6435f235fd199c066a0333035a81a1e06a21851013c964aa05ec44e38181808188acf2029265c0819062e4e86859482eb04b989e6a35a9199c06b1375308b608d50400449ba634c3afe8461502d822389e5416380b8a339e430701854184c061019e8026699e541b951b9c86e8436701b440da80e3e038a81c999d24ce859d142f1d17cc0ebf07bb81f181f4ccd7667848401424e2104408dc08de02990aedc24c4cecc677e05324ac90bc643bd01df00f0205ec46b521ad9199c066a034c81ac41b2ecc12178c898e04c78cea16752877a03be01e040bd89540282b339667450bc647bf841692a8017b2178e853257770532596b04014299081bd29dcc55563b6332e42b70cd2067148eaf03be3360829920a08607018242834305c5f5c29f811ecce2e0ca48caf461f21b29199c35de175612e60802849c59bba104408dc08de075f810f99c0c40b95dbc14c8093286e146e3a1b381b4c0e270383016a8205c162a2cc08cce034301af80c5c861c19b2210c066c0840145e3a1344134c050c04cd0114022fc84fc4b3e8dba85e32c8e013cc8bf6633f043e02860266986842f1d194c8619030d030d8186e0bdb2cef0937436025c8d19ac0d3706b38cbcc553424dd1a6c0d5f06b302a990bc0896a0ba9093745e32194914ce0a6a075501de80f68093e186986fd10d32869a54c5233380cd00d6a1219a17e40a18099a02280b5941e8e88fa02982dbd849ba2f19178e8652592b8ca3d655c32f203172cc09086c30a24333219a5199c066a033a01a400d320d7706cb8597d14ce0a6a075501de81eee093e0dfa211d8187c84c602990b3380bec05f9166b22fad0a280c8607a3a31e8d52c194965f232be1edc0f9a077d81d681334050c02280cad80a64b35a126e8652433081980154c972544b505e08200210050d7c8d7f4667019a80ccc0d6a03650343c1ab60d8f185103db81f340efb03ad0143013340450195b0cb2909a8082e020621088108c32cc0413a11f015cc042146d5236ad0d9c0d9f0372836e8bb3c366d305c1b42658e13c21e9c88fa126d0bc64329232bd657eb2ba02f62b359138ccaee170c8649566b218f814bc3d7a170c8636166b214c07a741b851b8c86ce036881b941b7608ce44539767875781df00f6807c602990143013340450166b21b850dc48dc643670367c0da206e507230393c1b760702088a0233930740ca64317218700c500f3b58bf832e914fe5faa08008bc6591e82f1929ce326303172ca190bc8c86a126e8bc643292c67d17ec05f904f321a191a1c8cce0334033ac19ec0d2606c381a441abc324e426302638131e0a9b054f8505520b48a6a07bb832a80b800a27063f03d1d53e6053214fa87ac835f21b01199c0cd6067b034dc645a898e04c784169642a32555b1d04306481303119ed06be46bfa33380cd40666068781a898fdc24dd178c8652431722fd8606a89e64330019841a1e85e04335017511a6ca48608008bc6591aa2afc0ac005e607bfac1e080a42f190d0c060509e508be19110c8b10d7c86c04667033581a6e1bf42cc1062e5914a313981ac19495314319f461f26fd00c4816ea1aef0bc644c70263c153e320518cfac8540c5c8c3e430281af109e486681a1d040045e321af91afe8cce03350199819ec0d0f035104169350284f243030271c615a405263f286be46bfa33380cd40666067b0343c0d44105a4d40ac64c27941001126e8bc64329218b917ec05f902fd027990d0c8d0e4344a33380cd0066c0333033d819b60670067501a441a8e04a6482d2225c14d410144513815d011dc58860802849c45e3a3aec0f020f8607d30c5e81f2eb0720838a14c8098c0a9f028601140631c8430021d010f0104e8d9b43682369d40de86ce036881b500dc20ddb06f3038f81c9c0dce0392038b822283199430102f68181e0c9e4635831e80f5084de18cfa26bc13cc8d0e4687a19a00cd4069106bf828b90c5c8471030e0c16824c42f190bd8ad8e06b5218b9199cc14a178e8beb4f2aa18800bfc0a7f2fd3040045e3213600bf813d70819049c566b21b851b8c86ce036881b941b7608ce431403cfd08b4095f453f02eacb8a4127108b4054a04afa29f82af42f1d0adc316e0838ac4c529ce85f6021801430133405aa18a0117e85e3a13180a180450021f016a822fc86dc46dd236ed0d9c0d9f03688366c0dca0e2706f3837180e0a058a4587ab2f90c100aae18670beb849ba2f1d0ca4b13742e602e680f020f8607d302ef929ceb0721898a10c01f2e85f60286026680b54117e42b701b711b7686ce03688389c0e0a0beb42c521820587cc330624c8eaf03be01f18625e3dfe0d64a9881acf05321050080a5205c8715566721b441b9c82e231fc178a0ca4b0e5188ba263c282a8cf6467da33380cd806ae0358836680ba80caf43300bbe849ba2f190ca49660466701a180d3206ae0358835dc0d7c05e242f0a18b90ba205d4430e030f90cc0096a05fb0c0d5195e8aa64278210c01b2e8501033501ad80b340b3b187883e681df6075a182b06074c56415b80a18099a0228016a822fc85994c6a0dba82db2389d0d9c386a1434a7ce126e86524533814d01d54077a049f03db90adc30d3055321a690d3886680336035780d6805d40bc504c60286010f80b542dc922fd062005ff84fe85e32c1f860e4308e44c78c2700ba80bbe585da33380d400d77035f018b9187c85fa02ce05808200219981ad430a21856235fd0cd40d0f035106a0509e48b074583210a008381032178c862e5850a19a81af40c3e45fb017e8350293d9160f2b8108010bc6468781a780d44307035030bc64357235790d608cce0334033580ccc0d0e06bf035ec3502862e45fb0c3e849ba17890bc2b085449f06fd10ba8869a43340d5e98412333983fc53f032942f1960d4194a0bc2b0612cb7040045e322afc0ac005e602c021a850d448668033501af01afea61229ce843660c10bf602f6218140c0829ff056d85808343035dc0d7c062e461f2198017ec0caf4ad31a8183300652820021ac529ce8cce60b1043c119d148b094d304609fd15bb161f0867263f102e0b130f3e450b0f2e82ea23338357435dc61f44418817459d4350429580a523d1a178e8ca6462d0319818ce05ee030c0c9f853f11e4866701998a9d410050934883b0931090f0931040150500b2d5205c8e27471721b380da806e106d3925085e322fd813ccad7946670686820022f190ca485d11814a13380f08b5ae0800893745e3219495f5604f24343234391a1e86884667019a00cd40cd60333019b819ec068a0693034bc1a7c0d4f0365033a81a36069106af01af01acc06790364032bd18bc0c5f0318018c81d1c076203c301ef80f920fab07d701794179e064917e5abf5d0804224b07b32297c5fe6893a353b0937482f212e80a8804be04bb853b40f4285e142492175116f605c1023c240601f368a170513a3cd9510884d408172389d0e2a86ce0368837981b9c9b220800893742062bee420bc84be04bd053b40bc285d442e082c7cc12c1001126e8edf4f078bed80818afb9082f22a18097c0f6642f0a2e3c13342e1c07cda16f85acaaeb6174e2f8d44d58c3e849babec4094c84b015f0af58849ba25e812ee042945c7815d170ec1001126e8bc64329226f80c0a050117c4827990d0c8d0e4667019a019ec0684034501a901a9e06ca068d81af0195e85e517c684179150c04be04bd013950850bc5e126e8ba7025a0b5a461f41001126e8bc643292135017ec2ecc462f0317c0c600632074701d880f0c07be03e483eac1f5c2ef8076fabc985e802f570253212c0174e2f5d466701998081889ae04d583d59187c8530047d01af11af486680335036380d24064902e52dff834801b1857c206490f0781729706c100109388cf6433e233380cd406900363019a40c92040c4f07826b81356099a05c783d591e6cad4f453d0af845744894e5c1b0400449ba12e8150c04be07b32139514bc06844342a33380cd006b103630333c0bc28649020622dec135c09ab04cd03d591e6cad4f453d2ba28200224dd080404e20214010981ecc8a5e1785224e8097c2f15466701a901a9e059e458f8b17835001ac40d8c05e1432482dec5c380f9b42df040510b225c96126e9e604697a1a61199c0668069d01a800d8c0cf7032481299174c0ba705c782b6c5c3805821f370400449babb245db404a645d3825985dc20c3e44d58bba5109c1e60424925b60697c1001081886664667a33380cd00cee033b2db886bba1af1199c06680675834bc19deb90608008cf6467ba19f1199c06680335033b80cec0698033487980081888365b710bc64a0d8652833506b68200224dd12740a86025f025e812ee2eaa42140bac516fe2e924d41a31781d1c076203c301ef80f920fab07d701e851ecc8a5f5d5f0494529705e185bd82dfc0b820f9b43222ea08200213950d0886854667019a019dc0ccf0249220d8206410010844040202140ba4920300b1f079b228585d2aba3a5d2819ca1a0c8cce06a7859e8b92a33380d480d4f2129058e080c084a826cc1001126e8bc6435f235f91afe86c04667019a00cd40cd60333033ac19ec068406978353c19d40cfe0348834ec1abc0678068781a881b1e0d6704f3213c920e204ce026a026f85b6c2dc0171e8b6d05c72965b462f03a380ec4078603df01f241f560fae05e783b7d5c82893a02a202a18097c09770a76817510f4284e547b3217850924858e050b8108808040a5f05bd8170408f08f9b450f826a80c8884a6126e84a64f30025996dc4246c5bd28b7b1718165b8200224dd0bc084be02532798008188836020c896b85e32194918bc0c5f0318018c81d1c076003b101e180f7c07c907d583eb80bca0bcf03248783c5c340f9b44cd010f96a7c24dd0b7c2be11707a24e80a880a86025f05c8d09ca9fd10bc1105e4258010050938899a16a7a10e80878082746cda1b410d9c06d103708373823c8126208008401449ba25980a280f5644cd031e853ea2d4f47b3210e8087804e20413a10311b3689ab036703cd91bee0a7a0a390400449ba2f190ca485e142f1212f83774165b462f0317c0c600632074701d800ec4078603df01f241f560fae02f284179192e0ba705d30783c0b94099a16a7a10f85ace3e6e0db88dbb436701b441b3606e506e301c140a64542e0e8a5bb21c8c0e3f353f05aa021f024d911ac9d4c1b8d0492428f048583292329cb3041001126e846c046d012483a441269240e0488104f043e0eb30400449ba2f19099c14e702f6217811ad48d6b435b235bd174e0cce0334019a80cd80686034b01a640d02067c066b813c9154c84a64fe601031084c084e12fd040045e321af91afe8cce0335035a81a1e05ec426709e686ed8379809bc13fa093884984370a1b890d9c0d9f037281ba89eb42f190ca48d6a0365032bd37e8a433469b22fd80cd40d0f13cd0bc648742d47866706ca84f325ba8343450584f7412296b042c1d08382b6e08008cea0348aba684d5014e8513c2aec155620b84372a1b991b9c86ce06cf81b441c7c0dfe037d019100a4a8c9e463d050e83048beb9642080a50c1c2cce081703e6d0f2285ac5a7f0686034c835dc0d7c09e64553218b909ec30fa59ac86e1437121b381b3e0d9b06d781b941bae06f8072301bf059c88cce0333033ac19ec0d2603520353c162eb4960a841e86194cac6354f821520c574b4310bb4062803d0ab4741eccad1c42402d1b85472c6385430520820021005126e897704bb0167915ce0574024221031147e841404df0209d08b04c6e0800849c482f212c012be890f165d8b18c1ecca9f342a101e8559e6052142792241d1a1c86894201015d00cd0066c069d8351c15b64052080084014653226f809c4040c420a0209d08b804c5442fa17700b700cba431d1aa5834301a401aee06be04f3218b909a80c3e44d5013d81eacabe114fa831e88854100509388936424d211f011ec090f0244900a8200a12711c4e8715471721b380da206d40370837381b4e0936424d2243c09122c9812bf056e2a170486045d04c582a081524151e07a147b3226fc51fc100509388bc750378aedc126c849a423e023d8104e8486578b0401494a049c85e3a1b850dc886ce036a0389c1c8c0722088a0194126100c8717d70936424d2122459168479104f049c436e236ed0d9c06d1037283718296e257e0914064425a9063c17d70a7f19750401424e2243c0912095f5614882782ce0b0682c7016684cb6861e079b2b1690ba20ba71014a183857008541054b8b19420bc8cf643c8a33380d0c069002792af840a0209364623814300f42a68d15ef229f8113c5c52150c0f6642450191053ea049a4370a1b380df006fe028705259616a17680bc086b1435923599199c06680335019980d080d0703488343c0a182c3e43070ae010a820a9702a20311c57c207a1449b29a340dc2abfd1b8d040056180ae01152e0544054303d990f2284f24272a100853f8851442389c8683c8a18544ac23e6e5856253f57010541054bac238372a1ba1345286ce036a015c8ea9416b0581e86b14359233380cd00cf603488417957c204b0049b21b85576e86ce0713840b80c5007a1450b2bde82f0217890bb0202943070143057ee8cce034801ab057c20b86449b22be80c5006e146e321e850d9c06d115ef239180e040a7e22450666067b034bc20bc84b015e8a19a00d222be1049b21b851b8c86ce03688389c1c8c07020817044500abcabde053f9f338238823e80a283d5a09388c5a05dd01b851b8c86ce036881b941b76070c04afa2d5808b411aa08008d0e0350876310c50059c02a321609159e040c43c8a13882794257d0dca8dce437421b380da206d4071f01c540e4c11140328a31dc0c74aeba178e86e14372276950d9c06d4063b818e81c4e207217d729f51ead093742f0212f00a400f6654faab948513a1451106c11da199c199a08740401424e210f0104e8d9b436821b380da206e906e70257d11ecadb60da0209e126e8ca6425e014801ecc848a0322012690dc29aa54367018e80df006fe0723032e90a1c05480a4b0a77154d086734fb059a132da18700c3c0f3645c78adb03c8c33380ce40b3b08c1049c449b21b850dc486ce06cf81b940dd4095f444f04b98200a24dd0938ab1b43332333d0cd28cce0334019a80ce80686034801a580d3206a0035881a141a4e06a8033e02a990a720c47031401e85142c099a158ea12e8127405da029e217850bc08a1f02e902c7c54000f9b4fe88acc013cc84f2426a013950a408480159b012610934847c047b010e880541b850dc486ce06cf81b941bce9b22126e8430021b02bec4052847602cf2145512ec04d4029003d990914064405470126954969a8704e710be882f22e9d50d424dd54e484ba049d0176813342adf450f829e855ca2afe07cdaac29086008fa12b0a4e7c49b4279909a808fa063d014711bee86fc43670367c1b3606e20a4e0936957902a990a7886964697233380cd0068406930353c0d4206b255cf0699469b21a71199c066a033601a101a4c0d4f035101ad00bc086284d870d0e4687a19a00cd40d2e069b1f9382002100509388f565556214e4553e868646872343d0d128cce0334019a80cd8068006a781a441acc0d4702f021644188e0628028601e8554000f9b4fe881031082809ae021b0145520288471059d025f9090004984370a37190d9c06d106cd81b941b76082744afa10e808b064a2154c869a434e219a00cd80cea034881ad0144e851442f0226b80ba411da0800aa8107cdaaa48081889ae04f3210c00a180c47031401e854d1a80a60844045602002100554f604f242180211c12fc850c086581a09205c066a0b6101a503b14209e08009a8144d70103110ce04f244df0138009c407a147b3228580914064405472a4b95248417919ec8cf74667019a00d0c0696034c819d81a4e0aa6429c814f10c500a1f03d0a28581334040054f983d990914064405470a92d137c09ce0273013c909e0a9ff0218013500818849a485f0219c24203e6e149c971b42210ba715232266950d424dd154c8699434d234d90d388cce0334019a80cd80ceb0693033f80d220d3b06a70343c0d6805e242f0218a0166c07a154f983d990914064405470266853ea0f564513a1451135c04710258812612cf88b274370a2bf80d9c04f244df21108200224dd14ec096707ab2a809199c0cde033901a180d4c06b113ba817890bc08b36059d82c9d117e079144f32997015fc082f08710ceb069329f99346a5618200213c9105c13c20800840c426ca65c85c781e4553e60f66447d031e94f8428fd0a4084e2120f048a03221f95943901f45515828bc149821760534c0f9b54eb8417919ec867c4667019a80d0c069906bb81af80cd20aa64317230f909eca4c609600b8714e8229dc53808aa649e98666879b2a628154c8539053b03d5918f4298348172389d3e4e86ce05d5019940c420e4e0cbd049c453b82a990d328d364667019a80d080d260687818a05306902e43c8a1c510e2a917a4d3c2367c0da209be1474837f81b9c0f6651da095f8200224dd0b8205e254cc225a8154c8699469b233380cd40666033c044a0b2f4100120bc8cf6433e233380cd406a00357019a40ba8859c02c022c190ad0a0da0d348d374334033580d7806c0061f062e82e305b08527c8cce0333033d80d080d26082f212c052980791449ba551052c28d7f4360219a819ac0d0f069b869e109e48aa6426a026f80a7204b2053b09df01eac8c7a0314087f93bec24dd0c5c8c3e431401af10f428668068701a6834f084f2455321350137c05390259029d843fc277c07ab231e93b8c29dc154c8d3643350343c188e062803d0a1e4534f0a8e907b321910151c8b8e0d0c069906bb81af8154c862e461f229dc09ec105e433e219a80cd21a780f23093742f0217850ba20b7b05bf817041f36856e147185b0852408cce034c85c9512d42a9a126e849c46532199819ec068403450349820bc84b004b50259809680aa6434d234dd0cd00cd6068d81a440d7806c0028a018b91eac861c061f2311c0c500c7a03d0a279c13dca8e907b321910151c22e350a9a85b1098405dc071f238fd0d9c0d9f037f039181c360e4f0292a4450197485b64517865e8200228fd0a4089060206226ac27241001126e849c5450a40b90960096a03c8a1c510e2a8aa648bd2367c0da20699434d234d91a6e89be06ff03738199c066803350335812be8666069301af01a1e06c011da055100c5c8f6644f3230f9449609ab081906b143592359d0d688cce0334033580cd80cf6035e01b000d38105e431722a9914ee30fa126e893a02ed0a2850d6286b246b3a33380cd00cd60333288a82f02178516fe05d44b9185c951abc86b04317233380cd00cd6033301e451a1c069a06bd85510154c8c3e427b09e687b322a3944241af00d80062e461f2a1d051001e460bc085d1032205b090b6435991ace86b44335033580cd80d0f036001a7013cc862e427b0aa68aa20791827a0a07849ba16384cb6861c030f03cd9506285c11429a24e80bb405e14358a1ac91acc86b44667019a00cd4066c033301a101a5c0d0f034e02a990f228400443789f683fae10320800a84442ba016700bc286b146b3233380cd40666067b019e00818905e4435943d82002a0d5199c0666067b04179174e05e246b3219a80d440580458322b3c10cc10320d4006b102c0216442f143e6d4e620791449ba14304f9e84ba049d01768502c954443332333d199c066803588349c0bc085e150ba018a00ba20b7b062383d992d8421960f432805055321a650d388cce0336034980d6805e14623818a016f6206f03d0a85d01ecc8a8e451b040053ed09fd90d0c8d0e4687a33380cd0066a033301a441a5c0d36020627f30d454100109e489e653f3a33380ccc06840206220d83f988d2e4334033bc0924848220d10400467701a580a789fcc0289010310c5004924667a12080cd0068509cb0481022b025f90d008cce067701a180d2c049244f32144829e410014eb6853913dd0417919ec867c4667019a819dc0686034b019a40a7895440279227990a241fcc02492213820641005126e849c425802e9c475004b2053b0259c1eac85c81037831e843fc278e13c2a34391a1e86884334019a819ac0d3b06a7035980cf205e0424921760166c0628024009418164e87a144afa159415b48549022d01050098a88274d7b0dd78435055110ccc8cce069d01a980d620ada0b688b27827922799137c04d413baa33384ef8062813b887a1820021008109c04d942492341d0cd033be08008d06035301ac53724100108028666034203498081884e5420a028e80a4088274240011600af2085f46d7a1b610d9c0d9f06fb81be4143c146a0802849c4553245e94d628699469b21a71137c04b005d3833380cd4066c03330343c0d6805c810378551013cc85e050ff01350188e062802ec01e854a0c095f42a4811680a0c8deb46f7a1b381b4c168c46ed0226c098a8916104f049c4617040b90f228e27438a21c550e2c8e2e43670367c0da20da6036a01b701bcc0df7038001b601bbe06f606e701bc40e480df606d3844504dc085391385212e812be850c10ff064a1113c055e44fd214084f5410050938850c10ff015794de4105e4258029d812be8f564547813040a920986063d0287809d409ea0235228d928560586042f8827824e233d90cf88cce033501a180cd215440314027990f4284d402a485b4c27f4178109b28b36020e0b27824e22a9922f48699469b226f8199c066a0333033d81a1e154404f32311c0c5004d403d0a28584d90105e42580257d0a92045a0a0d049c425d0257d14fc089e09fd04004fe886a05081884d40417026b809e48f564272a29e811f40c7a029021471090006fc4a770498882f233d919ee867c4667019a00cd40674068301a180d2006990350019d80d0a0d27033482a9909900edf534da18393074311c0c501e0f03d0a99ed4d1a0f9b43c8a10014d1e040c42ba266c82002100933b41005087c0b9608172389d0e288715486fa1b381b3e06d1022c01b700dc206f606e70126910b643b60800a672420101e454c168436027921395120e14820800840c533303e6d0ae80791532e2219c09b28b06428a216f823b410f8172c0791532e213650a2884710e4303d9909c428fe278010024a7284c604c70263c099004c9054d82a7c0aa2263a031721af9199c0cf61325a1d14e17410014c8c8408020483a1d303c99090e940778077f94158200298f10eac07b4020282038802c98291eee981e0c1c262f453301ce41d54077a07b501ee81eee0f7b12e707698329298a10e5c074a077f81e10353650560800a61b473b01d581f0c0f8f020282038200a8cce035306fe9189c5a024c308e8703a2a6079305231781d1c076203c301ef80f920fab07d703b7d3c1e0791430a897287cdc981d1d7c0fa64a95260243a301d841ef60faa4a9525c94533039bc0e720ea7075501de81ed407ba03b4a97380c5c933e035f235f91afe8cce0334019a81ad40d4e068781a880a6425e4421f02e384bca8c2e2723256107b723c5908008bc64d40a975c0818886702ba013c9202889c7056705ec8200210d8159e04190583a1778595c10050878043a2d87060e029907bec1edc8b964ac3093743292957916f605de12b522e5c1736074003a101d701d76078107bb01f100ca80edb52be018b90c1c06280312896180a6425af09e68f1e820022f191ad48d6b435b235b91ade8cce0334019a819ac066c066f834680d4c06b9069381b101a2e0d1f066b86f3016548b2644f38103108948bef02bf027bd0844061647cba27681354043e050d01ea118fc1c98051f87b08840a170016fc061106b527220199c1bcc0593234e856d42f190d7c8d7e4667019a00d140d6a03380346c1a9c1bcc059522c990894862804f3827bd0bf841a64ac080ea3e4e40ba126c849a447b81224413c100540de253b4053043e4053254f1296a54a92ab895644a94873803a0a55083aa03ae92a8424dd178c865242e602e68173624ae177d24954a9b1bc94b3086a692a521d210a649522126e970d094d08d7039603a581d5c0748529f01d65087c0b9640e9060e40531926101d263585e3410f00874209e08008937507fa90b04a58840a040b01288128c94be0a583a6a4a5a6a3e278219e2324c6eaa08008937527f21278127c093f05d389479102e8112087224aa149e05310775a23985134944c3752a51a430713c685e326ea53c701c9449e322fbc184c724a31fc1bfa42f021a990bb259d6194c8d9b436821b380da20e3e03920650c64dc1b95345286ce02b80381c1c340e26071f19958200224dd178c8652524e892d9157c0abf02b00158417ae0e76039e03abc0ef807b407b583e181f0e07c603e401014101c05e602f4063f848829a8542e882dec0b8405c105dd880e91efe860e0b610311c0c500c4e079da5a01195e84ba0365236591b2e8cce0334019a819be0699035301ae41a4e06a80362034780b28861642cf231f80a58097a0455825d8154c844a429d028680a4021961eb7093745e321949495085cc05cd83bfc20e293c64359272510cd00bef06a70b26925221cb80ef081120a5491ca493c8e6f078b214b0486690e74861249540890400449ba293c4924840802048251c094807314c9304f34d47c91a048e624304667033d80d0006840693035a81b0e24841241a1de048663c5a14be1ec2126e84a642ed06ea51ace8cd60360018b90c500c4e0312891d914be3bba210213cd063f99f3852f8f5b8200224dd178c899e026801de01dfe04a645430120851f410010a622462440b81de01dfe81124878840045e321949157e056103da03e18080a080e03d2a63f8350aa44145dd831382d008caf4543012080d948d964667019a019be0699035301a04154c859444bf214e81156112a37f485e0435321768199c401648608cce0333035a8486a0f1e078b20448aa2090c537e893cd227b14e7485b0699035886fd020e26ea60800893745e3219490bd40bd6062f0317c0c6006310319032ac0cac0745074701d800ec4078603df01f241f560fae02f282f3c194e210d11f5a293c0a620a5f03c8a3d591ecc862811fd087c8094c8cf6467ba19f1199c0668033501a401a4e066911258103108e809ae0a2b040045d3829d811cc0514434821a49199c066a03330349819fe224b04b5a223c20648f7d0b821e5b435f21b012dcc8cce066b02e9c19ec0d670b7b905e8200224dd09388f9b5152a24e809600ba711d4017204762860e0817218b90f228714438aa1af91afc8d7f4360214b01b3e06d10667019a00cd40cd606ff037380ccc0d4e06878359c12be954404f3213c9137c23b407b328e01111e75ea0c880a8f048b8a4e903788eb90a581e4647521e461c4e98c5436701994ca3487f91d142dfc11ce148c42d721ac90cd0355e0b58206f117d83d990c5007a14200a1271178ea35f464308de90d9c0db6036e0381c466405e042ec08e010828082742bc81621142e045802b8068a417d6895f4a1d81524119c9956114d04004dd9233380ccc0d261125840c8200a1271178e86e507138391812be8beb488a031dc0ae00651471fa1c851b3e0da6070d81c180b10857902dc02dbc104e8b6b450b81168083c5a8a08008401424e23ef91ffe0c471184a1b380dca0dde037c038381c8c072a04afa28780b18111402a481f690ca08fcf4390a1fa91b4c07061199017810b38232107ed01fb01fac0fb743f4015e00af207e604eb8209d0fc8041403eca6ec909c45462080084014358a1ac9199c06680333034981a9c224b020621050111e08274595a15e40aca1622194c85d8059b0331c0fb88cba43f7218e81fbe87de43f8a1ff81fcc8ffa03fa23fdc0fec87f903fc23fb81fec0fea07dda32ec7dd41005178e8e07071f0327d43fa863a063b8631417d6857804e7816210ae2209e147406441161817810bb022e53da3049c4372837780dfc0e1f04afa245c149c8b7a42bc015e44eb412710aac05480547864c44afc2a38188e0401424e22f1d194ca153471f238fd0d9c0d9f037281be00dfc0e27072301ca80df8095f488a0331c122e0cba4527214950c7409ce02730143917d68827429f0137011fc14720d6286b2435a233380cd0066c0345034bc1a36069c0623818a00f4289e702a302a3842a69d790553238f90e408f36429c81b380da20a160372839180e04143b224522854358a35991ace8cce03350335819ec0d760360041790c5c84ba030701859188e0628029601e8543e40f6645470172040de049c43220854d4368a16c471f212e094241b944afc10010802893745e3a17180c5007a143c8a14b0436a21d707b32879c0c5c860e062385b0843e404a6467b233dd0cf88cfa4667019a00cd40cd6066d019c819dc0686068d01a400d2c06990353019c41a4e0d3f0354019a40d18154404f3887f81f5e8fbf43f02892c081884140413a892517b40c8604e7887f52d106f1609c409060a4304004211015e408188aeb07dba816c115c0a17022c01f610fc287e247e323f1d0fca8fce5102888c1166c1bcc45dd824a9083008370b290bc742f0217850b3c8590058f0881d0a82050644df0277d135c0f56463d01f791ffc0ffb03fe01fe81fde0feb07f381fc80fe00fde07ed8883d0ae00beb4713a63150d9c0665328b058847db2381d1fae06ce03f481be0143c1f6a154c9fcc351d0bc746f5a1bd90d9c0d9f070381c50ca44870c200c2f1d193e8650431d031dc222898c50723a2fad1b3e0578428f05da0543012080a408d264667033b81a340690034b01a650ca41af91afc8d7f4360233380cd0066a066b033d81a3606910697019e01a6e105e42ed2194851d01910151c21c44307018b90d7c9eb046670199819ec0680034201a281a9e1544082f2279c0bb4851a4352870610f40876104f09374253233d919ee8cce033401a640d300546062382a990a7286d20ba4511242a68e3e439021b380da206e5072301c0822280a170a1d855e825d017680bc085d102e9085fd199c0cee068d01a400d2c0699035f018b90c1c0c470b61086501ecc86440547216c820022a1809040aa642902349d0d28866803350333c1a2c06820aa20279c12fc8492422b010313f980418027c1a8a833301a000d08068a06930353c2a8809e710b983d99150c04820a410a3a032202a38428c860e0b610311c0802849c45e3a854d1c7c8e3f43670367c0dca0e27070d8257d42b089ce027302fad104e8c7702b8023ec2db48441378a847e063d015c02db42f1d193e8650431d031dc222898c50723a2fad1b3e057804e701c6060dc10010c5c8d7e46bfa19a00cd40cea068d819e01a1e09e6427921350137c04e54211010080850045604270167912fc849242c802a5c08f08a17027c8287c1e6ca1104367037980e380e3e108da40b90e28871646cf836981bfc0df6421d0401462d05b08193e86504413a18e818ee0559044d8188827f41be00dfc050e0a49093742e10296c0c9486c646c7a33380cd40cf606b3017850bc485da05d384a6849ba19493f2485cc02e902e9c41ce20f3462f03b7d3c1e204041c520eb1077a14c8408083120e900e5a03b483b5902241d180ec20f7b03e42044874383af81eee07c607d72044906221d141d1c076003b101e180f7c07c907d583e6d0b9220a0024e280a50c1c102e43172389d0e2a86be436701b44199c06e106e7033d84170105e449b212e8835482a0416ea0c042e48f6e8c7f017241cf60f7f03ac9ba983a083ae81f0e6ea62a0e12720c8c20b1453303da80f7420a41edd20471055882410e820eba07c3a044839c01d501ed681121cbc0e9603bd01df1022482410e720eaa104ea52711b4e939340df20294307040b90c5c8e27438aa1b010d9c06d1066b038f80e480d373e11206e103c882184114872c039e20448c7f080a511ae0eaf3753060e031721af91afe86c04667019a819ac06ca06ad8359c30620b860bc3040042040102410fc0e571014a1838d47c32990e44072631b52051178f206b102d210f873dc2f1d11ae072c03aca52711b3686d046d3a1b380da206d4071f01c901c5c111408171f9a8223046185e3a63f83752873c075783dfd4074949c43070366d1b4e9b09489921b380da806640320038f81c5c61de157c0e770757063f8dd4c52711b4e93932d851f8f501ba1ed01f1e203a430a878c8329218b935201afa178c86524fe422f5818bc065603a281d800f7c0fab07d702f3c0b941e5a40110bc7500ca1328121e1f29424d231dc0c7406e14372263140d9c06d405f5a39180e4463fe09388bc75006231dc0c741a290c628257d17d68997047b0321825a624da09389f29455d8265ced3c24dd0c5c86be46bf235fd0d808cce0334019a819ac0666067b01a101a9e0d2e068781a881a6e04a642ed07f8d08600791420027f4408189fd74294829581ecc8f5642450191011f40c7a0d528266824c410010f229fd10206210d83fae8529052b03d991eac848a03221aa88d40a13c93f980aa6454301510272c15d010ce0456080a22c782cf426ac135c14f20a50053a154d06524fe1a1cb80e9407783c4309374fdfa251c2cf26a3e3f6a1fb70fdd229980f747ece3c708754075d1fb383b083decf1c43af81eee78e209389f96439c83aa80b940f164f7ea1b0119ac0d370dfa229580a520f4743d6231e811f40644024506a9409308abb02650265c3b4c327a0ca09b094328a1900c3b460e8f7d46a9424c45c5471f414f0553478a915f41f8e3f190edf3ef51e0f02991f7a85e327e190bd40bd603a287d9476fc7de93ef89bfa46a7219a00d640d7e02f1218b915fe7dd23ed6872e3c690ec703a4039680ed20edb076b1e38820022f19157e05600dfd235390cd006a1080a078c8200224dd3eca887f0de4a7908e4447aa508881ef60f8f07ce514cc0739075383aa81ed407ba0fa9a1b0119ac0d6702f122dec3e367d32178c862e4b7407ac9183e43a20da20dce12bf1efd478b21b0119ac0d370dfa229580a520f4743d6223e8091404994370a1b910d9c06d4072301c88f8447be90d808cd606b3841c42f5a1782178e8ca6462d038ec1c8c072a065d21904198e8c0e0c591da508571e3b86532389d0e2a86ce0368838f80e4811140f218cba874b01de80f0278e20802843a021e0209d1b3686d0436701b441c7c07240f7ea1b0119ac0d3706b3841c40bc48b7b0f1c23ddc1ef60f164dfa2445014ac052907a3a1eb118f40644193d062e4f7d2185478b418b92dd01c94083896798329232ac0cac0e8e03b001d880f0c07be03e483eac3da09e5a0200a127118b40bba031727ac109600449079b214301334043a021e0209d1b3686d0436701b440db80e1706e702d5812be8469422d018a03d0c100108028c5a05dd01e450c2a062e435f25b993d608cce05bd8223c08920666079b210310a18099a0bd9a10880d9c0d9b0413a11f0126c8dc64368836ec0e185ebe0d4c06b12ce30937435f21b01199c0cd6067b0359c9e9419493c841e3e4655819580ec00ca70f2c87a150a9c1e5b435f235f91afe86c04b73233380cd0066a066b033d81a0e0d4e06878359c165685e04567815f815fc05da082f229dc14ec04d904f307918f2f017810bb41e7c456782cad1a9c866806bf1e5b8200224dd0f228615031721af91afc8d7f4360233380cd0066a066b0199819ec0d2f0675033f81a1e0d3702062129912d688670477a2958154c84f24271013802a34359d19ac06c00317218543c8c16f80acc05e24b620b2b8200a329918b4043a021e0209d1b3686d04b6121b380da2071a071f01c900c309114065d231dc0c82327a2dd08ace06bf24f2c595c725039101bf60bc104014b6107694928478d839286ea60c2413c63753074a03bc03bfc0f081ba946b3a33580d80062e430a87718200219493c3e8817039701d280ef00eff03c206ea535201ac6390a860e0e8e878393c3285321dad1e170299076586130783c39281071029901d201cb4076934ef05321dbf0bc64329275dd0bd40c5e062f818c80cac0745074701d800ec4078603df01f241f560fae02f282f3c1f368edf43c8a1850172c1df44b61149c8200216b03b1886680667819c019ee0d16068d81a441a5c0d3b06a7076dc20bc85da02f021ac51acc8d67435a233380cd40cd6033601a101a1e0ce6034e018a013ce1dc8020622b6808ac0b2b4ebf811293b00099a07ab231e811f41da5126d04004201075f43b800b2b420c01054083276f20800841c0417820dc0a2a09df429e01395150c2a9a0800849c42580767d111e0b2b420e020dc0a2a0f56463d023e83b4a0936455d813280ca296db12bf06e1437221b380da80e460391112a820021005126e840c456d010881656844902588259c1e6c851407ab2266814f40c7a047d0755c3a3e24da1ab406b227a1049c425d026683b020f664e432469908f212840dc304e23afd09aa3485153a08c10a86147f04004224068a908382cae14ee044909f31d62460f018443ad41c9402f122df8178c9c8802f626ed51ad49c89379907b407c306fe90d4c8d4e4667019a00d646c363a62107102f0217890bb21d474ea5a6fe91a9c866806ad1bcd847b813680a3889364a7706fc8703838f80e4c0588488a016e432841b446ddc4f351ad48cce03561bcd85e3274f43a6c9bf4434d219a01a9c166f431282fbccf542f190bcc05e80dfd218591a9c86680d751bb0020026ea5100c05ac37810bc6432921ac50d6486b44667019a00cd806ca06a701a7037f41bf40e4a2313817de0b26458b0caf8ab406e185ab8b5f82002293c0a9c1cdb44030201c080a1d0c0e88a2b5c184c0f1639250bc64e4406f3123405b4a279635fa178c8652462f019580f7c0fab07d701794179e0f9b476fa72e8172c05ac02002728d0cd00cf7067f034581a360d4e0e77817812cde85da020d020dc12d6417a1acc866a06bb0185914ac05290277018a01eac8f6643d0a279c11f40a8e0d15010f813340a17079b272d449b41001178c85ac0e51a19a0199e0670068d834ec1a9c0d6b06cb06f2437f41cb2462f03a380ec0076203c301ef80f920fab07d701794179e0f9b476fa103115b405c90211072e514b41e462cde8d664335035d8e4fc29e80dc291261b8d093745e32194928408bef02fc02cad164c8b160627032bd14d6093e04f7822f8225435680d6405e246478b86830b25b0814ac05290a4e03d591ecc84014b610721911ee209e178c91a00d631c8c0593235390cd006b208389a72832922c5835205b4a199c5b4a178c91a00d4d048a35ef0400449ba2f190ca4862e435f235f91afe86c04360a33380cd0066a066b019b00ccc0cf6069301aa41ad40d870365019c019d40cfe068d81a441a760d4e06ab81ae01a560d5b06c7834dc1ace0ce70838817810bc485d902ed02dec379206250df906fe8385a854c02a7070c914d40a6b075383de8127c040c42f622d5c38688b7e02b5031f816568b26459b870fc16be8bfa428888eb820022f1917ee0c6e04f78112908c084240a9d0211c148c14ba170c8a5a1e2d0bc642d606a0d0bca6a720ec0417a37e81bf642220194938008caf420021005126e8bc643292317818be0631031903a380ec0076203c301ef80f920fab07d703e6d1dbe905e42062259c089204b10299010880a280f3645afa3d59087c099a02860432c0aca102e0b610209d09b4452a178c865245c326fd518be06300c93040045e322afc0ac22c9a166c2caa37606bce126e9beb0ca50400449ba1949100e04050def06fa514ce0534154d093745e32194935e684a6462f818c0111e06490595a2b585c341001126e854e0deb01299111e096b441b8b2b820022f191ef405ec456b82cad08320bfa4647016b05c341001164c841a16550400449ba21fc08822caa178e8e27071782fad0af0306e0c4a1bb5430882e190d588cce361b09c602708546863d0c9e853d8287851b42f1921d06eca09182dea1a7406a6353906524d41a32bd1b2e866a035b04f3474d41001178c9a8545bd86bcd0c1c1a7744cd81338133c04d0072f83a5c0ef20780078301e1408080bce02f486c312b6c05c202e083be936ee1b73452f814c41ddc8eeb43b8a6e00361a8cce034301a400d8409df448f831bc28ac1949189c16804657a2a1809040d96451f219a0693c19490a5806164d4806b98da0a1744189c049c432925a01195e84ba036523659199c0668034301a400d7206c2069381b100c2c8c6f063f0277d123e091e028a814841dd68eee463d01910193e96de071f238fd0d9c0d9f037281ba80ddc06fc070d8257d14f6047e09e2222680a3885b6444f015c04ddc24dd093885e042ec81768361a8cce034301a401a7406a6035c81b0815b406164d7ca277d1b2c8d9a448f824780cd0066c069381b1019f60c7e02532148409600eee4322059bd0c3c0ee64d4b014300a2a0eeb463d029e8193e96de071f21c810d9c06d10372839180e04095f488a163383651af98d7f218503b8c10e04efc32991b3686d0436701b441c7c0724065d24450ca24445131ae1b860ee2861502d602e192cc21ab20ca497090bc1120f0933057903670381c2c441001178c9a920b8686bac351e84ce04cf1a9e8527815300a9c1a8f420022f19099c099e026801de40f000f0603c281010080c0bce02f486b6114b41dc635aa852c0ee306280ee90937432923b1d3580893a05d3817810bb21ac44d64a19a01b2c32be0cec0d2703620241c18fc291a1ddc848a032206ab03b8c24dd094c85da02f021748357285290ee306524777212280c881aac0d48019d00d200d2a0361011d80a5c8c6f0a2d04f1452b010c01dd688fa063d012650dc286e4436701b501c8c0722088a0c9e8278077183140546856d166f867da19b01b34508612be845a119d0c6f431c22d6c14ec289a0ca486864667172786271a838d1506a290920049110750aa6429e211d028ac139809105caa0bc285d92dad06524c93181282002279909e08424021b040c8aa2027992b3809af0a79154413cd06524307059e434e4974e279b0bc643292311c0c500c4e03128316c2dac8b7b0d24867a90bec0bef02fc02fb82cb68cce068d01a400d4c06ac0b37a17482d008bbb0657a36591b2e86cc4334019a819ac068103428349c0d880669068f01a3013ce0772348306524a0d10818200a127108dc08de024c8749829d09ef83c801cc81d360f1a03c903c6d1e3e0f1703c4267a4142e040045c3231f833e616c20d070687d0844040c4d14864701e1e844809f10bc74372a37390dd086ce036881b501c7c071503931900820021005104e84140206211580902097e454b82a1813de078a4787a64711136196c44e71839820021005114e04580413a10500ae2040c4240825f9152e054c0543027bc0f148a1b0787a1910144e089b03c4a31e811fc04da064fa1085228c38fe08008a4f052f81e29150c04820291225f9084c139233682f1a08028bc645e3a1e400e640f1a03c903c6d1e3e0f1703c4221e8087c0876050b81d95104e999806cda36790da08da743670367c0da206d406ed837981c0e071c071f01b801bbe06f60388039581b9c06f10392038b8222816c842aa02ab814be05310cd5a231c08b4091a0cd802fad0bec05ec430b235a9199c1ae60af00c860587216f10b62326e09388bc74653231680a0c850544eba13d117b4060c026f0326d0c740622065d213f9198e889e02ee095f8b57a17082dee5a020b108bba063b81945193e866505b782ebcca4c1005194c8c5a02b8031dc32f086ce06cd837781bd60e3b0413a275c113605064467231591b768662036881c8064dc1b701b7c0e07070d038f8119c8588464da227811360b6f047f8b6b8200a2f1d324696c20372a37390dd08827436701b440da8089b036e037981c7c071503930233917d6911402ac026dcb65412711c4e8714438aa1b381b3e06d1036e01bb01b9c192804afa2458262c31dc5b3c2fad0ae016220c740e3e0ca3063a0ca3064119750458104f0e274c62a1b380cca0e3e0ca1049c4653264c412be9928436e236ed0d9c06d1072301c80c95432990dca86e8436701b501c7c07260c570c9b8244049a8a1d8227846741ad90cd40d972cbf065246270189418b6191c03c7250689e6c19492834049c45e322f1d279a05ec478f83c5c0bec143b0b2da33380d4c182a4b40212e80b90095f444f023390db88dbb436701b441c4e0e46039002fad222861862cc21ac60a72157a2ace154429cf040145e3a40580b14858945f5a2b7c0af4209e0d9c387e190c2fae0af02fae279a98d306b521ad91ade8cce0335019b00ce4067c066b98d185e3a32991c0e87064367036981c4e0e46039082fad197491140320065083670e4683090307c2f64367c38544f35258254ea3170118208028ca646cd8387c1c8c0827465d215e4122c064116f505d92cb70ca64713a1c550d9c06d1071f01c90c5ec37188a044450197486410ca104c9045598b78b3284618b2fa1b291b2e8cce033501ac40cd2166d0a9d0461831d0cba822816828b85011400c500f3e4c1806090178e98600c4805d9d119c86e543732373d098c0abb03670367c1b4c0709071f01c400e100b1b0c3aa1b0119ac0d6730f50bc7436e236e91b7686ce06cf81b441c1c0e1f072301c280e400b1b088a061d50d7c86c046670335819ec0d670a0a85eb916f618620328a31dc5f5c2f19178e965f431721b291b348625030e033380cd805ec4358833ec0bec141505f5a61880bc285c42ee10b7b06430650824e22f19178e8ca64c1d018b9188e0625030e017b10bec0beb4304860e428761767436e236e90d9c0d9f06f5838381c8c06ea03850393c0a0c8b1b088a02a9c0a940549065d2257d175c04b942cc22d9832f4598435f41b950dcc86ce06cf81b700dec08ce455585068b8486528713a1c550d9c06d1036e03738bb3c2f192da40b26431282fbc2f642bac2cf4597d0d948d974667019a80d0c06692f590bc643292311c0c500c4e031283cf90bd8845802fb060452dd6428e08028f9642280597d0d948d9a4667019b00d6206be067d818b9282a061c0bf985c210bc486e546e72373d0ba206ce0368836980e1206d003840209d16360ae60b310b7b0bf422aec0ab0143b4bea21b950d9c0e4e031d02ea832f45f550dca86e646e72373d0dd086ce06cf81b441b4c06d40384838f80e2006d0038a81c200e4c0b1b2f3d17572ec1040145e3a329915760aab0232050ed0dca86e646e72373d0dd086ce06cf81b441b4c06d40384839580da00715038401c98104e8beb458d832e915cc0c8605972331d0ba205d80bc10c5a05dd01b701c2e0b5611ad05e142ec96ec85e32293c0a640a5f029881db11e368f5e47a72551009e489e644e3026bc2f64100108028bc645e3a44502e2c170a0b2fa18b90d948d9646cba1b310c3806280312833380cd0066a066b03cf90bd886860354019a40d4a045802fb02fd8162e082745f5a1050081897764527814c80ed88f1b421909e6820023c6d2ee0059e4212810a0278c2f1d0bb00c860328232790c1005ba42d8016c42cc450ec119c85c40b8705c212eae165f424e236690cd80cfb082d212c012be845a03140f3e849ba1949127405da0b9322dfc0ed885320ba5a1ad90cd40d972843040045e322f1d0ca486280627018941e7c8caf42f6211601b2c86cc42fb0437c0cd00cd605f5a1a041a7e06a8035283218162e059e4575a213c12fc8541054303d79091409ce024d229392e2a1b860d9450862cc206ae0358971d86bf21b010cd00cd606af0359c0ba817820dfc8dfe43670367c0e000e47224505091e3706ce0dfd0532047b024d9097286e246cf86ea8a0aa33ed0cd80d9a2cbf13cd1e3705d9195f0937424e219490c500c4e079f232bd08b406ca46cd2257d199c066c025801ac419f604a642ed05e183df03eac0fa296ed1f37049c4228022781f3e07b912bf143b22fd0652435f23338b2d450542f0c30e8b6d4105422541af90d808cce066b033d81ace14150bc50ba72a7d0abb0a1da19392d101b960c2418ba122e1496199c33ba228a17860bc285e242ed1680844f095f835882cd82f0418902f641a40517419490d940c4f195f0abb0ca104fe4300065183682369d0da206d42d7713cb0d65082746cda1b411b4e86ce036881b501c7c0724071716ab86cda1b411b4e86ce036881b501c7c0724071701718b55c42050b840d6a48a285e285e3a3299226491140643019040ca28beb431c8cba824e2329918b406e506eb837781bd60e3b07230257d2876111402a482339098a8dbb448b81b4413ae0720028324ac032841b701bcc04fe42ac08ce83670e3e8527814c80a6207654b4087898a1d88ce84730492849ba1949174e55221b3e379e164e896b45ad0ada860f83138b3a43e690b545966199c596e178c86524309141b82f1215f80bc08b36164d09374b2fa2cec1b3485e04336012d019f6129a080089374455022aca4fc33380d9414210ca5093742f122598495419490d9432be293a15434222059150ab40ab60b2704c952870046a422d13d48200a2068170e15570ae9a100510b415c84888046a8adc83b792c649415467b219f119f684500667019a80cd8079a435f01ad81b3414094a7b01838a70c2a3c2af4100509388b8e0b0981e6908a204520b102132812be86e546e721b380da20e07036805878413c20e8206457482c3a85792ba70401424e2209d1b3686d0436701b440dc20dce08f2049a8200a12711334044e044f857482c0210260413a40ad0d9c06e504afa4115090c0dbb424d21b446e34285c0f2087a04afda18380adc162a284686be46bf235fd0d808cce0334019a819ac068e06930346c1a1e0d370aea21b380dc20936424d212002bc089aa029d0295809e089ee44ff0aa6850d05768277c854204df814a451f41088091007b242a1026fc0a524c062b90056e161f0401424e2381d0e0c86ce06d30366c0dca0dc7085288278aac84018a9d219990cd28cd74667019a80cd806be06cb835bca04c1629126c870646d30dc782640568d2b6a568216fe553a2b66944c0f21056e0a1da26580dca932543670381c0e12059642e88178916f60579161f14180cd30b7f0a4615a28ab315a18a9f05e18acf811403cd411382b14079045e3219490a58145b466701a180d3206be04f3213c90c5c8bf60302813d80bd88aa6435b21984a7f424dd0938860e044f81e410a5813cd46b521ad9199c066a0a50a17200d20067c0703a1c192aae86ce06d302ae80dca07210328a257d18d60c7a025d01ea9094c89aa053b023985174381d2104209e16fe54ce08a0079a43c8255110ccc8669466ba33380cd4066c035f0365c1ade51161b360579104f04014703a1c150d9c06d106cd81b941b761045104f09374329252300bc285da02ec81299195e8cfb43360d9a88b804008a79a5400a93c1299200c1ada1476286e126e8652467b01b28a9441001086204340819070a46cf8704885208278853143b849ba19490ccc86694667019a80d62067c06cb852300bc2948a094d056e0597a1c250e1486ce06cf8366c0dca0dba037101c102a160ede4a1d8545c46b4333898fc10012942860e03c8221a80864040c42860285c0ccc94260f350cce2849049c42e482c3d2a0a84ca04cb895f8200a1269126c842e249f0661154d055a055b14fb83350365c657c1980657c23591b748d9f0385143c829914e1828601e69288a1e4229ae50f2094c88e71255048902bc8b7686cf86e2820022dfc1254849444750120420641ac5199c0d6a09e69498824a219a833c42e5813341040285d06b146b3a333819ac0d6a036501b00a04c12710e12870a43670367c0dca0dba037101c10287608d642ad0285c0a1807a043cd21e41296c84ba04afa52f9199c0d6a09e6852f0a2dc1af8296a508e0a580a56076f21ea9172c047a126d14b4430714a1849ba1271284686be4667033d828b684a64296014a409600ede43d92257d172c090e093505490a0b0494425e05e182b7017202c541299088a1032086052260802887b043b8827847d049885e3235991ace866a066b0343c0d8004f244f3218b90c0a0bf60bd90b7f05d305e285db0caf8200a24dd087c0876043d03b790f2088274264014b01b368d9e43670367c1bb60de6038481bd82886079a4a1e2119408c41325425d0518d279a8d6a435b233380cd40699033e0129914ee0aa642a0814149ea4516d199c0686035f013c9284609be028207a0820022f190ccc0d6a0365050251afe866a06878279909e489ab026b01031138e17b20d628d674667033581ad406ca036004f34a04c2dfc2f1411400a1804fc44fd229e826f4129908e424aa0adc2cbe093889960266095f8200a1b711b7486ce06cf8366c0e140827456f81138597c1005204c1055104f0401420f020fc13f68aaf09f90cce03d021af80c5c8c3b283f0c4e195f1069178d0bc6432921898189e05ec4657a1ad90cd4365e0c2a1e420a00279e126e898e04c784a6867b219f119f68cce0335019b00d7c06b606cd02f190ca4862e461d817b10c4832be080093f746670199827ea840c461d8219c0c5c89e646bfa19a8687c100127c22f1a08008bc64333035a8081885ec44338271c15d404f246872343d0d1286680335019b01a760d7f06a384060830c1a180d7c09e64278218b910ce0605061d92c38344a19b06a3c10a080a412e44afc14243c8418a03d04333834cc17810bb4129a170c178a089822fe13ce27ba178c8610250706681a9d04a6422a040c88a28d6a82b8858a8358a45106b3c29ec25cc442027d42dbc5b5c19a86b3413c10848279a0802849c43d524a543d94100509388bc746532319818ce0c6a07aba3d9d275c049a494a89368200a1b850dc486e443670367c0da80d9b037e01c88104e8c9e447b8156451b44e710dc286ce0713902e8200a24d927280827447b83d19240e9111205d0da7436a038b881741005126e86524533814d014d40a6b073781ce41d4e0eaa03bc01de80f680f6a07bb83de81ef60caa094104c250c1c0f16428484c8426da852903d6240b91c4e8715471721b380da206d4037092928200a2f1d26d2133609350401424e22f1d090005a4099c024d9265286ce036e0379808f8082746cf21b411b4e8d9f036881b500dec0dce071702fad17f60bff08a581eb10c50079c450b840990b5407b848e5028f925e689c602600231823c2095f43ca225b827f4199919ae8cce033601af81ade428e08028bc74370a1b890d9c0d9f06cd8389c1b56082745f5a44d417fe0bfe099184218200a12711b3606e523cd04014806049c8200a366c927c421024824c7a0ccc1032262e858602448126910be86e143670daf8200a2f1d2056846a4367036ed1c4e06d105f5a37180e0a0bfe024d210b8587c4c0897643299222806514328218e40c8432ea25f242ba08008a3e46932349d199c066803430333c8f1c1b850d9c0daf0842012240af2217e137e09c603ce24784142e0794462390ed8200a2f1d248210df05f5a3c590bec0509095784afc104e8414082aa2d1c0b5407b8490801eb1258e12cd051f228fd09000c7b024d21b850dc886ce036a039180e4444b2178c8d2748e5219a00c200d6b0bd9040045e32271809c405ec4206235bd0cd8335e1b3686d0436701b440dc20e07071f01c9009348bc74899244500ca2860102dc858883310c568200a14a414ac07ac47a3a4a90104e86d04947a1b440e48445211ee120f126d040045e3210310ccc8cd74667019b019bc068606b7810e00bd884d613cd090e023d023dc805437381b4e1207104f0ca646cda1b41226486ce0368819081c7c0724065d218e4328c42984afc30982f641005093889be09270496c24e28a1704eb237791bbe86ce06cf81b841b3c06e6024d2479849b42f1d21be0f1645f5a142424708529052b01eb11e8e92604370a1b910d9c06d4072301c8892041005093489364523823dc899c496421be40ba08028a1704eb237791bbe86ce06cf81b841b3c0936423e08278200a2f1d10b6049a4370a1b910d9c06d40713839180e440beb49202285c841c3c590a121238452b03d1d205c1114031e06518200a2f19178e91f9430701840184c061402f6235a91ad68cce033401a641a4e06c40553213200ed28b9608fe0484510b6085e024d21b851b8e86e44367036980da80e27072301c180e440beb488a016210c021946240491a64370a1b910d9c06d4072301c88222806440ca1049c424d224d9121c047912bf07ac44eba28f91bbc8480225706e10935062803ce22738887c45e80ed291db436e236ed0d9c06d106cd81b941b8c47b209e089ee48840d0e85c7010050938849a449b2216c104e84790487895f82792455c27842f190c3c10184867a1af909ac43a20b48116e08c6013c909e084d408e2244fd080085aa03dc24581108e11ca051f01eb1139c420e1a4c8d274667019a00d7c0d6b21470bc748cf216a80f7091a403ca22e3821be0beb4200a46b4104e8572031401e712366047c126d06e1437121b381b3e06e506d5907e86cda36790d9c0d9f03708377c13ae848a05c7049a85e32406109ac06be4667035a8834c127108d488d6489d211101b3c86d046cf81b441bbe0dce04eb2116812be889f044f01ee1229a1e52178c86864687a33380cd40d6a06bf818b90c4a05ec461d030ec0f70879442d50114046b416a4116e11aa080084c8055321a651a6c8cce0335019981a1e04f24219021a8206410050844042c0235216a80f709160027821a191a1e8cce0335035a81afe428e080091560851a35a91ade8cce033601a1819ae453e105c1032080086be46bfa33380cd40666068781031105c13ca0c3c11092031048a093508f7049b210850dc48d9f1b570cce0d630cce066b035a80d80428e121e126a227485c9204d0d374317233583604100508d488d642160209d1136110d0f29082746cda1b410d9c06d1071f01c90222819422150126a2228194621cc2f1a10cc086b081906ce0368839180e0411140abd0bc6434ca1a69199c066806b5019c01a3605ec444b030ec27cc2a9919ac34de194c866503320cba88038715836706dc83d6231f851fc1110089c10f521450a1e146f10cd09f306681a370bfb17d706d10e2b06f4436886d6824e21b711b7486ce06cf81b941bce095f453f09f682ee04c58413a2fad1b4e86d41c5d07b846bf218780cd00d1b09f30beb436e21b38713c1271119c8506444f015244afc17b1199c35aa1ad4429e0ccc8cce19bd09ee44f7a187844b4106044b4100509388e27438aa38b90d9c06d1036a01b700dc20dce06d38209d09348936420f10bf84f7a18b91a3686681afd0401424e2389d0e2a8e2e436701b440da806dc0370837381b4e41e208f241ce08028bc74370a1b891b8c86ce06cf81b441b3606e50713836ac1b76082745f5a2ff883f4122424d43338693418b9187641a6126c8e27436706e1831305ec836706e5824d212184afc421c5e34226c089c079443dc2142080c427b861f41001178c8b0745832424c0c08040c42b485ec858b859e85e32199919ae8cce033601a800d7c0d6f0583218b90c0805fa0bd9062e4312830e82f6411600c501e720d9c366e178c8c1e030885ec824e2226c084288ce423c811684afc1269126c8827423c8226c12be84c0119d093743292173017341782093489364487823d84afc18942f6418a0272c2f190bd886050278a13c914ac136620288b0642df0adb849ba194919560656094d093747cb83db825342f1d17fe26ee0802904a049b237191b8e86d106d3036ec0e0c08d6441f058a8200a1078084008d64818058a824e2235908d4889f0457895f8200a40d409348dc646e3a1b441b4c0dbb0383011a910b41626080288570217011a90b128dbb4368870585e3a30bc185c2fae080286dc0370811a910ae126a1b3686d0436701b440db806e106e701269126c849c446b211a9096c04c012bf05a5030f062e82d502b782c5416980c2a160a0802849c42352235908b208b602270227c104e895f436821b446e7419a833e41001126e8666067b010311f0c129a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21307 25402 == neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21307 25402 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 6 (by decide))⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 1 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 6 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scStep1C 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 8 2 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 10 4 (by decide))⟩⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 3 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 124, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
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
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b62 b64 b72 b84 b96 b106 b107 b124
