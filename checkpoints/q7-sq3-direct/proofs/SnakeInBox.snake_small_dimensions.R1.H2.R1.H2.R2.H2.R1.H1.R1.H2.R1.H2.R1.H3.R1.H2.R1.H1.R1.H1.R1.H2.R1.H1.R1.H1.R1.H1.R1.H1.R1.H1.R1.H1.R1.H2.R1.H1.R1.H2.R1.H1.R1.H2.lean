import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509)))))) (.fork (.fork (.fork (.fork (leaf 44531361898505) (leaf 44533509398543)) (.fork (leaf 44531361882121) (.fork (leaf 44533509398541) (leaf 44533509398537)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119307817394325)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 57727112224777)) (.fork (leaf 57727649128457) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))) (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702859460773)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 119310502125765))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 59928820162573))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131406606508239) (leaf 131405666967695)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327403610133)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 134705007206549) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 52232641470535)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 65426781003847))) (.fork (leaf 65427317907527) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297)))) (.fork (.fork (leaf 70925010280529) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15369789603))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (leaf 110621361578709332567638062) (.fork (leaf 140203907735783) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 141303419363565) (leaf 132507192107185))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8523833451)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4276485)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4276503) (leaf 4276505))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4292927)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4276597) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4505991))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4522423) (.fork (leaf 4407743) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4506087)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4522485) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x17b2116940fff2f541866109400e6e075501dd81ddc0eff078301e151e1e0efb70768ef687ff97aa0c3148741075f01de80f720f7603e803e9c1f568faf03e7383b47cbc3ffcbd50617c4290039f80eb80eef03e003e180f8a8f8f07bf37f34bf861ef21ffe5ea82f64218e8199e5fcd30ae01ff01ff40e9b03a703b581dae078603e301fc81fcc0fef03fc01fb1c1f88514028c028ac90f48f2b47b723efd84bc85a802ac0153306e57aa0bde4615142fc01d300ed20f0707c381fe41face0ed0fbd5ea830a3a30d80ea00edb03c401f200ff40fda707687e0af54184f50e92076603c001f041fbe07f403f4b83b47dd584a0bd505ec8709621cf81d6e0eba03bc01f100f920f7f707e214600f1c89eb2fe697d387bd584951d3e0eda049d60858477212180ea25ec8431d0333cc1f88514029f029f80a7805182dfa18449104c0434073503a680e72874544f58162687fd7f34c20c610c439a03a5cae841d12bd505fcd3042a1da01d8edf5e0ead05ca6f5417b21199e04a404a501cd80ea8077e703e5b0f849d03ffcbd505f733076210d00e680736039f01d201d2e0e9b474f81d191d0cdfcdbf590fff3045983951cde077803c0982143c343ffcbd5060c303a703b5c0f8c0fe603f63836c7dfc4f5706943ffcbf9a60d16fb101f990ab005a8028f055fc0b1015a61ffe5ec8466783cad0b5060c907ff97d883f341560922085852fe688999147455fe190edef2305f219381d358216c14284c62f5417b21199e5fcd3057982151d740f7f47bd37c7d09e204f404f34bf6847737f34090c0e87705237b3513b604f404f3039d9c00e1cf2bd908ccf21a70745847737f34c12489eb304c212181d0edecd2fb10745af5417f34c10a8eba07bfb7c7c7bd57aa0bf9a0790439c81e381d5c5fac0f250c8747ff819301934075107fd21729bd505ec87037212901294077e703e17e6077d43bddc0ec60775540a5b81599d04a83b8d7b2113b609eb027a027980ee28ee6701e077482e52321dbd505ec86ff9181311876061e061f83f6dc09ce05b44ed827ac09e809e6079723d19c0783d6e0fc2dfcd02d402c58c0a8851e0abfab33af642333cbf9a0f2e428c02d2a953d7b21bf303f3ebd90e03a70221811cbf303f2e0ad80fbe6f5419a5af642276c13d604f404f303ca90f428f57428c02d2b003d808cbd505ec8431d0333cbf9a6030619483f19bf863edebd90e02c05a510e547dbd7aa0bd90863a066797f34bf860fc645a51382e23b57aa0bd908ccf2fe698049bf860b16300981e490a3004f12f7997b35980004f404f34c02afe6daddb002a276c13d604f404f301e41bd908518079d23d39bde65ec84667cddbaf6437fe90a305ec8466797ff50b0a5ef392215ec8431d0333eff9d7b210c740ccf2fe681e419572858505a55b33af5401da80edc07646ff203ab913d607616f5417b21bf9a05a80b86325eefcc57b210a30076142d417f410ad80b162feb215300a945ebf46df21b381c1eaccebd505ec8431d0333cbf9a14d09d015ec8466790d9876341729bd500aa6055381d081d7e0f7703e903e79880e1f3208ec8c866fd6214840a440e7b075b01dd80f7207c207c717ed812757ecabd908514028c115fc78dd7b2116945ec8466790eb89c103c6ebf54854a84e905c96fd2a17481d2c0ecfbeb1093a2fd0a3a3c1fcf7cde0800df772fcba102008120e9e24bd97b210e888b4abdfb040042e4b7d39102e04a1025102518128e0f0e040382038173605d02fc301dc1b6b885859c135ec8428c01628bd90863a066797df50ad80b4aa359077c458797b210c740ccf05a5469e820021028102c076cbeb90fff2f5417b2108b20e6a03aa03adc0ebc0ecb03b403b591db40ec76faea152816945f6142b65efd83b121d81162d050213d607606f6422d2892f65efd0ec505c96f642333cbe9c85d107c382e5c0b9c468a24bd8fcaaf9da3dd81f3e0fae049d17b210c740ccf2fa1215b0162c0b4aa2835ec8431d0333c1f34dbf4058782d2a55c57cb50f820fe7049d125ecbd908ccf07e3b1bb8bd90863a066785d9016952b22be3e87c824bd83f3912745ec8466796fd0bd908b0f05a517b21199e17d1303b5f06458b17c580b505f191ae3ce0083c721478867aacce098c093a2f64325ed09e205a805a5028e808cc5ec846678868832848a9b1e598597a5fb41628bd505ec84667824e8bde65efa2f7e81efa707d7b210c740ccf8c415ec8466790568bd505ec8466781efa70b42d2af64423b9190edea805ab82d780b600c9e03a401d281d960ece077f81e040f8007d003e901fc00fe20fea07f581fa912745ed844f583c9d9d3f7b4e1f7685a82f6803c9d8e565ec8466790d983f252ae58e520b0f0fc95ea82f642333c0ad80b169d4b0fff2f5417af81dae078607f301fb11ff6893a86cf2b9811dd5eb221af97aa0806607ee47ff03fdc1f2c0fb6076f81f891d4d0e1e0b94dea80252012981e2c877e5ad903bdd0b500a3f71990b1b02d203ffcbc7a8ccb0667829dc14f60a7f02a00150486f645552d0211708bd0c8754075581de00ef4078003c083c1c0f08078643c401e241e2c96472d80937f1147c409842d50ef787ff9793cbd04c3601fdf5e632f36b38088c443f8321b110d789c06436122ab0e7381f6c5a066078b79c509e8169957095e6e458b05a659bc517783f443ffc0ff80ffa076b03b5c0f8c0fab03eb01fc81fcd792a1ffe05852f2c01ff01ff40ed6076b81f181f5607d607f35e4da701118887f06435e270190d848aac464907db5e4887ff9054c3fc43ffcbc9007f207fdb68a209e4fe0c86c416472f2103cbdb5ba508a0fc4de3e427a16bf47a3c5a65ccac11d9190c8fff2efaa14800a420522073d839f81d6c075c03bb03bbc0f7207ba03e001f081f0c07c547c703e3cbbec893a2f0fa1614161e0f7b6d6e83c6d0a313822bbf84e08078da27acbc328b66bbfb224e4278027780f3487a4428f040298df03aa00376237691bb6900d08a981b281b2e0d9a06f701be80e0208ee452b0256c0a9c8536029a0122109f0bb5e8d3a3dee0a285bf4028c03ded1e3689eb912b093a8b850476464323ffcbb6e8b5702d602d681d1e0749076501d981dfc078003e083e7c0fa20fde07ef81fc91fce07f42ee93774d127405c646ad21ab919b40cdf033601ac01a1e0d7e028e5db9849d4362849d10d890b8c863a06ad21ab919b40cdf033601ac01a1e0d7e2ee021614bb72858907e3b1bba5bd576ec1f8ec6ee0bb212deaedcd76e513d71aca1e4c9733827d0fff2d7e214500a7c0a7e029e170e41ff4074e076b03b5c0f0a078603e301f581fcc0fef03fc16fd00fccc5dd47ff818e80a300a2b0795a3db9b936854c054d01510151e39ac02790279c716c85882e78023b90b94dd434364a36590d988d9e43650365c1b340d9f036801b580dc806ec037c81c140e140e2a071d01b601b9c0dfb070d838bc0e4006e2072f81c705ee2dd342eaf011c911ae046c0244375810960099b02ed21588159cdd654613a82d8643a327d72ea85b802ba0492826821430281423b90b948c87446f8231c49d004886ea60327dba9c04d044bf817690ab2060803160bce84fd8266dabc417294768dd4542ac8176912fe0636144f0ace457db83384773747c5eeedd106e98174d01056846c02392231cb946848846d5211305e5a8ed211dc855a04650257ee3441b410da286d246d321b281b2e0d9a0367037e80e320e6706ed01c181c2e071606fb81ca2e66c1b810dc286ca06cb81bb00df20dfb2e89811c908d8082b44afd3f88465020ad12fd740e5eeedd01023922328b946882b46d3a36ad12fc06ca036701bb00dfc04d044fdc80984772321d11be08d70236012211056888602ad0257c108c86d0436921b281b34072e06e5ac1084772321d1b748dbb46df21b281b2e06ce03648369c0dc00dfa070d038b80e32072903970399c1b9406fa070b038ac1c9e06ee07078bdc5b9465ccd064fb72f111ae046c0244220ad0b70c32eb98e082b44bf1718d09a08636a643055a04af9182db8ca8ace426825e14375a8afa02be0286866541729190e8c9f6e59820ad0ab45c654567218b09eb423b90b948b7f0563025f8b8c68ace442f231b9089805f0024422df80b0285b802ba33c584772237c118e08ca0244220ad08980ac682b908ee4643a3ffc1f7ec33d02c4171850a8c0549054d90995732806ec46ed2376d0ddc86ca06cb836680d9c06c906d381b801bf40719071f81b440df4070106df171c8193e8caa2e32820ad08d80ac604bf08bf910bc88c749af08ee4643b05480cc05c632e1d020ada642055a0465011c9108c88d75b2708ca04af85058236025f8513c23b9190ec2655cca01bb11bb48ddb437721b281b2e0d9a036701b240dc006e606e501c041b7c11532e210327d0a58054e453501221118e05b802392124908d80886105708ee45358153914ae048851da224b80899098212fe6a8e0b948c876e14a17600bb20c3b030f030fc0c980c9a03a881db8827685180797227ae8f54321db8288c9e03a401d281d960ece03c081f480fe007f107f510d79b7e8063a028c01f911e4e89eb2437a16168dec1725b6485b322dfe217440ba405f8074b01d301d9e076907c381f50172e05ce07fb31a280a300a2b07e521e5113d6486f42c2d0d6adfa16fe41dbd6fce0a305bf3473501d78b5821d8a0ad91bba11dc8c87444f16f81148c0a470292039fc1d740f7703e2119250a300a2b03c723d7d13d642654bd54814864336e640ffc437b22aa968101fee07da07db03b7cb73884c6028b028a8145e07b86078a1628b780854c054d013d01e8eb6fd4b4cb0520086004c825e9219b10fd08452b7515bbb1ce705a647c262bf40fd10c864a112d71c8d9e4aef0b7a1411043488e4a46cd01b78816a0f475b7ea5a6508a404300264019b119b40d1706ad013710b6805c645bb016f047a08650032881226694c3cbdb40c8585b31505c9428c028acb7128ba6074f01d401db607d803fd01e5913d6471542c282c3ca1ac3f3a0800db7b4204810d00e680740074b81ce113d65b7c42c282c3ca1ac1d128d3b21fe0b94db6a45d783a680ed40f2a43db227ac1f7c858a0bdd2391d1c9486ca06cd01b241bb64d7eb6a885852db1a27ac1e3c4a4329710791adaf22a780e820ebe24538f1ea52181626dac439b81d54077924038770a43a83e6c0f228ec68d975b4b2da2a39b81d54077903b8227ac8e4edb3379550a9e03a083af81e3c89eb2b8fc727ad9e2153015340a8f04f5813d013cc0f1f039cd2e1ad9991960ae8c53b303c8a3edd1d8c2888104946b982b651bd82e52129012940778078381e101e2cdb0f428c01dc513d60ef7458b12224267417290c740cd721bd91554b4083f83425202528094c0754075581de00ef40f0703c201e2008200ef76d87a2c5ad875196077d56c0d161e0efa6d822153013d60771451503bad0b54e3bab41937f2739c40fc44f5813d00ee28ee64b4cbf46849d0100108ec8fff2d5d21028102c0459022d022d8116e0e6a03aa03adc0ebc0ecb076781da01dac876c076d02018080c4622431d16b0d0b0a3e8942b616b700eac89eb8da70b0e205f16b3489d28d7b435f233680cdc0d3f035501a780d503e8c42e08fa3e065c2fac44a885f6035821ac519b4066e069d8353c1af7292e9150dabf03ab227ae448d37ac0b908b8f45b3902f9169c1725190c8fff296b96a09174c0ba7061b8187018740e9e03a803b6c0f1007c803ec01fe80b980b9e03fe30d85303a8d7b435f235f919b4066e066f819b01a7e06aa034f01aa0b51c5a936d4aa27aed4a52ae42d321e5ab51e4ab903cb213c499dc276d4ef42c3c08008b0e2d4421004155c705e0800840c42b082cfd0b820460164f040042e4a3ffcb46088170250012840944094604a3839ac1cdc0eaa077701de41dfe0782078301e15173605d022aaa18e8b4c8077044f59201d0b0a0b0f28d6077c826316934b49c8585027882c3c161c1b2b43be346f50d0c8d0e427a0279819b4066e03b923b9db478868c035b0227e34dc9ac9e3ad68e90b0a04f1058782c3808a0045203be346f509e809e603b923b9db4788cda068b835ae34dc34780d7098ba96c4ca430c14a13281ab6cac84337013d00d1806b6a2870fff2ca090decb4085a2707f783fed147f17760b54e2da0b94da0b4252025281d56077803bd01e041e0e0784078b2d6c8b42a0ef76d0ba152aca5d37f1147d16ca0b125a0f4263137f113b64037b407077144f5828f85500267a8c92435e2078a16280af3680e86ba486f1e5f073681d50a3a2cc390d8082a640ea1fc1915589c060fb62cc503cbdb3ec59420fd140f16cdc2276c0a980a9a0547813d013cc0f4743d72fd192d32cbd84336233790ce48452066d0337c19cc067e068b81a681ab40d87036103598190cd9bc2ce68591db39885320615816d00c8cbc165177a1c65117c06ca6cc70539b3170c864643a591d2b24053203dc216d00c8c85c643280122445de8b76064fa22f80c23353ab3168539052f8d7d83dc51b3c09e259b34b7a12bbe8224726895de4e8310d22391d1c9486ca06cd01ca40e5c0e67036f0d71c11dc8c87605a83d1d7e8c9699433628ac519b40452033f1662d14bc05390e38214b014ae57b75177a327d09108662045f0184408e4892e046baf638294164784f592ae58d64508a0b9484a404a5012980e6c0eab03bd03c1c0f080410078b2d6c8b296d97744f5922244cf41725190c8fff03b8b37f109e2054c027a027981dee8ee643ba2fd192d32866c466da33790ce0a2b142d5033680cdc0cdf0338811401a2e0d27034d0347c0d2c06b9034501b081a4c594c04f70e3f01dd68a5f025b040a50a108cb77e8f04617f0d0efa477bb16c80ee2cdfc44ed813d013cc4148581504f18bbf05c9464323ffc0c74574742e8817e00bf20bf6074b01d300ed20f0707c381f500fe00fef45cb817388d140fca6c93a131813d6471542c2c6d383ca35ee113b6054c054d01510151e054a027b013d013cc07a047ab21f79162c58bf438ca1c691c6c8e37438e2bf050d940d9706cd01b381b3e06d606dd01ba40df207050385038a81c8e0e4e039901b501b9c06e2072f81be01b3c58e9440d0156811940ace423921588b1e68604af8958ee4bc28281d09f08a1b70990616457d06eb415dcc1580a0b08ee4643a20ad108e0ac605672156412d458d444638237c0910a4e6049ba21790b7c0c9f4303163450c2c865649e704724281211b027c423b90cb49e9442d9016e011be04885273024dd16ec05c646ad2356d3c008cda0337014e44d56b0f60b948c876c0316164b148082b4364a1b310d940d9a036b01c140e140e4703990397c0c2c9bdc064fa307c0bb48559056726f7d15f405b802228aee847721729190e8ac62c432307c0c2205da42ac82b390e0a870643650365c0dc006e60397036b81c2c0e2b07330327d37be85b802228e0cd09108afe02bf0235849bc1729190e86164723a1c911c94a1a243650365c1b340da70370037b81c340e2e071f81cb80dd406fa072783838159c855902ed225a8b03c8ae602ba1618d191c062e0282a281911be4f9509f10c87464fa415c5970cf95031003dad18cc0a5f127b8c7b82e52321d185606040303017690ac45845064fad8d80e5c8e5e4415a1b281b2e0705070d838bc0e404fab159d581b17b8a2b3915ce583b4bc2a39390d9406c92c0f082bac18820ad0d928d9643650365c3d288e1b08d8a16fa74f423b9b03c86ca0f4a2231c11be5824024421b851b2e0e1b071781c827bc416f808980581449ba38790d9c1ba21c340e2e071fcf78847721c150e0c86ca06cb81b240dc006e606f701ba80df40e4f0415a25a82f0a050545032231c09f08488422623b482e5220680ab408ca2bf021c150e0c8e0e4707a1b281b2e0d9a0367037b81c7e072e037d0393c1c940dbe023935fa12f0a06040503a176909f0850c02b10286cf4ac1729190e86164dee0307c193e85da4316157682e52321d374e0ace42b1017690c0857be436501ca40e5c0e672be221c9172748d97031601b441c2c0e2b064fa6f45108c86110dd4a15f015f608866e750c87430b26f7015f40c9f431639448385038a81c740e4727aea2be830b428eabd9c321d0a580c9f4308a38283ef31b3c162c04f11ae3823b9190e96f42577898fca0884e8310d22391d0e488e4a4725a1b281b2e0d9a0367037b80e5c0e670368837280dd406fa070b01b780e0440b503d035dd10c40578242960295c193e848842df15e1c1056844c6c87055a0dd38232808e4a34b0a09054e6bbe020ad0ab41ba704650505847722068158c0ace486d0156408e4896a469b08ee42e535d880a9c8a5e2ba9820ad158c0ace486d0156408e485da44638307c09108936024c85848643a292c0a580c9f430888e0918bc0c7b46bda1af919b4066e033601a306bd026de08008416141c03dad18cc0c7b46bda33680cd80d2b02062735cfedc236eba1c209c1d3450f30e8b40b6ae81073844f5c69d8200217251ffe56c1454f02a7c0aa0055203a083af80ef40f7603e803e9c1f568b9a05cf95b8958ae85852b720b18c18cc07b06b82a18800c442c40466d0345c1a9e0d6b2b8f02c3eb6fc11d91ffe09db02a602a3c09e82d20479ba2c3c08a4060102da02c99122c08be026e225380a0a86f9437d21b281b2e06e006dd8411423942c3c1f34d1bd44ed8153015340a8f027a0b4811e6e84522b7ba33681a9e705e190eac40432802d9c5848d5014294812240b248b7602ff01aa519be0cff068d08bbd117c49ab08164d4e851b031983d84b15d0b0a56de1f2f51bd1f3556d6063da35ed0d7c8cda03370b1010d50b1721ffe06220885233681a2e06b406b5835ec0c7c8bef458783e690c0251bd44ed82a6809e82cec479ba1148099333121ffe53ec03a703b5c0f0c07c603eb03f980ff056b342b61290d0b0c436488d90fff03f334fc01e56851e2b3415a08ad520c7b60fed6a786bf2337e55d41725190c8fff031103128455e8cda033e01aa80d6006c006c792ae917548646466f835f80c7c85e805eb017a81f7e85b42910816200b9085bc24d5330cc197c87ac453b077f409e4562722ac0d6d43d1559e09882182942e4a35690d5c8cda066f81ac01afcbd420b928c472b35a2d9c0b908d5b4357219b819be06c406bf031f9176e4e76190c9829431815f982c283ffc1f7e8c8647ff82c38a9365612453b029e8114e09de0228813c00f5887a26b13a35ed0d7c8d7e466d019b819be066c033a01a100d220d2b035801b0019fc06a8035b01b101a6e06ae2b170f0d1080085c947ff8188816ce50f442e323019172c0bbe05952164946aa5267023002ce813dc040c4284825dc42b432190c640c6603180bd1c9f96d6260c8d54caa0e7040045b3904f50b8c8cda059f016780cd80674034201b00aab409772274a21580d7c840c43370155808c141da0b928c866ac89420ca0e68d7b435f235f919b4066e066f81a241a3c0698035801ae00d800cfe034a01a780d5006b60362019e01a6e06ae2af7218c80c602f4727e5a191916ce478242e322efa84441725190c8fff2ad8a2e58188e55cf427094fd40f4489a61e1a210010b928c8647ff8191016ce4782460d017f8177c0b2a42300103114ac095b044706100139c896b099d0400423b21725190c8fff060d956d50c880b6723c121719194e0bbe05bd01509165485924533a118409140460059d01031819a8428021304548643219190b78508737ab0c8667e5b566c78688400464323ffc0c88062205b391e090b8c8ca7060322de80a84a3580533a103108d20976293ac0cd87ff94fd4180c5596431147828643219190b785087060b9bd58477232191ffe54fa2aa9235ed0d7c8d7e466d019b819be068903600363c19fc0d06034601a500d3c06a8035b01b101a6e52b12aaf016d00b8c85bc0323212240a543e0909cea1509180ca358043d012b009b2a2ef44d3a22f814be0f6e6132a1bb10ddc86ca036701b801b7d13da0b928c8645db91e09e1a41725190c85e903181338d0c8c8bba05dbd50182e4a3ffcaa3407a26aa5a17a4aa1f338e0b948fff063db07f40c40062206251338d179e433d2a9581eb18646432842ed21bb11bb48559025801b281b2e0ace43648377c1bd60dee037d02b1809a8082b5cc582329798c1001190c8fff29fa214e40a64064642da01b010b8c8cda11e821a081a2e0d6b043d0100667f41729a994550f2671a2f3c12b60a560269261010dd886092efb05c94623907f517740bb7031803219aa0206464360233681a9e05b4284405c685b3817190b38059249cea1aa519be1b160b928c8647ff835691ab686ae466d019b819be067c0344834780d5406c0034601aa00d6c0d7e2a5501e89134c54ca03d6216d0a9ae4ce34623907f517740bb702c9218c00b38064642952411823b217250bd005e905eb017a809cc8c7b44e7223bc14be49aa4447046a82e4a1729201486ec46ed237790d940d9706cf81b240e320e3f071d81c20a9644ce345e7817a40bb4d321063da15640c120620179d05ca45db107f50bb48c5e02b1012f80c282faa190cd49d04d39529183fac9ac985d05c947ff9338d0bd20c7b431101804a0fc1725a8f6321a0b928c8647ff8276c0a980a8f04f3813c80f4487ac69fab52191ab48d5b4357233680cdc0cdf036001aa01afd51eea8fc866c466f219c919b40cdf06730353e96dd312908a00452a8ed54612671a17a4a7e8d31618f705c947ff9514ca8c08cda033f01a081a2e0d4f06b59518499c685e929fa231ed0a7206220625016d00c0223584a3f05b4985d05c9464321b001b1e52b1063da17a40c604ce3432322eec176e0b67998705c942e5232191ffe0b7f06bda1af919b4066e068f01b001b1e0cfe068301a300d28069e035414ac4a7ec541946dd236ed1b7c86ca06cb81b380e320e1607158383ca8344ce345e7817a017ac05da42da013a10ab205c651ac014e414be065e056722dd8095804dc47b721919091205fe0328016e46e748afb15d754160b9305c96a091338d17760bb7026e214e527bc100111dc85c947ff817a017ac05b4027428d600a720a5f02062246d1edc84890423822f808e488d713142122112be06e0436501bb00df204d04286460b82da3e09a841ccdc863db07f40c440c4aa6af2c21027885a64a08a8d42a61652b5298f94f84a7c453e52824079182c4943fda0901e3aa0903caa0b948c87426314f01175e0bf702fe02fe819360e9a03b5019201f96851e29e8a2c587df43ef9185e8e474392239290d940d9706cd01b241c340e1607158376c1c1c37e44de8ae5a0268c23b9a76653b9028f14ec5090c50920e8b058502c481f900f7c07450763472787bb94e9c7cdc321da754486f69d321614193c50920fc908ee424203b190b1346f611dc8c876437a1614a6468a46029201200120e064a064b81ef91ef4889e02e534e1409a486ec46ed2376d1bbc86ca06cb836681b3e0719070b038ac1c94070829c314d242ed4181281642dfca692433d29a8a1c650e34871c43650365c1b3e06ec037c81c281c540e470727038bc1b3c04d15d04016e416fc21ad04b5818b812b60f3669b3284a48fd28ae7159d172a07a534d486c8c8aaa027c84d7c140e8f5f445f0319814be53554623818880b6805289a1952b4063da5e52910c20f9230c17290bb4d32144af01790096205e61b2386c985e78307c0ac40b7f27e5a311ca66886ec46eda37790d940d9a06cf838681c5c0e4a038402df8185e8ace457385818268ae82012d604be04bf83d291ebe8c66052f831ed1af6a4f6466d01a441a560508452709eea84911b107dbc172926e64dfe0b9484a404a501de00f020784077d34c55910eaa060c446f220b9484a404a50252c094c0e6f075581de00f0207849bed09db02a602a68151e054a04f5813d809e809e6297994bf50ee28774696c0ee6a97d03c7c0e734bc2584252f5297821cf197bc39da0f38cbde0f4d0eae43ac34b60757d4ba4a5d60f3b47a7b4b603c8d0d4981ec990aa5ca8f2a43d0b4b607abd4b800f1c52e1458b0790a6f14bd8961093011162c4bd865fb4de286bd81b081acd33b658432f7a0b948c8747ff817600bb20c36061d81878187e064c064d03a7c0ea2076e078783ebc0ff20ffa609db4ae41e5cac21295e34ad913b604f404f34c0e87e7b0b6d0b0d0d9213d652b621190fcf82c4d2a78587ca4385b3814a4236a2caa0b928c8646238188818ec4ce34323217a0a10e05bc197d5289454d81520152c1153437021b890d940d9a037601be40e0a0e470366018690c328c0f07a3213c0a5220fdb559987e1a94603cb90fc2be9742389b38961092f78184c3d6e0fc28a3a28f721318a3e00fdb69281420ca0e68d7b435f235f919b4066e066f81b0019fc06c40357013e6931c1725190cd267429c814c40c8c85b4023084e750b8c89fa459527590177e2aba149c046102a1222997b943219a3ca0f6f4633147e91bb68d9a02da039280b8c85bc032321888273a852a02ff05ca81eb689de4a1b04f928f283dbd080085c9464323198a4368c4703111338d17ac5221466d033b81a9e0d5a035a035ec58665224032321b050d84866e066f819d80d2c0cde0349027b8a3f6224f4285216d014ec0a5f0234817190818844a059d021d88d9a11520b780531266a85c6864321a441a5606c004f70f1dc28441725190c8c7b46bda1af91afc8cda03370337c0cd80691069581b0019fc06c40357027b8a3f48ddb46cd039280b6805c642de01919273a85fe05db85ca899c68f5b452fa24f8298391c82002134909a2895b04b583d19819a84690206216d11ac4accd0b504f561e5ccc002823865107edc14500a300a2b079723dbda3b051c468eaa1b251b2c854602a481b281b2e06f906fd8281d7c9c144a12fc046c1ca292aba8e221b251b2c86cc43650365c1b340dba037c837fc1bf606e208a989401150c0a6a08d8a52189afa20ad1bb488ca04af8365c0df41412080085c968a0a12840944094604a3839b81d540779077f82e6ca3588514028c028aca1ac1dc21decc6cf25ada5bd04c7e4aef27418bdc58da605ca43b825cc86b8e497b077db411043488e474392239291c9686ca06cb836680d9c0da703730377c1bd60dee0717038fc0e52072e0733837280df40e160715838ec0dbc070228a9114f508a0516842ad015641596082b42ed2307c9ef08ae602ba028e8816a10da026a13e549ef40eea4773a319820388a5f03482556028441729159cd10a02b102b180bb4882b430213d7515f4057c057d93f7809f006380643ae4e9096808ca0316014094704327e0d0c8d0e4344233680cdc0671069581b000d1806b606bf913b81dd48a36205a81dc910f51a6e080085c9687fa2a78153e055203a083af80fa0510407cbb1b3c6b8e4b5b4b7a125ec0f9ca63f2577941105ee2a1a44723a1c911c9686ca06cb81b380dcc07290397037281c2c0e2b071d81c08a232855a0415a28e8882c1729a20c85620563017691056860427aea15f015f6510a27ef01ec1594c862072750a870547028d808e13dbe1f2e96f4159d0514028c028ac1e3cc8930f6105ca6879a2a98154e07d203e62fd0d201a872e436501c1456742d9cbaac23b9190ed092428a014f80a74053c028c81460145c0a2b286a3437116bc0b5f02d881d281d9c0f6a47ddb1dd984cabea09d3d08ee686b221b810de043928480e87a35932f1c3ad41ce41d5c0f27078d343340f24c97b0f2105ca458d81e418d9e2c411ae3938292de8263f257793a0ca08821a44723a1c911c9486ca06cb836681b4e06e606ef838b81c7e072e070b038ac0dbc40b5078ba13506b96078c685081769183e05620567215681056cf78423602b989e9f3e5611dc8c8745db018100ab24d8b456722a1814ae231702960122115d68c9f457da3b4a752a2c6e842c172995de4e832844817690c0805599d030c1f5669059c0b250c86432f1d21a83783eee83c417250cd88cde43392336819be0ce606bd81b081acc488a18fd50560743d07583540b2a83b091b4c3c8418f918fc86320623cfcb84772172996b6d0554437021bc0872090e0b7a12bbc5ee2d05f42b102b2c0bb486049d0305ca4567215640bb4ce89460f81818160c93b930e304c6a0914f5a282934120793c5bd08d9e0a3a046d92bbc4c7e504a68240eae9ae3940a9584204f10b4ccc0a82da41b2833483358201a872e472f21b281b2e070a07150391c1c360e2f0390140bd0ac40c1f0c38a2b3915ce055a27bc082b82e5217694688055926a40c2f82e533f081056841602ad02b390ac405da45db018109f96863228052184415f450144806a1cb90d94070a0715038ea7aec321d43489ee6128ea5c590e488c9f441f0365c0cac45d20b928c2f4723a1c911c9686ca06cb81b381bac0ddf06f581cb81b940de7070b038ac1c760702080693d7515f6057c27ef03c699fc0866c466da33790ce0cdf4466d019b819be067105eb035ec0d2c06c20693031ed89dc8c4a13dd040067ed040c941c0dce92ca608860af104c527eb2221c12ce8a6e2cba04d4078ba275c0f18cc4a4447016d008a44c7a60b9ccb882e4b338c175486b043592336819be0d7b036144e9820021729108e0ac6056722aa80ab205da45e78307c9f16040c67d5240350e5c8e5e43650365c1c8e0e1b071781c8030e28ae79ef121a44723a39290d940d9a06ef837ac1c340e2e071f81b789ef08ae7205a0597409a80f17443b93de80f18ccd8989508ee4643a261c17d4885e431b01130193e8488429733c58643219b119bccdf4466d0337c99c68d4f06ad035ec0d8441fd43180191916ce22ed42ce05c6844d026184ebc23b9190e8b7f274f22c190858049a05f5219885bf423b90b948c87456722b180ac4082b431c017690c084f5d457d82be80af8093717af0122149da327e15dc9bad041f0bce847733c9908b808ba045d81214103e0482270c12bbc0a3d3d3a0ae86b160b9484d1426930ca0096005da42fa017c89e5e8e474392239290d940d9706cd036bc1c340e2e037d0393c0dbc089e0643a2dfc089c0584423922df90a900c8e03170a078617a18650a92100d439721b280df20e4e0bc28a0784772321d9e4485b18da708ee42e52321d113c4f0f4364a36591b3cc6cf428e01b281b2e0d9f05af02d7c0dd8070a070d81c72754423b9190ecf0945af1386095df3a620a3808ee4643b3bad515acefd09d1b0dad0dd88b5f036511fde765423b9190e8719438d238d90d940d9706cd01bb01c360e5f0268a1349201a84ae05af820ad158ce8369d5e4ecd438ca38d90d940d9a036b01bb00e0a0e47072f8134509a4cea94477215681056ad2e276a0186915de900d4240844584772321d8fd28b5f11a22bccc198e18669d9486ca03761f55847721729190e8e1a2760215640ab405da4415b3ae1697423b90b948c874575a15d90c0805da675b3386116bf3a7a0b9484d14269337d40be80be7041f43418385238590d940d97038c83768faac84a4567413498fda4e9e0bb508ee4643b3a7516bc05b003f531cac7ddc158a3f553a009d264e9703c821d86369414710d8d3a5492f61e4a8da6c97b0ec908ee4437021bc08720e8e4743a15609d02860403030172995de193e02ed21588160c8e1a5e540e1b92778aee826305bd09cf20e870278939a09c9cbcb28d9e08ee42e53399d10dc04390747215600b500566657781588534485da4334833580c085ca2161d2f1611dc85ca65779393d08b8045e03b2215600b50056642b1013c40bb4cc00030206e9418b60eaf459b32f780e24875846cb81c90b955393598005a66515c05ca42788d71c98004e2d056722b180ac4082b42ed21810190e9bbd0dd2840342f82cc024723a1c91727486ca06cb818b01bbe0e16071586f45193e84d4057d829b9469c10010ab4082b44238103114744e1b03cf2948897bc04a812baa21dc19be068a068d035b8134f1a6e82a00c0f052b199d837625a15efdd383d098c4bcc6705a5dd50b502f7c8cfd4e0a4bb1a5dd59c120b0f1f8d47279799051e838904f10a14a89a844c296a10d353f831dbf05ca42ecc13b851d10c915f82157f4c5f05ca425202528129604a603c48175a5a444acc2e5419b119bc8672466d0337c19cc0d7b03610359a118c35690d5c8cda066f81ac00d800d7e2059a895219ac2c3c161c4dda479fa1ea91e4e851826004bde82e4b304c2b0a878c479705d8d1d5c0790667da14e80a7805190517028ac82800f1a43c93362d172c0c4702da017259b444db64318016f00b8c8d5b4357219b819be068c06bf018f1176e0bbb3ed50400464323ffc0c8c86c04360a1b0919b4066e066f833b80cfc0d5a068f81ae419bc05c658b7230689b1a8f4208008c8647ff8191017fe065446c3a1b111b1c8cda0337033980cd80d1e035c033bc0d020c1a11ac0c5b908188450021304e882e4a16d09b068c770319103e5175497d38273047642e4b34310ca006222690135ac0b8c8d5a43572336819be067c068f01aa81afc13b5431e217a817ac05e805a3213a1111c4d1216ec4d67031e3352e671c10011af686be46bf233680cdc0cdf03360347819fc068c03621305546b006544229011402da2842602448246d0bfc04e8445f0305811dcb6636641061682e4a2f580bd1351e37b02b3a08008489043d134a519b4066c068f013a1088c045004470dce9982a840c43650337c082c2358423001b580e140e2a035481a0116549d64033882aa81a3623b747a708ee4643a19f81b0e091b432a222f8935605fe990b040042e4a1b010d8286c2466d019b819be0cee033f035ec27648d1f066f08d6062dc863c420621140084cd4a608008c8647ff933f50b7823d04323221e8080206c0466d01a081a2e0d6b025623c682e4a8efc6435337d0cd88cde43392336819be0ce606a7835681af606c206b3133b482801e4a0b928c866274a16d00b8ccc2e02de02ea90c8c863286ff05c947ff82ea92e922fbe11b64140266d0792a6252114a63d5312908a40450263d216d2666c17251ffe0bef660e217a01aae8cbe466f86c882e4b05cc99708bb705dd9330d0d7c866e0346014a026e4321983facc2e43180353d0d528cda066f81b001a3423670c8d040042e4a32191754863202f502f580bd04ca3063da1888986685bc0323214a00d82a3d051d9a19b8084a0590456f08ee46432321d1af686be46bf233680cdc0cdf068f01b0019fc06c40357013a10b8c8539032f0297c16ec0646478d2122412368650031101951117c05fe19bf8327d37b88e47472521b281b3406e01b9d21b780910892e45fd040042e4b31680c7c8d7b435f235f919b4066e066f8359c19fc0d06034601ad80d5c05b402e328d600b7816d1662ba93dd0a50084e021302e5812368bdf42308139009591a6e0c60063202da01725190c9d1a60b9835ed0d7c8baa466d019b8188e06c0036209e5c3235305519be06a906b5035f898800c7e431f2311c0c4503e60b928fff02da130b817de863202f5017a018f686222619a14a010f4e4920b8c8d5a466d094590a646f560b928c8660fea311c17740bb70318016490b3805c646ad2356d19b4066e036001b100c8c85290ca905c947ff82fbd81f205ea063da2c7859fc19e019fec5be0a304c000b4c9301198188f4665ef0f5ba60413009524085b482e74c060757c140a5ef01d6145943ce997bc3d3a0f3ccbde0f51066c466f219c919b40cdf0673035ec0d840d66112a423182e4a1e391e6c8f4a428c12f790cd88cde43392336819be0ce6033d019f81af606c206b3089505d88a5de063f218f910cc04324bc116991762295d519be0678068d259da5ea12f498c92cbc50f1d435e65e28f27a5e60fe0c86ba8f475fa331a38b4cc18e8978a0f2e25e2112343c8d2bbc9113097e0a31244211dccb7d428a014f80a300a2b25d9a117011740eae43ad227ac883e0472454d8f7ec95df056e9750854c04f5827982b0a878c65d481e4908cc19430f2122b196db4ab903c82d71c78eaa817066f833781a1e06b206bf125ec0f24982946ada19b819fc2b62657785bd08d9e4b8a10d221c911c948d9706cd01b440dbc40b525bf0f1782a4840350e5c8730436501b380da00de6072381bc896fc2ed61e2f35e896cd4b79648803ab913d72d16968a89db02a5027ac13cc49100ac2a1e318d1c079060a001e4951a0392f4c14a356d0cdc0cfe043d010012dd8040c4417a2f09e3aa60a519be0d5a46bf033680d8113a60b94c8a525a2a12800948094a04a5812981cde0754075581de00ef4078003c081758968ccb4842c4cb47a08c8771a444899fa2468efa82e532cd5153c0aa6055381de41eee07d103e912ce8891a3e6e0b1207cc456721c15910a383a11dccafe4437021bc087204860487039a81cdc074103a4823fc120c4875648801ce50b1216f40743a147095fe8b1b244492bbc5ee284d16588219a419ac100d4397239790d940d970385038a81c36acea190e8b7f0961286910d940724470d038b80e5c0d97070b038ac2758b83345bf2331c15962c1a92f63a3a11dccac8422c8117011740484024283aa81d7c0766248803ab90ec2cac9458b4ae8838ca38d90d940d9a07238397c201a86920a3c497b03b232b881d5ec369758d469524448941c09a484d142392253812d60a9b10d2260a578ea8e4746ad2337c0d940cda0349034b88d6c07190360027b884be44ee0eb544311d8d4ac1475b83bb81eec07c12488121bc3c752ae116ae0ecb077f81f40957249101e4f06ae305304c6900f4964255903ee81f2e493d426348ac823b21725190cca8342631229c915885ac05ad02d6c1d940efe1144235691ab686ae428e033680cdc0cdf0348834ac0d5406b00354035f813dc2888213801fa5951a0fc7611f82ea90c64063e42f50b3f858b086e57bf646ce0bdf013450f5287b444b583199e0c411d9190cc9702533a16b00b5c0efe079328a211ab48d5b43573031519b4066e066f81ac00d482641512a017250c641bec4dfaa17780bc0497b02b70fc78200211d9190cca46420501168116c0806020301d599150856c24bd83b1d817c4a5664910d7ea274a89510bec0beb035821ac550de0cda0337034ec1a9e06a006ab02ab80ac249aa935f497f25218236e51ec10010b92856c2246a5f44128f154692fa8b16236785bd06b8e49f703b801e49147422b11e3aa60a519be0d5a46ada33e81a1e069206970355c0d640d6a06bf033680cdc09ee036001b1089d2a63f250c086911c948d9a036f12820816af1d20a92100d43972397d0e6086ca06cd01b381b740de60723838d80de44a0815be2bb58b2ec1725190cc9ff063da18c80c600baa432322ede3c1417251ffe0c4705f7a17a817ac49aa627749a58200223b90b9285ca464332441094204a204a38201c101c0b9b02e803bed2e640a3a1e3aa60a519be0d5a467d0343c1a5c0d3e035081aa41aae0d7e066d05cbd132e8aae0360113b81dd4c9a04806a1cb91cbc8e5f4398a1b281b2e0d9a06cf836e80da80e3606e392694935649af4311126a90c8c8abe02b0a16f0159c855902ad017691056898702360217945fc8446046384f1c091088971dcf0c86463da2ca90c604162117cd262190c8622063b019190b782d1a11dc88cf22ac28bf9124c40ca190c9c9a10d22391d0d94072e07339265018f6862003110908e4c543219190e8c5e0318019190ca00c9f45358184447047152190e8e47439221b281b2e072e07330327d0c0c052c12861c70a4bc925ec0ef849100f230b160b7a2b338200217250ad8448d4be8812840944094604a3c541820021725153e055207cf828e858ae85a80997215180a920a9b8949040042e4b23a891ee493f454f815400aa2055202ea03aec1e3c8f9764a183e692fa2157746ad2356d0d5c8cda03370337c0d8006a402788b4818e5cc71a0527831f918f684c98d670b160b7a0accc8e681f3a9206c93a03b003bd892201e42162c16f40200217255666492942508251c1df6bc754c14a337c1ab48d2a06bf033680d8113ce190cc92043ab23b1d817c0c4a1320a337c0d5c6066922005c943c92312878eac6934c14a337c1ab48692069501ac81afc0cda063da1b02361c13c48d1840df4336233790ce48cda066f833981ab406c206b30895234b523f89150448d03c8b1a3a06fc10010b9284a1025102518128e0ea78d4705c9477f03e7c1e4ca2886062a35690d5c8cda066f81ac04c8286243d710476464321318914e48ac42d602d6c1d940efe11442356d0d5c8d5f43370337c19cc06a806b5035f81a7448ca07e3a3ee991a243ae0fd305c947ff83128847e0c7e463da17a45f7c14789178100d07dd22c588d9e28ad2388216a07bf60f3e43f4a1349129d1ada0e5c8e5f637c01b281b3407a9437601b301c6c09de026921345274621aa079f2b4c43da410018e4e840a2448912343b143aec1f3f201e080084764204010240868086a0435823ec0e680736039f01d000e90487f605711a7439c428ac1ebc85892444c26587ff811641d6e0ecb03b403b591db51a76866ab0460dd89685550106ec46eda1b281b34072e0725040340b12943a080084764204023ec891a1d121ffe078507f303fbc86361f9a1cdc0e7e03a081d240e98485d0e8b08ee4643b201d121e0a460523814901ddc0f7607c381f20120e0c972324a18e8199e485c03df22d2a246c2d280c740589241c21b251b2c8d9e43650365c1b3e06ec03828391c1c360e2f038e03de90b94c83e42ac817690b948b7f028e013450be805f20617a2b9c16fc16060b948ace428f0134909a285f425550f7a428e12050867a2b3307bfb20983eaa84d25d04109948646095b07afa3d291e6c8a5f0f0018298376237690d940d9706fd01c640e5206fa2305820ad901205ca456302b3918de055902ed2307e1a0c28ac1ebe97be0faaa1bb11bb486ca06cb837e80df4460c44bf011b0288423b9190ec72745af02d7c0b6005b1077f81f400fe00fea032490d790c740ccf05a547ef8385238590d940d97070d01c641bb40706270b051e23f10fbb82e5218100bcc2bae183e16063eaa895f109481c6910568d970216392882e4b1ca90ad80b16239581fa978ea9829466f835691ab686920697034f80d520d570359035f819b4066e03600363c0d88475263c082ea9176c0c4723da22af8166e0b3b20fea18f10a74053c051582edc1ed4a4112132a6f550dd88c160365038682c0c1729190cc76c23c4a14e80a780a2b23bb23da912fe42654376237691bb686ca06cb836681c3406fa0727839280c5c47920323218c00b780b46465f2233c182c061942a305fe517cc160616ce0b2a432a222f80bfc0bff030d23cfd0a926b1e0b928c866274a31ed176e0630032322d9c9cec17250b948bcf031911dd889d28c7b45eb0312813dc44ee8ee905ca451583da984ca97be06ed217691b2e060402aca51782e4a2aa8163e058e23ad82ea9155c8632020b031ed14560f6a619e90995159c86ec456316db82e4a3219172c0bba05df074690c78853c031817a68200217258e828aaa23a191cb90c440b670593a1070155c8b9605dd02ef84d38746a157c433d159d05c9639a31cd41754863202f5017b00c7c863c429d0188837806f56188e705e190c982946ad233680d802c510643219190c60442a0b511ca688d61f92282485585789040042e4b1c55153e055207d303eb88aac8ccf07cbb1c6d0a3c46ba0a3d1c665e92321a58ac07ce42d40b5b0b7751c3916943f8303f12147a31842c585ef9027e8d60470046658333c14ee0a7b053f8150081e2858a131b083500a3c46b28d7d46eb1fc1903c58df48b160acec6b2828f0162a378c1cb91cbe86ca06cd01bb00d980e36805d46ef458dc6c4a0a007ee828a014f80a791962080085c9431d11b6d094204a204a30251c0f040807040702e6c0ba00ef6634fa2c5a369c17258da28b9702e701f798d140fca458b46d2828f46b2828e46b2a365a15b2235c5d65a3050c8e1adc1001105ef7f20a3c469d07dbb1b1884e83f1a1636058a131b46be8633018c813de0baa45ddc4f3a1a6abccc43a221295422222a851583d995e66e4b618940526063da319933a498d85e66a22686c287e04667915b119be06ae02e422dac1f9c8b160b7a0accc0b683f6a100e080e05cd817400ef897d18a79051e1444288a864323ffc136c84d946538601a0500c7e86bda9b546bf4a1c119be0d7e031f303ec63f419b14554337a1af696a153bd467c42a502a5c161e093a03ef319f509e20b4a02c5119d10b502f414d21051e0f29093a05a5119b10fbc8b0f02788162851640fd645b30172151a00d5a466d019b02d324e7e0f2889eb03ef31968161e427007eb22d98847c466146330f6b87ff85f440b90863e435722fbd19be35aa1456423e1ed708db02e5318b9168e464e42520129816940f165ad9403d87ff919208c8a87c645a50fe0c7cb43ffc0e9c8b4a828f0fff231e83b580f0a07c503f9117750c75182a1694413b20a98fe0c1f6c0edf07f701f898c62854c054d0bf04a0ed05183f1416280b48ac160800847647ff9187d08140816047b811f00ea80ed643b6118847f063b7a0c740b0f891b0fff2306a2d5c0e92076603c001f040fa20fdf03f921fd086c48518051583c990f6889eb211f0fba8587c5fe8415a257d095c3ffc0ff80e9b03a703b5c0f0a078603e281f181f5607d607f3433682e53169c86f6455522e1117398bbac5e4425202528129604a6039b03aac0ef0077a03c081e100f10078902eb10465504a04f404f3105217add03a886c23f83142501f6a2ef50521f09c5a65f09c3ffc0ff80ffa074d83b5c0f0c07c607d581f581fcc07f807fda3efd0b5438b782750fff22e401ff01d360fab213445c1a2dd103a886c23f8322e0a1f6a13443ffe1bf43ffc8b760ed703c303f9886f03fee8b60877803c081e100f120f16477ba1dc56b6405aa04f5c098a09d9054c7f0640f147db03b7c1fdc0f96213a07ee8200217250c740518051591675128e0776078705f462a8c3ffc8acc457e22c611235186c0750076d81e200f9007d807f501fe80ff8879643f0315fc7ed43ffc153c0741075f01de81eec07d007d383ead1f5e0f97478f21f3913d709c20800847642e4a2d980b908d5b4357219b819be06a40354115b0891a8a9f02a88154815bc848a164d05c94643230dc0c3805cc05cf13b587ff814801cfc075c077781ee80f800f8603e2a3e3c1e368f5e43de227ae11f41001084a11aa7f061f6a1ffe04a003c2afe0c3c5410010b928fff040b81280094204a204a3039b81d540eee03bc83bfc1e0c078547878201c101c0b9b02e8453c82631b2b8abbb065c78ea8d5b46afa337c0cdc0ce6067b833e81a540d2e06a70355c1ad406bc067f01a300d4806b60362034e889ae8b662274112b889d2c4ee07752146811b604764643313d41decc505063da18880c8c85bc0b991142d8a1c8b1f02d0a23bc23543ffc10f605282ddb05424efe811a810f605a142c8091b8643218c018ec0646531181dc911dc852a0244821ec123688be02c5105404c7e103d45fd0fff02630bef86432312818f684fc4318413f86432319818f6850843113c778f428c86828a01460145607704775227ac852897be2132a1bb11bb686ca06cd01b240e5c0e4a179b133d877da163011b644cd428a01460145607704775227ae25d512b8895e0770428f112f989340a4e023b2321909f88c4604778191908d405bc2f4b0462225b112e41dd4c27085290c66141ea2da8b32432191ffe449d431801919194c0bef18fd04c6895109db027a01dc9087c04d9429c9e00877b216a02e64058a892b432446dd21b790d940d9a039701c04bea4321918f68ca6507b0c864633031ed0a108c4678ef2f7c1025818690bfc448e03b9228ea06e410f84db417291ffe44764252025280e6c0e6f03aa03aac0ef0078103c323bdd85b6157743b8a27ac87ba077e428f0aa050b5004665ae90fff223583a6c0e9c0ed6076b81f180fac0fe6216d90ca4795d10f5104e0434073503a680ea20e87616d85e04509428250abbb065c78ea873946ad2356d19be09eb066d019b819f40d4e06ab81a880d4806c421f6214500a7c053c028c828ac85880e7a620f90fb40b180e8e42d4011982e0088cf21eb04e7d15ad0b220b948c8761cea131813d643c22218a17600c980c9a074f81dba194d10651054073403b501d852aeec19721f6214500a7c053c028c828ac0eb4c41f0a76216a087da1d921b748dbe436501b380e3206ee82b705ca4643b1049175e0c9b032703a5e194c172987fc8aa6055381d001eee07d203e6255dd87ba0f9e42d402b3d0e0a8e0f436501b380dc00dbe08a9c324a1f5a1d201f76957760cb90fb10a28053e029e0146414560f6a619e85ef887da07ea42d4141485b34234a1e741f7a1eba1cf81ef4957760cb90f741efec1f7428a028ac1ebe85a8219e85ef8a0a42d9887b041b1429f014f211a414661a7cbd4a1e6c100116ee139f443d8bd55084a08ab4224046a85b341b18200211d90a3c43294435021ac115684f004ef01ce986ec39de08008476422c81168116c08b7075b81d781d960768076d01d81876485140515908f83acd03a02f4843ad0763a147a13a4172516cc415742e4235691ab68cda033701aa80d8006a80593b08fc5e8e0baa42f505a2a1cab0b6c1d5c0f2a079383cb80f1c0f1f872940f40f21438421c5a14500a7c053c028c81460145607568587422f43ab305581d8e85a802c5028e8b6bc100108ec886a0435902c039c4188863dc3bbc0f8abf830f950fff04131051c3a743ffc86ce1fb22014baa003762376d22a606ca06cd037ac0e5c0701072517a99318900bd0dd89685743d05a982ab0b4a0587c2db85b3106ca187cfe0c3fb4fe0c3ff4fe0c7fb500cc7f74fe0c7f74fe0c13d63cbe865086ec46eda1b281b3406c90397039285e66410a1e4e078e078fc31b8587bc9ba0ad073982e530cf45e6621d10567288a90c34871945e381b28866886ec261306c9071f820ad09802faa0e0a870843650367c0d92071906ef1f55828a431b8be38c86a195a1b280e32072e080685f05271e0724532b8ace870301c15eb4c147a18dc172909a484d1425816e1851d12f2838ca1c710d940d9f03760367809a2b9ae09a505ca4643a3ffc11b642ce45d702fdc0bf807f845a503ef9161f0b9e080085c9464322d9882caac21205f103d88196c1732064031f94c82c1b74f6281af919be0cda0337033fc0d5c06ba03628359c1a0c06a802e3303b94c460ca7056d02ff88588059245d529fe408c20b3702062256a0ded065c85b60f2a44f5824e885ba8b6620d8a14f80a79099e1fae85a885b50518838b41f7451581ed908cc2d740268a4d7d12fc06c943650391c5b1030be8464853e053f014f00a300a2b8587040042d122dac109d056683fe1726169404006137b0ac113d61585427a02c3c5e942c00421f0a0942aee96ec06ada10310cdc082f067f42ada15503cb885581e4216d6246e84d042740f25429643f0a3dbd854a42681fb705a802330b5d049f292ab426921b252d28897e04af81b2811ae262846dd024f8ad8509cc0f6488ee45bf85ef882b695a90376237691bb686ee43650365c1b3406ce036481b801bdc072e037d01c040e282f3308a98bddd16ac846602392235c08d804884415a295c12bebcfe0b505b6284d04270211f0f6782d4399687ff83fe81f7e8f2b47b73095c84bc8b660587908d0abbc134509a4c25f44bf0257c8014710917f4e5dc2e5417291ffe07ec42d401198265a2d7472ef040047ff8279c09e40b0f17a501e890f58a8250abbae635087c0d5a46ada5bb011568cda033701031089206a203520106015ac9ac6188f03b62f7c415b43762376d0d940d9a036481cb81c942f33267b3e13443dbcbf85a5422f831f2bd1c63f41001190c8fff20df82c3c832e41c5024e05e042fa228704abba337c1ab48d5b469f035381aae0d6a066d019b80b1806a203521082c0c7c8c7b60fe82fbd5e9e8b6b13fc019100ca20ad609c91ee882e4a32190c60063217a38191917548c7e45b502edc177422b40add063220fe0baa97ab85c98643218c05e8e064645ff174082e4a24e82f0217d11438255dd19be0d5a46ada35381aae0cda0337016300d4406a420ec22b594ff00baa60f0abd1d7ab41725190c8c7b463f218c0176e0bba032322daa0bfc1725190cc1cc063da31f90c600632032322ea916d40bfe05dd056e82e4a32195e8e063e42ee0bd3d0ca28a120939057a0b50157f099684e5557f6824a16cc0b0f83630fff112a012e8132e8bdf4277060e82e4a353c1ab40d7b20bf05c6a0b9a25482e4a32191ffe4197024e05e042fa228704abbb055d19be0d5a46ada355c19b4066e035201ad88334af4702ee01888830c2eaa18f68630031941938360233681ab4049c2aef0c864323212700b9297810be8855dd82ae8baa46ada2edc0cdc06c4273b064642f5016f02214c179058f8180810f615ca18f68c7e42f4816705aa42eaa0b8c8b3f46ada16400cdc0cfe4e810c86435821ac919b40cdf06ad035ec0d8405c642de019190a540622209e8c7ba07b02d988196a641466f833fc0d8a99164558225481b7097e10bd15fc0b95093a82013d6f0819083e12d50b665a9f05a681c10fff20190ffb9fc18ff78643a32fd42f436e90dbc86ca06cd01c640e5c0e4a0806901b97a516999fc18ea682d201fb90b14132d0abf8bdf0a71416a0b6bc293c32345a6555d42d9e09cd00ca015cfe0c7ff45742015c10010b928d3b06a7835681b0e182942e3219510b3805924593a1070177c0ada155d05ca47ff81290129604a6073783aac0f08078643c48175882328b4705a503c596b640a3b8131411620892162877bc332c199e0f16607e8ef7a082a1524152e35b2466b840350a30072e436501be44c3aa64243100a06877bb03f90c740518130ea2c3c5e95037e1e2c8a3b02d540988312031180b928c8643191e5385b30188a065d03bd199e0ef707ff903747dfc2c3e07642da89cec2aac2c943ffc81ca3efe1ffe40af1d370c8646bda5e746bf43bdc1d0c076014251037e06ec2d9a06ac13c42d32af667f061f8a0b50bdea2fa226344abba18f91ab491bb5e8f05c846ad21ab919b40cdf0358035f844a8b53e0d220d2b7bfb0c86605f019190c6005bc02e3235690d5c8cda066f81ac01afc22540c7d06c043612336819be0d7b0359102cd44a893a608f011da181e0a56332105c943590b045320c14620574fe0c3a9413c411568cee433c219e519b40cdf033881ac00d800d7e1320a357844a82f390c7d226411328f7ec0ad285684268a1569093418e88074404202e5300e1808a40334250012901294094b039b039bc0ea80eab077781de80f000f0703c40206c17563f59049d1018180ca099e03b8a13c480f2aa762825077e601a83b997c02a859153b05a650c84864142b4a19b10c40404a4555033681b340d4f036f023ad117c9c361bb686ee46cd01b388094bdd21df48b0f1425101380ee2899e46ed21bb91bbcad7446cb81b381b3e0e07072d01c200c84c0390ad304f10b4c899448076b0d6190e8e4a072f8186542f2186a0b948aa60553b97382e5224e87f0684a402530169071981dfa088caa120b1500e2165e157a1def00ce161c39cf7fb50a560607af73849d3f8387ff8fe0c0fad00b213cf00b609e49ac227441346147e57421ffe07ec451f8ff34802e854502a40454d4d82178f037021b280dd805a407ff8fa8c1e5684f107dfaffb5072c3ffc7ff884f10795a13c013bc07a243d630014201488ea437621bb97fca06ca036701cb81cb4839e1b748dbe46dfa1b280d9c0d9f038c81bb81cb6fa8e1ffe05a41ff5236e91b7c8dbf436501b381b3e071903770396c7f9cb8b65fd8a1614739c16997fc308ea5feb8e7381ffe3fe01f7f0719495fa1b2810b4a12e1ffefeee1ffe3fd94b4c8f84c0fcc858841f93f5b7c010fff1cd48f2b87ff816141f7ea0f71072a1b287f4e8857042dbfba9f518f2b82a6023b95f8230110475a23a9118e08ca1cce820ad11ac048843702371d0d940d9f072b01cc5073cf84d7d9c321d1c340e2e038c81cb841dc0641489d88c8c82bc36e91b7c8dbf436501b381b3e071907078396c72f0fa5a11dc86c906db81b800e120e1a038c81cb81056be965cb0840e42ee2113b17b30190541f487064707a365c0d9c0e160715836f811d688ea42108231811b49b00024c024b80af08a767902052604a797d282e52335c7e4a8a9e055302a9c0aa8074003a101d780ef207ba07bb81f440fa407d407d501f600fb2040e1fa28fd7513b604f404f581e711e3ebe014b4cae02c0f988acf4707a1b381cb42f5907cf21691ce74fd290b141f3214fe054079490c8742a28152022a6a6c103702371d0c82864243650367c1c8e0731030d2846030cc28ec0f9885aa72e70bd7183509df7c0305851fa107cc953b262784772321d16fe0a3f02d50159972e687064707a153009e804f606cb81b381b5c0e160715836f81cb40b0f0bb923e6d11d6a4e80c47215d91956091f059705b98643afc751936064e074d0fc790b543efa5ffe3efa11dc8c875e412fa7d16ae0b5e02d8016c40e90074a076583b381dfe07c003e801fc01fd40feb0240828fc0b543eca1f7c0fbf40fc8af4a1f80a13c5f7fcf84d2d320f2742c53ea182e522c584344335d50b2b7eb84ed8153009e809eb027b03cfd1e4eb9294b4ca10c80cd88cdb466f2bd2819b4066e066f81f911a760d4f06ad0361c1aac06c2058b04db8293620ee03f525dc90c828620062f0f6b00b9288eb4475222f8119e05b402e322ca9164e8aae459b82ef944bcfa9913b6054c0547813d013d609e6027b03cfd1e4e87aa5c94a5a650cd88cde4a5a2336819be07194677019f80d8406ca09b7036e80e0a08eb445f0faac0fc894122939043e0587822ad27e885c04e813ea4458d949c82c528df82692e76c268c28f9e5cc4e9037641729190ebe93461d832680ea2076e02c53e9684f5b94e851f816a872c85dca7d108459073503addf26c2c9d164c8c4b155d05c942d0a992c2d042c3c3b14100108ecbe6e421a021a810d608fa047d81cd00e7c0e96074f028fc0b543e4c17bd8f5c00e888746439c22c3c0b4804f10455a33b92cc0bd4a7ca6874903b303bf80f820f9f051f816a87c982f7b1eb803f1d2ec807e947932169045108d5a46af233680ce2066c033c85a6438c60f3e427a2ff191410f92d1cdc0eaa07773e4d846b91b1851faff0858b3e2482e4af7fc7c7485d103a601da41f0e0a3f02d50f5c00f2884f102c50f8905f588fca4587ab779f11828fc79fa3e3443c7227ade70cf8c50ea03d060f2d3e2f44edbcd69e490f8a80b543d7017bd87929f12816a87ae0079142d23e13858b39609b9abd6d8263013c47c228e7f075d03dd80f903c76451f816a809e83e1242d20f84c0f7c8b1679670b0f514f2f5c1eff2ff142a5013d07960058a15c3883f11d7cf2a60b928a4e02308bdc913f48b2a443b02eec557426adc94ca404f5bcf6550b0af7e613dc142a08302c9a0dd8968650bb3dec45a38f7b8161e3db0051f858e8424a94cf02a602a3de8bc3ae80b48f6c611dc8c864643af6d9148c0524073f83ae81eec0f8703e4028fc0b540b0f0453811480f7cbd3e5ed8acb684344169947a5219b119bc8672466d0337c19cc067e034d035681b0e06c206b304db80b6805c642de019190a54091b4ac9022f81ebeb7e142a6018690bfc3c1649cea1c650c4006ca45ef0b0f02290f6c07b62bdaa7b3305aa7a6b0ec6451f816a829d88dba5c1b8dbe83a0828fc0b54394a5092a5a650a9804f40336239d919b4067e02da014a0123688be180888eb97d6215300a9405aa5677040042e4af5e5153e055002a8815480e820ebe07bb03e981f5c0b9a051f816a82c7411ae03e724aa526dc91f9436021b050a8a054802a6033680cdce76a7ad08750076d81f20147e05aa02c50841d0a98acee13d6e7d20800882e798305aa1077086883290f5160abc2b3a7ac884f10278028fde6f4f4bc7a6e8b1b02d50f5412d328a3f1ead23e1c28e8e73a7aaa94ce4a678ae84162c895a739c874c03b483f29162c83f27a7c0a3f1e7e8f5080f228739058b086886e6a19481077083dc2ee2113b0c2d09eb1cfa28495162c1d161d74078e451f027ac1cfe07be458b3cb982d505c300b140a3f1e88215307a3ea6971eff3d0c4b4ca16a8147608ee5e92a12100ed214ec55d6284a9e8aa15307a3a058a1e8fa566c7bfcaced2c623a3a16363d121e8c21d30299ea12a0b14acee28f0858a41ef3d10458d8f3551f0e14745095058a10b2884951cfee4aa7a08874c03b483e1c0f288a3e04f5816a9cfa4f40541348b4b50950a3f1e7a816a879f68eae44f5bcd89e7b2153013d6078e0b1887929e70bcd5820022d980b4828251e6a0f379087c16ec0b68a106079c6936e43602361919b4067106a383519128417212f10470e1cfe078e42d53cc28ac28f3600b543cd5473f8f3083c743ab90b54e7ee0b54058a424b3cc01e50055dd1ab6866e0352035dc10f6040042e4a5bb0797e96d14417810601654857242ef234a82c53cb9820c0ade853fbc9186ada35790cdc0671067f019e5e444e81042ca3cb2472d21b381c1ee53a434460e673049686429b0e6e03a081d240e9807501c8d8e768587877c9c948eaf83650365c1c8e0e5e2f830a77053d8591c4d74e8661a9e86a8466d019b81ab6a1ca169c284a104d0f21816cc0b4e02e42a128504ab64a0b14e52a14ee0a7b02a004db94d7406c0466d019f810f616ec13fc96d1853b829ec0a8026ba273f3c6678d90c8642930f05d129e159204fd214c4134e06464328a29e829886469c948f3683613a18878bab0010ad804f01e372a0b1440413c05058b5761f760f7a03b081f71147e05a92c750b1b03f083219781e89db02a601510151e054a027a027ac13cc0f9707bd01d841d0e0fbb077b01f780f780fba074301d800fc00790479d23d39725296994336233790ce48cda066f833980cfc0d17034d035681b0e06c206b304db80b48287057a5011481f6ebc324328019190b787486190ebc270e90a2dd80b82052802448246d117c15921b9e07b28643217f80b6805c642de019190a503c1649cea246d09b887194310022f8129c5f9e14be14220a2c8d660b9285ca42ff01810273a85da4625a3b69d0aa2d1c1f760f9707bd01d841d0e0ef603ef01ef01f740e8603b001f8074bc8a3f04772eb541e7484f01d6e8ef200f209699433623379739caf4a066d0337c0b0a263f1366a3edd1ab406c208a98391d0e48936e117981b281b2e0ddf03970399809a83bce452582a1877b635c81e9d0c864643a14b0193e8cb6032322d9c0b8c8b7611e701ec914be0a2a2c8f054e4294029782c8e8a2a172f87b282e52321d098c39941dc08824877503bad5dd721c650e3486ca06cb81bb01c8e0e56039504aad0c32861a42f901990193e8cab115c2287831cca06cfaac5e3c258486ca03700454dd8dc321d77368719436501bb01c8e0e560269218650c348658064fa1985287c321d258486ca03948ee34193e9f5546eda1bb91b3406ce07250396850ce1866190e8c8e0657019600c348e4a46cd0376c0e5812ab4269286a943241614500808ee4643aed650e32871a471b21c710d940d9706cd0367c1b7406ec06ff839580e5406e206cf04aad09a491531daf8153975f4892f0535029bc45fc8c9f5698018e40a02190211dc8a5704ff0257c0910985e10570c875d9221520150c3b494364a1b280dd80722072381349511410db4643a32380c22a18a11dc8c874faaa1bb11bb686ee4365036680d9c06e00394839281cb43b3046470295c10f404884b76022ad2da28446020b020ad11ac8bf20b948c87464fa14b8195c0658115c230b90be00639457b02bddb9d4ebe50d9406c906d381b801bdc072908a98ec600a9c870146cd1f5684772321d3eaa8dda46eda1bb91b2e0d9a036701be80e020dbe072d0ebe914d40a6f0b2d8126409f00c9f517f21729119406290415a8ae1140c86394fa982f9842f4410c477423b91b7406ec06ff83958255684d24faaa36590d988d9706cd01b700dc4115302a72eb9108fc2964442d0143846d423b90b948c874244229bc193ead302555209a44330e7395e94079042c289b3551343ede13563a7807a722778753207905d500454c7594872e5d4f0e5f852b0eb1d0d94eb160dd8095b09a508ee43648377c1bdc0dfe038c826a827468dda46eda365c1b340de7037d01c041c94054e5d53211f8755c8a6b027c0231d434c1729190e8c9f429c23038505e8c2e44af104b84772321d09108a6f064fa303942dc1b810dc486ca06cd01bb00d980e3627471699466da3379739caf4a03370337c0b0a263f1366a11401f6e8d1f03450454c1c8e872451798303c46d809a616e101b281b2e101306e50381c1c2c07b256ce023b90a9ca6b331693a5403c825a65739caf4a02c2898fc4d9a8fb748a98391d0e48a2f3060788db05b840c2603650365c1bac0deb0733837281c0e0e16073339b09d1e21614502228041ce1a28f8500a3a1707a723ce9201486ec46eda1b281b3406e006f581c640e5c070107250e91c22a6e8fa11dc8c8745430296814b60488464fa18481136a02e190ea8070a9d3a2603c8213c4147e39c3458702c3c4c7e26cd579623edd22a60e474392228a80d940d9703d921cb81ccc3927172fb79a851f0e889161e288a1f6f39ce1d0b83ce94c62bd460dd88ddb4365036680e324ede5e5e100226dca1c209e0282c51cf0fba1d06216141ef40fbb051f82c3c42f03ede0858160a0fc00760051f8e7e1cebc13c013bc0f3648050f4a83762376d0ddc86ca06cd01b380e320e4a072d22b3847721210090ae7c61f760f7a1cf883a1c5ad412ab5cf384d28a762b5a81b748dbf4955a13490d940d9f038c8396dcedcb5b073b68e56472da1b281b3e06c90370036fc22a608eb5cc188ea935485ca86a7835584d82478e739885a4074303e5c0f780790477b01f782d328cde5146a2b19ce423de80ec20fbb4fef0f9703ef03de81d0c2282020021e411d0e0ef602788e6dd14ee0a7b053f8591c4d742f2f5e5922b114680a1d4510029de09cf8aac07dbcb665150cba5a12be097b10570fff027b027a8795c23b960222fc11ccba23ad733a08c7046507d55105686ec446b1f288364a1b310d940d9a072b0397d073cbf3047544cb56bec29fd9bc41cb91cbe86ca06cd01bb00d980e363eab1c634587a81782e52a06512f40534030a05f5d0bb4858021e3085a256d06ec03828839509a484d142b4a15a10e38842202171345907d06418269257e8268c2dfc16fc51e6190e85664382a38391c1e86ca06cd01b380e5c0e4a072d211c8565815681056842c160d0e56436501b8022a6bec60b94b94a1ca6a3ae80f1c85aa04f58cd7542ca21a2030d21810183e05da438ca1b280dd80705109485689135a27ac1d5c83f211dc8486039ca16a813d684962da6289a09680bce438f238f91b3406ce070b837dc15dc841e0a0b0e474392239290d940d9706cd01b241c760e0e0415a6e9c5e748a5451a09b1e412421d10bdf222a93470f7f8263391b870d8582854781520150cde6a190c85bc032328f410d80888e066d033b822a411a0284c17291ffe08db027c828e8718c84a404a5012981cde0eab03bc01e040f08078643c4810401e2cb5b2077ba16a86b528a7f051503bad7198077e5c7d016900b1438d145878e3b877d4321d0a8a054802a60454d71ca354006e3a14451b3e0c6a03988c9f8643ae3750a880a8f1c728d5e00a22b5834635242d8643a37e91bf686ca06cb81be41cac0e5e6aa70c87542c85dc90c82862906350327d0e628d9f06e38d60d14d4d60250ea179314ef0a20051a0e32e08cc995638c626c7077d2aabd13cc1dd20b948c8747ff8dbf5717085d80326032680ea2076e07fd2335c0fc285aa5ffd38b55fdf05aa5fbd0fff1f7f0cd7043d0e29d0b0a058a03e603eec1ef4282c04572e2a5168ea05e0ec226c3500938661c4781f301f760fbe07bd0e24d168e38121ad4a3d391d0e0a2a04f301ec90a68263f08a98de6858043ede1e9c89e610bb244e9339416a86b528a2a1c360e20470f28e7f075d01f101e94959b0a3a0cb6858041efa0e940ece03f881ea965e0149c196d0b0083f24e1dd1d34beae11dcb86e107e221bc0870073c473d227980a68a34e0eb089e6654305ca455302a9c1eee07d207d5380a82708e14d1cfe0eba07bb81f101ef485ca42d50d6a52b360a2a07afadf850a98147410b28b0286fda1efa0b948c875c25a2ebc19360e9a17d90fbe8244a3658477222786ff838211c08a209c121c384242d50e878743ad6a514540e7a5c14ae0b8581407455bba239591cb486ca036701c641c1ebdc6190e8b7f02bb22bb9195e16e670548e56436501c64a63cbd64a67c85e842eca178089d01d154ca2933d4f7394cf8477220a808b808bb022f0121411fc38121ad7ac0040a982176489d0ae844348b01e0b541d860b94b7fb455302a9c0fa4380a42d507cc8643ad6a50f988a2a02b321ec50e0a8e0f436501b380e5c0e5a0320ad544321429fd9e3c17296f94b5a947dda28a80b540f6a59780df852938054c1605085940fc8b35d50d10307c0c34860402ed21c650d94070502b4215a5158c4e720b9485aa1be821b281b740e560320a190918d60c5602ed21c711b3e0d9e0475223ad08d8710a0b94871917d8819050c848c6b4d9d08ee5bb40115119dc8cef466d019b80cd80d1e035801a3041f8376a16050d6a51f6e853a029e028a84d92373503d921f716ef4b7a745430151014d40a6b131f8869145e623a542442231d19c4de69151e379446dd21b280dc004890477212216edaa403446b82329211498fc45e623a542a72307c0a588e3e091204005bbf22068082c040c44b7013a1182c3788436501b81aeac17251c8e0e56030b217f847c68604026e231fc476a90966ed886cc46cd01b89aeacc0446ee88e564365023ad1194ddb60c8286424635031ac0c520c560c9f363b8364820ad108edcd2168e26974ff5044604470dd8c41f8370a6ec5053c6b53370c1ad4a3edd4d920a2a03ee21ec96e688cda033f035681b0e3735020023219091205b4048da1719117c046005bb0103119bc8cdf03610dce90d940e47072b086910a88110643280dcf50bfc233947c70c87519f8cdfc64fc23b90dc006e60244229a921a41531ae3410010b928fff033601ac0081884160254012240b680460048da33f919fe868043370337c0ce20d5b06738346c1ade05c6441da137116ec0aaa02ab017f81754860145e7819406c8c86ca03700454c0dc023ce42a223a685a38169183e42c3c38c6a6514abaa4fd119deb5a942e0019b80a7826c9067f09fe43ee410011ffe0fb607f703a981ff68f9607fb83b7c1ffc35a943f1229fc0a74053c051501ee1113c362f42a602a680a880a8f04f301eb96d968b0f0e31a10f85eea26514677233bd0cf29453066d019b80ce206a2067f01a901abc0ad61b66255d527e885c0048da107056f42dad79941fa1162c087a0200217291ffe2b055459016900912367a022a233b919de8679466d019b80ce2066c068f01b0019fc068c035b035786d3686ca06dd0391c6baa86e246cd01b301c6c36a10206212a046b084dc45b3817f86c781806108e096e0415a13a111940c166cc7040046432321d0d9206e0038c81cb86baa8dbb436f236f91b2e0d9a0367016d0123686fa0727839281c1e05c651ac022f80b78040c43232211c0ca0082b464fa1568374e251e37b9040044772321d088c088e02da0d9740818866c466d019f81a2e0d5a1afb8246d0b8c88be02de08f410ca00c9f43088ce0c0df20e470727018590bfc17854677041602540118012368cfe467fa1a010cdc0cdf03388356c19ce0d1b02e3220ed09b88b7611d9a2aa80bfc06501b21a1b280dac070a071523d38643a1b241c34072e0415a327d158c8da2176caed20b9485da51a201c65243a185a190e86c9436621b281b340e47072facb69ae2a16142844b5c71adf216a00fdcb5f442a301524201a872e472f2397d0e60a63f0b7a098d80d940d9706cd01b380da00dba037c8391c1c9c06d4037b038d80de404d41a4001eb96c0e889f1af4219b119b40cee388304004477217296bee8cda03360d75408a88446044701031091204160244220ad11aed7b20cfc048902da34828e4d086911c8e8e4a4365036680e3206de6bbf0ac6042f22b39130e424a0800843a043b81031108e082b446501568374e211a6baa1c414477211180912048845350235c45f8852c38d708ee4677a19b819fc048902442235c08e485b4043d23668477214d038d6ae1f51a70a9b0e4d11539adf816286b82a63f22a735ba1adf07e885a3a9bd97be065205f8221a2270f1c635412a2d1c5ef82fc12adf0d5e4338819e50b443ffc0f0c8cd71e2d08ee420a020a808b808ba180888e782e52321d5fdeb528425202528129604a6073783aac0ef0078103c201e2408200f16477ba28e819ae05aa1ab3215140a90054c08a9a9b046a8006e146e3a19051b2e0d9f037b01cc4193e9e9806350d4cc775c23b909108a576aef08d71abc237e90d940dba06ff839586a72239e11ae144211dc8c8742442231c0a0486f9437d21b281b2e0db70397036ec1cae08e74320a19096aa2236a11dc8c875a968d4dc6a9a8a8f04f301dd1678e355002442d4c50dc08dc743650367c0df20e560398828190c8286292c27352b0775a297d929c23b96a7a86ca0370012216a560eeb5aa00bd840ee8852819e38297d8fcc14b00c5226c12ee50dba06ff8395811d6854e42800642921983bad6a62853603ba2cf1d88fc23b9091086e04b1086e184638295d310c235c2dbc23aa0bd013a20b94b4d9455302a9c0aa80742075f83ddc0fa40faa03ec83ed90f988a3f066b816a8190eb5050e3183e6d162c05664382a383d0d9406ce070d01cb81cb406414321218a4193e86620330858184772172519dc8cef433c233680cdc0cdf034481a441a5606b0067f01a301a1e1ead44f7014a04d74ad8e0bf9a2f580bd20489043d016284cbe056647cf21c151c1e85b4036501b38123686e006df022f822a604884473a235c119e050a0f63337607f703a981f2c0ff7076f83ff80fc48a3a1a3ca332c0a8c0549054d02a6c201a872e472f2397d0e6086ca06cb836680d9c06f903828391c1c9c06f60366037bc1c6c06f2026a0d25d19dc8cef433c219e519b4066e066f819c40cd80689035801a301a1e1ead434e050e1080085c9429c8b6381754968c44a7012a0081888470415a23280a0484f84244b37f8e3181fa1162c2b3317be21fb95f44b48003d72c47c0f70b253429c8c9610b68066c466d019f83882889f02448246d117ccdfe184c172a4b1e85e1410569c4b4b4d9ba799fe8d18c4f9e1c6303f422c58393411531a372a0b10b88cde211dcb4674244814a00910b1f9029b07ae8e2a2292c63f2343b0f5d0a5e029c829dda2fc2c5913241001686c07ae5a1da33b919de8cda0337019b00d12068c04d3888e40818884702448507d0bfc058a0477271000c34882b4723a3929119406ca06cd01b801bbe06de08a98122109a80472449728d3843d01151088c165e4613227182990297c0f70b4270e318c9610fd0a295458b072682de81153159981fb90b68ce76080085c94643233b919de8678466d019b819be066c033a01a240d6006c0067b033f80d180d0f0f56ab6380c8cb131043d02ea90b6c0996448da17a8095008be023121031111c0856446781690502e858a0a11298fc4348957945fd0c8642a601510151e09e603d72cf1c64a6853902990297c0f70b3d84677233bd0cf08cda03370337c0d800cf6067f01a301a1e1ead43232c4c410f405b604cb2246d09500462586101690502eb3c328450c864e318c9610fd0866c466f28a55162c0cda066f82c380d0c06c20f5b21919560a85b667870a77053db2098463853dc239410010b928c8659cea33b919de8cda0337019b00ce80689068f01ac00d7006c0067f01a300d882d8e032328d606262087a05d52c4ad5eda840c44cb217a8117c09c704d7821590ca888cf0310011c93bf0b0f611dc8c864643ac9610cd88cde466d0337c0cfc0d17034d01b083882864642230227c09122cad43280246d0bfc08be19bf8327d37b88e47436501b800dcc23b4091108ee439721cc50d940d9f06dd0371c81f429dc14f6ae0a147e0cd7196ca1d281d9c07f107f583eed0b5432f003f52cda514eecbb6668a866c466d033b80cfc0686068b81a6838c607e4458b0cd718664868830cc14e465b69eb658db8c4c40b6830d3443d0b2b5179e091b42ff08914117c061a42a60172911d6a0ee06dd219090d940c5644c5333f19a001ea964a6853964b109e665df0cee4677a19e10cf28cda03370337c0ce206740344834780d6006c0067f01a300d880d0f0f56a3578663289e603d52c94d080085c9429c8b63862620baa42da026590bd005ea043d012a01236840c445f32fd8200217254f9e853916c702ea92d188bd602f4017a80b6804a802062211c0b140c8650b2820ad119432fd03d52269c641c07e44587810f82d3a22d4171d0c864299022380c8c89ce442b226bc119e0654423a218801b7eaf302ee504664cc91c63190987e4853d84db9505896470af401b010d8286c242c282c3c19b4066e066f81f911a2e0d1f0f56ac6400f5489e6641d08ee5916a21bc08700486074d01d441d0e85aa18088c94865748a77053d84db9505885c40af401b010d8286c242c2833680cdc0cdf15c12345c1a3e1ead44f30c64039e4c9fc656a1c6303a2a2c590bc433b919de8678466d019b819be0689068f01ac00d800cf6067f01a300d880d0f0f56aca7c64a6073c42c5085d92274597a080085c9429c8b6381754968c45eb017a00950040c59480269c283e85fe02c521768643214c8111c064644e7221e80b6c09af048da195108c4862002c885dc94ca2058a142c8745820021725190c854c04f301cf164a6853902990c96119dc8cef433c233680cdc0cdf033a01a240d6006c0067f01a301a1e1ead43232c4c45b1c087a02db026591754891b4254017a8117c040c4473a2238119e215a0800b1b94687219b80d18950a0a50c7e60cd88cde466d0337c19dc0686068b81a680d841c6309b701d15162c30cc46432321d14bc0539191701cf13d6c853217d806f890c8c8bcf1656a1940448a05fe030b26f70327c8c9f50e52a1a039742799469c23b9190eb1ac45230291c0a480eba03e201f241ef485aa0acd83dfd641a0f4a44f30c85514ee3216590981ef9161e05a451a11c63642927cf642507be458b320e8e31885a10f7c858510d1165e8270814a063fe8a7709b7257a02c8e06c04360a7b5919b4066e068b8347d8c84c7e528e830c453288161463e41efa0a8495e80b2381a693d6c8cda068f3149852f83d7d0b68147418622c6d43d6cb1d643362337919b40cdf0677019f85f601c414de2a227c129c091b445f014090df286fa43650365c0e3207065ee3040042e4ac6e519dc8cef466d019b80ce80689067f01a3046b02d8e18988103162569be244cb2211c111c08be05e7817a8129c085642812233c0df48d9745ed040058b6212a010ee99620d0c8d0e4687a33680cdc0cdf0336033f80cf0c5ba605607e107df01d8461828b4702d481f71630e8a77053d84db94d7416470af401b010d8286c2466d019b819be0d17068f87ab542ee31901796227987a7410010b92b12344b7825b8131c1be2420622edd0e3cb628113c30c21796215300a880a8f04f303d3958140fb758840c47c0f64b16b4343234391a1e8cda03370337c0cd80cfe033c016d00800a358112b9c4186432321d3d6cb140466d019b01a3c06c002940c5250a6405b40323212240ca02403464fa1b2818d406110723839580c2ca2b842ff01880273a86c44363219b80ce20cef069b0346d656c10010a84b123535d08a0512dc09c60206221dc22a433b81a2e069a06ad0c3310a72053202da0171916ec313444471c418643a8f410ca0c4ba12de04e2111e9be2864fa8cfd0bfcb2b60800866c02062223810f40454448da6f24677c1001581e8996444714208200212d814be311042008223808d23113466d01a080d0c21cc588b06910695827b8507c100161988cda03360103109500996429415e8847721cb91cbc8e5f4398a1b281b2e0d9a06cf81b580df2070a0723839580da80dce0366038d81b8e30d944638232849d008df02442937c1056893745bb0c39c0f648a5f0f001d2182e5290310c0c0629030b28ae1183e0aff02bf0176910bc8aee450d01798503423b961a88a5f03d9241112094c33d20941a080d0c21cc0df11eb684678c32919b4069a28710886092508ee4348834ac13dc1581082207b2940b85e4d363c2c397e24c04460ce306f07dbac1ec5b14307c54458bcb10a9805440547827981e9cb09802e5219050c848629062b064f861328e5e472fa365c1b340e1b071b0176918d60be603d92297c11d688c704650937c0b089e0005bb1d2197e0a0e78477232191cac8e5743650365c0d9206e003730399811d688c70465012211056844c046b08bf1126e86500303018a416ec065a42d9017191ab4a7fc3c0116350fb9306b13fb22c385e588a8f02d201f715eb2946e5169039592efc13e2161e1c6353fb2a0950e5c86ca072b0bd653fd41998199c0a77053d84db92bd01647135d01b010d8286c2466d019b819be0d3b06a7835d80d2c06a006ab01a480d641ead54162718c42ee05c405c302e1c5e58854c04f303d393e0e07b2516901f71607c88be0473a233d81b4172560721bc545dd01770595412a409500aae4457040042e4ac0bd095204a805d529d40206426592d18096e02b0a40f82d50bffc604e876e5ffd08ee57f821170117430110473a15200a98266603b22c05d14ee0a7b1416217100b0aae0a0b14300a50bb22c3c227421a41d8d0dba46dfa1b281b3e071903970396d073cc00c1d8ca17844f301d61452a30024d8f1c6355d0a8d08a3722a3d01f416297d5c23b90b948c87461d85dc91cac8e5b43650367c0d9206e006df8454d7dbc16297d64162907e43ffc1ff4074e076b81e180f8c07d607f301fe01ff68fbf451d816a85fbc2fd2507e21615416423b91536244243972397d0e6286ca06cd0367c1b7406cc06e3afb787ff883f10b0a15d003f6216914dec15140a90054c08a9a5e3c4d820dc74b8220e782d208ac451a0a70a11dc8719471b21c710d940d9a06cf836e80dc40d9e0475223ad118e08ca258905880fcd05aa5f5705aa41dd068a068d034dc5b1c150a19ae994a0b948c8745fb817f00ed40ff7466b828fc5f04185a168e28750bc98a20053bc133b466f8aae80b5405a815aa81fa11fee281703f721159115c98294223010e81ab48cda135d885a00f5c8f4744f306680555e854602a482a5d5ac4391d1c9486ca06cd01b8022a66516152eae5a19ae82a64c62132d0abf93958477228d8be1c55c436043968320c616030d42939177c17290ad2856842ac93d68200217250818888e04b708df50bd098ba146e0641506c064282c22158831c4321d1bd6072e4d690cca4c2c861982c5269b8e31899283cc4315c1476190a18f685dc0c7d0b8f46ad23368d6249a986434a2b1058c7c0063f417250d60285303530163088542c3d42542da80ca215ba0b928c864318018c80c8c8621175507054b43138f82a72321d0a0a8502462d06ef827c432190b9092e1171f0fff03c2a1dc15650403628d02e3a09f014121b3e396e08ac966b2e790d9a1b9f07cc03b081f841f762f1107dbabc600fc48cd7178fa29dc14f626ba42cf0b0f13fb8a0945b1413a1079d2b7093fb4333c5e24a25443582336819dc859e5d0c987e0b122ed54665815180a920a97066b819a4201a87e24397239791cbe87304398a1b281b2e0d9a03670367c1bcc06f9072381bd81bde0e3603790371c5dac0f3a426a095d519be0678068d0bb1511dca25443582359919b40ce60343019c84b3a0f4e461305ca913ac84ec51a2225ac113604c214292122109f0094e04638502860799919742a333c5d6a2ebc4525829581e74a575466f819e01a34263f10d22391d0d942ec205a5094944a4495a244a88d664673019c85c4425441e9d263f10d22454c1c9686ce0381028e82a7423b914bc0a860543815145d108c0f131f886911c8e872443650365c1bbe072e06e50379c1c0e0e1607330ba58135409bf4222012215b488686466d01ac044a82e8631e305ca4643a309814dc2441464fa11104524a4ed0ce58196909c085e6062d0abb879d278092bac1698f48c1f8945dc22f316ff03ce95c3a2e4a1725a2a1c43488e47439221b281b2e0dee038c81cb81b5c06fa0703838581c560e6602e522278452c2e4f07a727ad95cbe07b2572da12d80c08285242ed212a4179e6f8a11dc8c874535829a91b4c1ec909f004b61429225380a048a0644650231c0c520c56055da3d384772321d14dc053646d30a3b2f130a8e0543098d843488e47439221b281b2e0dee0382038680e32072e073381be85c440f4e5713023b9190e852c052b8327d0910a403030888ca00f6484f80ded212d818ac2322142928c48129c14120b949031030208cb82ed423b9184c17e4444d8295c24441a191a1c8d0f451d833680cdc0cdf0336033f80cf021a44723a1b281bbe04d408a988a580fb8ae0702a7214a014bc57a208008a8602da0710546b0044602062a34c111c3d3a190e89ab060788db05b7e86864687a336819be0689068f01b000d5c09a609b7028ec5b84115310d228a581c8e872443ee21b281b2e05a406eb037ac1cce0dca0703838585ba48a4b05430296814b615e8464fa900c0c2207b256cc8297c7a7423b9190c854e535982978091095e84535014d80f648f4e42da014a83e5a85c6465d8646839721b281c8e82c641628e47439221b281b2e0ddf0397037281c0e0e160733028ec11dcad9d4543015145b4804884ce581110339884e051bc25c35084017f00c050abb8535014d80f648f4e44d5012d8284258fe14ac5e26150c0a5a052da40384772153914b40488444d891804ed42218244410010d5c8cdf067da82882e4a2eec447aa796132d058502c52d6d86dd01c441c5408eb48a9a24f8127606e25314236680e20533208cc2d7410d8a1b250d9886ca06cd036e80dc4b5ba0dd886ee436501b380dc00dbe08a988eb83e62d5e871b24cacada41bb11bb686ee4365036680d9c07190397039281cb4113b0bb88c2e82c4ad5a8bc98a1d453bcaae65a9c2804140883bdc1f6ead2d11478a1456a6c1725155605dc0b2517d03a3509e65041040042e4a17291dec28e70457211592742282043c8210f01e74a7f64613010310e5c8e5f4b4c210a00d940d9a02662391c1c6c0bbb061722ea90c0a4ee214be8d660b948be746b504c025570a9a066b81f891f6ea28f142505f4450a20ef6099daa39c19be2aba0f21040042e4a2a78153e055002a901d041d7c077a07bb03e7c0fa00fa607d383eb81f5e080f05cd0236c58a0118207cbab3b1152e0a9a054d8335c0cd20cd60806a1f690e5c8e5f4ca421b281b3405a8038281c281c540e47036601f3958ac90b20587820ad1f34855a05672158846886f665952854402a50279809e80f4b479baa2c80f9cace1107e07da962b2321d161e0f9a565ca19405848862205b3814a416ec0592435421aa50cdc0cdf069b01af819fe06c502a1231ed0ca8887a052f831780bfc091b43d8222f859800c9f4308a33d839721cc50d940d9f06dd0371c208a8bfa1ffeb2d20c0c16ef0c2d0c9f4303061696202336819dc0d17034d035ac0c020528043d0507d586e150a4ca407da451d2c9b858783e694c7e21a44723a1b280e5c0e67163a8319837aeb10258b68b0f07cd24d384c7e21a451328a2b822a60e4747252a2240f9c86ca06cd03c790e5c0e67036f07a4558c62c751620233681a9e05b40643216490b8c8b26463b016f0117c0646423921b05119e066e456f08ee4643a19405848862205b38327d16ec0592430881aa10cdc06be063da122418bc048845378cca86ad2356d19b4066e162021aa00c440b670b2528a707cd28994566607ce4643260a51ab48cda1620219109a1c332c199e0a77053d81f694d740a3f1623883f07cbcb0d842ce3e6a19dc069a0de2aa70c22a413d9619432190d801e4f378f0cfe03460246d09b888be04a7050584e38454858b0f9785878a09422b42c38c14cb0950a8c0549054b82a6c201a97dd072fa1cc51b340d9f03660371d438c899111bc2d9c0c44133e0b8d05c94643219b119bc8672466d0337c19cc0d7b03610359844a80c7e431f2311c0c4493ee188e2eaa32be327e132c89cb44d7013584d7411524ca20b0f14130798822c81da41db60ec6532887588e31a2c3d412c1e450f2807960bb18a09878bc2a5c201a872e472fa1b281b3406cc41310a3a04772321d57748b5e05af816c41d9c07f007f501924192c0f2755eea332c0a8c0549054d02a6c19ae0fee45a50a2015994af2457a80fee46678a20050ea29de099da337d55d418e8579a2a02550fa29dc14f60a7f4d7509e6027a01ea950e83cfe168e149c45a503fb95782a2ba0e0c8d97038917348382a383d0d9406ce038c83968298e853657288b4715cf8aea10a982bb15767104b0c2d14d0145915518477283f108b808ba0473a36e90d942ba1438c931890d22a1641c8e86ca038c81cb84218ae820b481d9229a0868a11dc8a9b0806a1cb90d940dba0ca4211701174239e15361948201b2b8146658333c14ee0a7b053f8ae2d56ee222e434b2b82427a0ae11570c8edb41f9282c0757a0fc83ff0a0b07a3c88a50d2ca20050ea29de099da337c56a22b5515370ad8956ea89e6027a2b4a931b098fc51640fd654680adb844caa76e0a8c100d51a001159115c8446021d0ad91181e172a48d32b4a46132843940b81159115c8446021d0ad58549c854602a482a6c0cd20cd656070a9a56990769076d83ab955743b7e19ae20fc43b483b6c537c89e6027a2b4682e4a32190bf20bf650ff2b4343ac2aa50757c83f0502e2b3d555d01eb94d8e3d1e0f18a6c71e2f20f728230b7f1599816e415de8c2a11a221588583416a0a094a05c08ac88ae4223010e856068c8755918327d4c6c072e472fa1b281b3406ec510308ee4643a2d7816be05b11586a1b280dd8070a0955a2bbd0aec8c0f0615015681e7e8b0753638386d0f548d9704bd9c1886ef83868160e8c2603d5226a84d8e2ac31e7f0fee145907ee8643aab5155ac0c9f531b01cb91cbc8e5f43650365c1b340de6072381bd81c6c2aea5575860a51ab48cda135d885a00f5caae31e8f2ae25241182946ad233684d76216803c623c5d181e5caa0a300a2b078d260a51ab48cda135d885a00f188f174613091204ed43fb954d63c9e11dc8c875562a1b280d920e1a03970403516be05b103f5216090b5019424563132283828a2b94a5c303c137e8de646f3a1b281b2e06c9038c837689d1c14613b2c23b9190eaab045230291c149407c807bd22c5946ec16240b948c875549a1764186c0c3b030f01f85502e2a984725236681c1c072c145708ae01fb68ffe50b403d1955322a6b1e5d051e30c9165e0c1c83d6d4d8e3d1a502e9b1e0b94aa7b42520252812960788077baa05c08ac88ae4223010e854fc0ee6536381dd12cbc9762377f051e133d06ec542b8ddb8607826f9305e60e60b94aa6a455301f480fb0a9d20e0aa8571c1d28170457210e834b08c0f10b4079c83cb21ff90a3060760a30a482549c0fbb131f8869150b20e474725a1b280d9c072e038103a1c0ec21153147381f800f20a7ce428a01460145407e243d928e95183e0c6b11c7a18a515c423b9537c2a2f448701d4044ca2264131f8869150b20e474392239291c9686ca06cb836680d9c06e606eb0377c1bd60e1a038c81cb81cce0de7070b038ac1bb60702537908ee4643aa7e516bc0b5f02d883fa854182a170793aa87d0cf08cdf13b283fb9147ea80a08ac88ae4223010e851c28c0f079fa9b1d507c1478412428ad079faa05c08aca6c7022301ea9184c28e22cbd05ca428a0a8090a300a2b0793a3da92f7c209210e894ca87f7216a851bea1a2146805978307207aa53638f3f9132889904c7e21a453290a4401c8e87244725a1b281b2e06ce0373037581bbe0deb070d01cb81cce0de7070b038ac0e04299854eea1e590a301ffa267835fa4ca422b65331076908a98a2b81faca1a443922392d1b2e06ce070b038ac0e0428d0022b222b908740a3a099ca356919b426bb10b403d5952f81e8209b0150a0800845644572223d43dc3b6d4a24a05d0b4423b95330886e0437810e452460ea654d103a3951a0045644572a6910a3c12ab49d622dd8171e8d5a50b4033681ceca6bb0b72873c839caa671490417290b50055802b325c590ac444ca0a2805180753216a9073ca44022a628ae13290a05c08ac88ae4223010e85296a97a428a0a60d0a30182946ad233684d76216803d72a5f07a3c60a51ab48cda135d885a00f188f1746130303d4b7ca58c30528d5a466d09aec42d0078c478ba3098181e0a3a02002a594081888470244820ad4882055a02a728c5cb86ca5502004231d17f41001524028704c14a337c1ab48d0f066d09aec42d007ae47a3a3098181e2953420096738200210312d30848904a70910409c0a456453707ee43c92146050e08cdf0687835f93b2c23b908b8045e0242886911c8e8724472521b281b2e0d9a038c81c480dbc0ddb140b81159115ca91b07572a47c524a85a802ac08a580b328b36476fa16c80c4016584c8307645490a28fc0b54845e1dbea2543d230514028c03b7d0b5485e20a3c14ec42d401d9130528d5a466d09aec42d007584b728eaf82630a3f00a3c08ee4643aa32d148c0a4705250162851ba07be541281159088ca4022e5660a651b828d303df2598c7a541725190c8c37030e01f200b980b9e028e0a3a00ffc858a09a70a224424a8fce45a783f6916cc264914628f5a899e13b583ef03e5c0a380f7a07dda8cd89dc8b07830d2599c577c1fa90b529a6e502e0456445721118087428d307a529b1c1e6c8c0f325f0c26027625d8830cc19e50ce20d5e3053288803f00a3111dec858a09a70a224514e1df243a2597a5150a8a7140b81159115ca8af02c5085a01e76a8b207e3260a51ab48cda135d83d3d2cbc939e201505a80abf883dca0a42c590dd41561133460e51c8e8e4a436503668b20ca299504a4e7e502e08ae421d0a28550fa3ede1e748fb75363816241e9c934e1448a1a48723a1b280e3286e6190c85a245a322c7c0b78139d0c8d0e47472521b281b34071906eda6b0843d189082c4a1ba90e8a1a48806a1cb91cbe86ca06cd01bb00d980e36436317920d6107a0543d0f5682c48303d26b421dc20648a544d8e8cef433701a30a0fc4cf0687c9b1d5058a05e0d808a32162e871a0d5c8a9e0d6086b2466d0337c1ab406c24d41095b0a0506ca1c7505ca4643a1985368417294cde93f2185c85ca42f2026ec305433182a741bb12732376e14ac095b09bd0e56439621b281b34072e0725250e82f50baa84ef899683432343d19b40cdf036001ab914841bb0268c19b119bc8cda066f835680d848a422d0c1bb21cbc873046cb81b380dec06f22fc505c9431f231ed303a05dc189d08ee4643a2a180a8a0a6b05350327d0910860649db0c87454326d2831b0bea853b829ec14fe26ba42d118340c17040c89d0a33b90cf28cda033881b01323c3bd80fbc0fb747a72a010b31c376d1b34940612f4053413ad0cee433ca33680ce206c006af22a683362337919b40cdf06ad01b093ff41729185c89da430296e1853703098b73c2779365c33b90cf28cda033881b001abc058911480fb7866d014c8b45c16903ee421fcb43c18c8be042d1d3ca4321d4f9c854402a50279809e80f4e479d28a544d8e8cee433c219e519b40cdf033881b004aea0d5e09b701f894fa4865002948327d4d748a5f03d9212240b6c0c6a02e422d1c0c828e56436524038643219190a6405284d75040042e4a9e69199e0a77053d84db90fc495e8135d0591c0d8086c1466d019b80d04069613cea2538273e0fb744572115910f4043a020d03ce908188c0f13ca82238109e224c424485ce11e9c977c4b95230980b12236c02f48391d488204e0450b01b2814b624030f650996420029e54b3649e4d168e27942ecb0bff273b04e2134f169508010a3f4d8717920200219b00ce80691069581a600d4c06aa035801b0026768cdf06838343c1a7c06a9035e035f84eca07e2451f89da94dc826d7420089dac0b908d5e4338819e426b4040042e4a9ce4175496984254825582d2a5ce2122e11da0800a70603d929cac4ebc10320b92a2540ba2a99050c7c84cc42f0a43582e4a9c51080085c953a528a90171e8d5e4338819e44e96275005d522eed124c1725097405600266217a45a349d04200410010b9285c846af219c40cf2273e05d529ce5109e115a08800528123705c942f081788165422d20fb905c94643212e80ac004cc442b217a4168c8b7a02de019190a54224e44470a6782002321d4e1807e2538aa20e812ae04aa025403ce945a40a5603ee216d016548620031321940193e8a6b063509b0515c417251334968c05d521770177422d203ee216d05954172544a81745431f2133112ae90d64df4167302e428a400b680fb743ee21624452c07e252ba864fc79d410010b928401025c0265909988bbb05d5217a80bd2046902d122d190a14858c5152027b913ec05c84595235792ea42aba4dae8469025c09b7d4da6343e0b928996426622eec175485e90285213e84f7411d9122e8ad619b40cdf455d0cdf455b04de453596e6860f0190118ac176a161e21a41f6f264a02c48fb7851508b483d941001115c8456443ba25782d2058e83ee439590e5886ca06cd01b800e025e26111c9aae19dc8679466d019c40d80069c2bc51e98193f19cb4667161036570b6b15bd05ca4268a1349097c097b26e104004336216d83212190517ce4eb619dc8679466d019c40d800d5e2f330c8642e422e3d16ce47220a7819524cdc2696133889a38ffe4566cb1d43eed40960619503da1b280e0a0569455ba62b84772321d148e0524064b817291ef4a6710fed218650e32871a43650365c0e0a0e5606fd81ca80ad285684320a2adc0be2082b42170216d333c1a481a5458d2184c18663e169fe41ef50be70c7306c946cf21b281b3e0e47072b01c70a9c4144031cc23b9117651ba11dc8c8745af016c018ae8a8a0b948aa605538159918ae0e0f4a3986428f06899682af2365c703c315c0c84946a0a090a3f44d7264d46af219c40cf2992a161e160c45210bdb0ac30b0f2cc70b0f1323166386af229089f505c8829504e7515b6246e161e98d20d640d7e4c6506e043712371d0d940d9a06cf8391c1c6c07312f8306cc4bac134e8be885e0444a831fa0d9897582f6d1424272b0fff04e5a98904e7415a128288ac62005115a11dd05ca455302a9c567414c860d414a40c00195211d69df80a050b0f043d96cc877d213c44c3225ad1def093a12e9897d84bbe25f207732303c4b22077442e4a5a650860066c466da33790ce48cda03370337c19cc0cee06ad035ec0cec0d1f034501b081acc063e44d302ea917ae168442f7011404e7489511acc8ce60339169992ef8172511b616994219019b119bc8672466d0337c19cc067a033f035ec0d840d66063f218f94b6c2eaa2d328c8643362337919b40cdf034d035681af606c2063f296e831f41725190c84f40773221982d3284320336233790ce48cda066f833980cf4067e034d035681af606c206b30895018fc863e52db02ea90c4206465176019702e34321918be1355465301888188c0652043d0118848dc967113b604f404f303b990ee8893a12baa949519be2254433c034681acc8ce60339014a12a249619181e2594030d21c911b2e0de7052b04de82a48403530ca137a184c256b030c2391d0e4886ca06cb837ac1bce09d6454304de87732277c09380a3a12bca2a6c22a686e046e3a1b281b3e0e470398a50e92a801dd1184c256b4ae706b2112a1ead9291095a12cbc8e474365037ac4a5a8a8613ad05460806a5c6c4eb411d90b928c864f56a8b603d420cdf0e8101a641a6e06c205d5214a00d6086b142a1233680cdc0d7b0f6d031f90c8c9de8424a1ec99292a89510d608d66466d0339819dc0d170339012704a888a4b4a7b04005135221e808a8888e04e3888e4206494c10a8c06690806a39791b2e0dfb0395014a044d48a5f0775a31b8288c94b50d940dff4a51072e12872392d0d9c070202a7229780a5089aa09382522116c1eb682fb234582392285c503c12b026e45e14282c321d4a1c8c9f4392218181b2e0e1615d70c86435301aa80d800b3f4323218882c6427fc32048608643c297d27b423b9150c0a6a032d216e0244436e90dbc86ca06cd01c640e5c0e4a2f8308ee42a72144914ae40f619ae19020c8c8c5f17550a2b09af8f6f8294035f919be049c2775082b42228216836142bbe0e14a46c1c2d088602dc0124908425c360c6418fa11dc891e088b08ee471b21c711b340d9f03710367926c423b91cbe873146cd0367c0d980dc70415a1130244493010a8c05490806a91a50e5c8e5e472fa1cc5184c06ca06cb836681b3e180006f301bd80d980dc70270291e826d6276a0c348c874723a1c910d940d97036481b801bbe0deb0382038680e32072e06e50379c1c0e0e160733091d048fe248d46130926409c084ae04af04dac1056983244ed22a1c14dc19cb064fa15e10cb499cc45978abb84772321d150c0a5a052d8276909108c9f44bd812f80b7c0aca0b0905ca4643a26a846f0957d04df2327d095c095e0308816f8105685da42b20584923d026a846f089be422616dc8477222681136082b4244212b91b6c15140a9009bf4270226a9095c136b061317f583650365c0e489192201aa4624398226a90d9c1bca0e5c100d0c35054930cf04222e1b08ee4643a296814b60488464fa8bf10b7c2328042d1774847721729190e8a5a052d81221193ea2fc42df08ed011ac0cca42c222f98262c1729098204c20415a17690c12674e46a4321e11dc8c87429b029b8091086e046e3a1b281b3e0e47039885b9830c417b85d54235c49bc23b9190e8a860535029ac091086e046e3a1b281b3e06f90398828190c52327e0b94a3650bb50cb60c8d05ca431481818482486ca038c890500bb484b4055d01415179c8df743670e3e860f8605830b436e823942d9c2c1e171a1aac0d7a06338b46846381198480686ca036b038180e140e2a11f023fd84772321d0dc0072e11e728be02444321d16fe06d6037c838180e140e2a072383958088a05b911f188f4d15dea29c05032185945709bdc057f02be814340c9f442f239791b2e1b5245708c6a0635a344862b013f81576193e11e9a8eb518d6098702b202fa9144e8721436706fe85bf816e4088a15e20800a3c9190d0c8743970399c193e8c6a39a723c5432321180de64180426e41001190ca3b342de021f83798191a0b8c8d5a466d01ac00d801bd545d52305c323417f826e42f3c5d542f3ca12c235d17ec32190b7806464360233680cfc246e0b94a34442ed229ac18d4071a4b6a85129179823b90b948c8750d227b981c8e8724472521b281b2e0d9a038c839980e5805da462b0190118d40c9f429608c983168153a190e8c6b10d22391d1c9686ca036701cb81cce0702064fa29ac0a9c88ee45430295c199485be091104004336034780818896e139d08ee4723a1c910d940d9703700377c1bce048844d5029684dfc29682704379d1b2e072443492327091106110b09052909b908be123708ee438d238d91b2e0d9a06eb837ec0dc404c402442235c513c18a4320414982a1414a008c0087e12370b6702e322cdd176c19a80cd0327e16361db04e071d0c85032231cc60c235c27c411d9122c05b4029502939115c8ba0f6541729190e86040303171988d50e478308831a837b898591995050544a704dc831006548643a391d302c86ca031498c28222067312e1a84e04463229c84772321d14ae052c02442327d0b7c53a6193e86060314816e032d419882c2423b9190e8a57029601221193e892e024c018440b08885b159508ee4643a2dfc092206590b7305ca4723a1c910d940d97038c838ec0bb48604062b0454c11dc854e452b814b013fc048845e728bf115744e4222a611ca0b7c24de190e86e60397024dd0b7c327e0df2281e1bae0dfb02620510838121b381c9686920a5005b4123721af0dc10c4b0b25047646432191919748b6608ec8c8643432343d0d108cda066f819c40d800d370357035fc18fc863e43109c29848d054286432705939fc86443d8b065e0c8d1106190d08ee42d48315c08cc13380321239591cae8e5b43650365c1b3e06e0070f81be80e240dbf08a98239d11ae046c024422c6810568a570b4d8b36851f864086ab05a28c0e87fe8b3985c882bc8ad6832128598320c19b119b40d5a305306c0035722a6835821ac919b40cdf06ad01b080b908b8f4643216f09a7c19090b348e5746cb871284a79747856b8b07914b85ca84df2138113548a862fab05e615770a3f44e1066c466d033b90b4418180b7015e226dc55de0d649781466f968889b70172126dc1351171f04764643216b016b4171610f60b6b0ae1047908ed040042e4a1a691a6c8d37466d019b819be0d1e03460343c4472223d020626f8912dc891a2fca391e0b521f0b10bd01865448e4e1e0b548496199e225442a1258c8358416a02b4c5c08382c3679201c87020e32176a199e0542434d234dd19b40cdf03580343c1afc22532e8b088e08192125507b94c78abd85c982e4a70090bc231fa15ac2b7a417017260a8497310b910400467701a1808ac8428099916652ca105e809cd05ca4723a1c910d940d97038c838ec4394176a0b9284a904cd22edc26d412a010ee1366393421c6436ca36d90d940d9f038c81cb80e4c4e1e434c222942d50ff683130b2a90e912c282d503a981f2c0edf03c501ff82bd0164709b721b010d8286c2466d019b819be0cee06ab01ac81474134e11062391d1c9486ca06cd01c641bb6220910d88f2f830ca18693ed2874e1c8e8e4a4365036681b4e06e0038c81cb80dbc0e0e08a98859c0fd084004477217250b94a1e605d522ed80bb4856205672156810568847086d0103108e489570463826590910896b0226085e82e4a1729179e05da430201564374a0ace47a3a2af8158c1ead50b4220ad0bd20b86046502d19119e11ca42ce1fa20d945cf61c8e8e4a4365036680e3286ca2e7084a9132d05590302031590d4c21dc26e423b92fc2137d022c222bd39b212220d9286cc4365036681c8e0e5f270f21b0104904b090d94072e09c3a39291b340ddb0faa12ab838ca1b281c8e86920ab204b110930ace8ad005ca85db02f39129c6f160b543b7a147486520c329f690c3505ca4723a39290d940d9a036481c641c1c056942b4215640ab405da4563882b90ac83a980f940f96076f81ff81fec136e43602336819dc0c8750b381fa1393411530ca4086000c32902b0c350e47472521b281b3407190707154790918c878303112790b6217685872168830d2391d1c9491cf0365036683000072e039620e7843b040c889d018100c0c193e0c33087a115d0b0f273f21460b9505ca4364a3679388086ca06cf8391c1cac071c030ca19094288190611dc85ca4643a8495148c0a470292039fc1d740c9710a1884480b9486424320a83e91c1c8d9a0725018650c3485f02ea705ca438ca1c690e3886ca06cb8367c0df20705072b037ec0e540d9e02b4a15a10c828be6109503d7d4258082b42170216c288410881194140a0a0c18e6255684d244af810b8415c321d422e8719471b21b281b340e47072b0397c0c32861a4321219051956449e0b94a0e5436501cb84218872c472d236680d9c0e4a07079285832121905227620fa4b1f0619907b883950d9406e003970454c41dc06424320a5dc43fba83ea0b5420f741e905ca42b4a83782b441c651c6c9295247b20e5436501b800e5c11531073a39691cb691dd43670367c1c1e0dbf23a305ca506e0c8782e521c141cac056942b4219090c828bca05f305da83212190518ac062922ef05ca4643a31a818d646021ffe0b1b106081d381dae07c607f303fed169e0a3b09ad8315c0c848e56472d21b280d9c071907079395905ea3dd80fa020280fb520b5429001f000f948b4f416d05e905eb0508851fa0279057a3e1c0fe01fff1fed06194fbd861a9054211641d6e0ecb076f22d3c147e58ea4090a08d075301d481f2c0fee076f81e280ffc164702d405b5d0a3c16991e5f0400442fa049837601c1409a2856942b4210b89c9c1b251b3c86ca06cf81c709614321d169e207743a401d281d9c0eff07f50192440961647030ca1869147e207b43650815c2d323c9e0d92071908b8a4ef09cac100108eca066421a021ac086c0734039f03a784096136e436021b0519b4066e068b8347cff8c321d3ffc8e7f075d03bb80f90064a0b238812c147e205a0b4c878e830ca1869403205ca437601c140e4404d24268a50480ad085e402f9010b82022182a1c8e97153fc90431081908ee50162117008bc04840242823f81dbe8b4f051d8321d16fe1f0b030ca18692ca08e56472ba1b281b2e0719039701c481c5613870b2b81669195e16ea402e87c807f501ff9169e807e3e1606194b28239591cb486ca036701c64fe7c28ec3e160619451d859411cac86ca038c9fda847724db92bd01647036021b050d848d86466d019b819be067106770345c1a760d47068f81ac81a2c0d460ffb21218121c0ea645a7828ec3e1606194b28239590d940719039710408200211d93fbc886a043584548643a18650c348c1602ff0273c3dbc0e77439d21848181c06050bb08c9f8723a39290d940d9a038c838389cac28e8fecc38392af0186a08d2285a3fa4186609121fce47f722d3c3f8606194afb045c51cb486ce0707941384772321d3ec21f9545a787e65148e05240777019283f808e4a46cd01cb0ac9c18650c348c1602ff057d822e28e56472ba39690d940d97036701b241bf40e4603770383c3f3807be45b587ea40f1c93a33dd305ca4fbc83cd9134c06050810817691e9485f002f9013990a2204b61ebf05ca42ac01810d4b47c2c0c3296504b9f8e568643a3e580f141f67030ca18690bfc1f85471b236681cbe0c9f4303030380fd09c631e8f133d439721b2825841ef84fb881fa116d61f7907a3a30380c0a64fa0b929f270f56a110015ac04dc42b8a2eeca11c17253dcc983905e783d1d175484a9043d04dc830301810c9f4391d1c9486ca06cd01b8022a67cf2190e8c97064707d413df28e47472521b281b3406c9038c8376c09a284d242e52257c09604da22e761ef84fa5a7be522e6391e3e5809a60f9d83d1d3df288ee4723a392d0d9406ce037001c0809108a6f052b054e82d4194585a787c2c0c328c160309059411cac86ca038c81cb820361ef603cc21e65096c139a13561f220f8424d6cf8fc4c8424442dac0880058602b925640ba841cb90d940e473df305ca4f8422d3c3dec1f0b030ca30782ca08e56472ba1b281b2e0dee038c81be809f0165702ed22ed83d506f16227414e848e7980082d41eff82e4a12d82bda099644f702eec0a1085e917551c6303f427be51c948d9a07071412830886198797a2d3cb1d431a80c828e56472ba1cb10d940d9706cd01c641c8c0e4a09c3818692a6c182a26241722169e581a0b94872e472fa1b281b340e47071b044c830d4100108ec886a021b09b78643234d80d7c1e210a8505c9436021b0919b40cdf034301ac83d5a84cc44cd239dd12de50960952266a0b928c86432901884df2c1725190c86864344233680ce206b00360035fc0c8c8c7e431f218840c642eaa161c617e133484a9020021725133484cc4254025bc12dc7a6619bc0d0f03590266909527a5e0800894e025401411081888ce0423882b820021725133484cc4254012a4097204b80e048baa830909d682e4a70285d54307c5f541ba40df2096a0a0b0c864ee0a70383b8e1e824b9da1a190d108cda033881b001afe063e463f21888f27c100108ec85c94f1b22058116c08b7047b0101808f41e4e0f2ea336819d60698035801b001b1e0baa4e8382669099885ee025c82f6812de063e46bf2337c0cf00d3702a1277a109b00cbe45bd8112822a41725190c8686034d035ec09988542431f214a40bdc0baa43592337c0d8406300c8d05c94643278f919b4068606bd813310c7c8c7e42f7032e80c440baa432321ac919be1b0a0b9286aa035802ea93a0e04cc45ef017b82d1410010b928c864ef9a2a7c0aa4080f05cf877dd0c4405b40f06278800b8c8d5a43572336819be06c006bf01919197418fa08ec8c86432f019190d8086c1466d019b819dc068606a7835ec0d0a04cc4593218f9141c048a025e2272822a432193c0005c64f01818f90cb806464294058cc360435f919be0d3728710d5f4673034e8a1c411d9190c84940533057e42e3455e837d431f90d7c866e03541c178200211d90b929de44e83813313a0485ee0435021ac3b2418fa190c86464533814a42a14100108ec85c9464327058175484cc435821ac50d648cda03370337c1af60685068f81b080c7c8c7e43110191919740cb70318870f510d6043602028273c25e41725174c0ba7074f01db0173c70f60b928c864eae076c1174c0c37061d01730173c181d4e0b01af91334866e068301aa00b6874820800847642e4a7665102c045a045b820183b1e86be46bfa19b80ce20d06034f01aa00d10099a4ec801651164e85e205b30aae8200211d93b1a886a0435810083b1e8d7e466f9be086239754863f2311ce9c417253a9a1d84466d01a181af604cc431f217b8e8dc32190cd806b00360016d03af80c7e4eaf17c48200217250d7c8d7e46bfa19b819be06710354019e00d5c068802e32266909989d640206212e808500baa4623817881654983308a904004643220dc10740b2a43111106831f2317ce8dc32191e1c173b43432343d0d108cda066f819c40d8006ae06bf818f918fc86223a470400423b21725153e055207d70101017341d38435f235fd0cdc0671068301aa00d10099a44ad231280b2889170b250c86431f231f90c440c4a0e9502568133486864687a336819be06c003571d23864321a091a0c8cda033701b001ab60646432e016d02e341001164e8592420e011844ad416d00b928c86431f231f9188e062205d521ac10d648cda066f835680d8412e00b8d05c94e7aa1738173c1d024344273f90ce2062206bf8c7e82e4a1331381485ee2f2d0c86434321a2119b406710360035fc0c8c8c5f0c7d05c9464323ffc387a85f802fc817e817ec074c03b483c1c1f0e07d403f803fbd0ff20645051d0715519b4066c067581a600d541c620e69271bc0b123f2a088208961057096e025c03d590a683dae0c22332a08009c6f07e5272b8081888470e5c21524201a872e472fa1b281b3406f90382839380d980e360415a23280fbc855a056726ef52f0a1ba70a0b08ee4e460726839528489043d0122108a8853604470f568254021dc133489b64a1b8d0e8477271c114960a570bbb021e8136e84544346219b81a1c0d3606ad81331389872620dc0921d3923040042da021e80b9084544587010a022541b891b8e8d9a06cf838d8e32410010cf08679466f819c41a1e0d7e034e03578133484cc463f212a00818842a0214825b809700f5647b5a14d038e08a4b02a12299d16f405c6458f05a08bc79c6b85b3010f8161e175738c71c5448a9a1b811b8e86ca06cf8391c0e624e1e161e4e8613cc0f564294021e8136e868c4337033bc1a1c0d36022a213311394150a1a2e507e2f1e054e46ffa1c090d9406ce03970392c9c3c2728a1c41524201a872e472fa1b281b3406f9036601415119420ae10f411520d9286ca0723861a823b21725190c9c1604cd2133109501c24466d01a681ab40d7b0c0e818f918fc8baa431101ac919be06c20323232e80cb80542448d05c6820021725190c866c035501ac008188baa4215010a40c380c3a0b450d96105705b40b2505c9434321a2119b406710358035fc303a2eaa188e04a9063f262b84cd470182004359908188ce60ce5099a4266212a0097410320b9287c207c7050a50d348d37466d0337c0d600d0f06bf02ea937da133208ec8c8642d602d680fd285c64623862d8357417b831f411d90b928c8642d602d681fbc0fe702e322ea92fa6356a0b928fff2e97067808a905ca432d218b0825c16240c22185a3004172a185e8afa37a30cda06bd8c7b864321b001b1e0cbe0c8d08ee45bf82bad15dc84900b7306c242062337c66f419b867f414c832341001378817261ffe5d3e0aa0055203dc83e7c885416f09aac30984ebc29ac64fc17290e5c8e5f4365036680e140e2a071d0391c1c6c0c2f42f88176909680bce457d023b915d68aee42481b0082be018e06654172909686cfe0b9484f4052b06e6d0948094b03c081e100f121a8209bd08ee4643a6bb435fa1b9245af016c40fa40feb337b05ca4d9686ded154e055403ec8696108881b8843651b8185bf81c281c540e470575a60e519ac16e60e5c100d0c1ca39291b340e0e159d05ca4643a28e836c68c3b061f81db8191e1b340617a6c1836dc1b3c140f0b7f0465020ad0d9286ca038281c281c5405b90575a2be856746cf836a81b340c1ca40350e5c8e5f439821b281b3406ce06f301b300de419d233a908ee422e022ec140e850244b306d1d19ae0cd60806a18b90e5c86ca1c9d05ca4c1ca391d1c9486ca06cd01c641c1c1ac50bb506f94d4006fa837ca6c0d0d9408872db505ca4643a30ec187e281e1c8e872443650365c0d920de70bfb882b840f828e8d9545cc8b9dc684430728c2f42a302a6c19ac1b1f0806a1cb90d940705209b05ca4643a30ec187e1b060d848413511dc8b7f0382a1c190d940d97037001b981c56048842dc8235815d6844c02bf0937870b2365c0e0c413608881b0304638a07837ca68050d94377e190e8b7f032b05b982e52321d16fe0bfa05fd8326c0c9017ba43922365c1bce0e160715826fd15d684440b7308ee42e52321d16361ad245d7817f017f40bfb064d81da82f748e47439221b281b2e06c90370038681bce09bf444381110105684884563011305834172935248887022206a50358c8aa703ec865010e0a995c1c1d095b0a0b0a3a35830562159d06a60355016302d0c668c11dc9aa24723a1c911c9486ca06cb836680d9206e006ef838680e320de7037d038383558082b4244267bcce3c23b90b94845c045d8140912cc05da42d4015882b3415885f5460e5185e900d43972397d0e6086ca06cd01b381bcc0e360379193a82ed217c42b341f481fd6670e11dc8c874d4522d781d9c07d20c1b22a5ccd9423b934b01a63422e022ec0edc0a3a0d3e237991bce86ca06cb81cb80e48656209c089660d39a1b280df20e470503a30bd18b464fa0b948ddf038c81cb833a205da4806830bd306e939b03922365c0ac406fa02b322cac503c68d834a48a970c1ca391d0e4886ca06cb81b241bce1801105705ca42aa01f64311c97164b42870a8d24013810964082b4364a1b310d940d9a072381bc4cea41729190e8de646f3a1bd10d940d9706cd01b240e5c072406fb020ad307288ce0259040351876141608221a180d11866703072872449d28391d0d9406c903700377c1c34071903970399c201a19d842a299eb854b82a1c307297b60723a1c910d940d9706ef81c641bce67c20b948c87461d830fc341c8a970c1ca39291b340e0e209b19fc0cff21b281bbe1a010503a67511bce8dea46cb8367c0e0c070c33e50df64cea2366837a41be433e8281e0e488e4a46cb836680df40e160707067c8503c1c140e14141242cb05788ce8993784958125832740ac60b0908ee42e52321d137e84e04c1ba26a916dc0b6f064fa1221184c05be049581611321c0ac602ed2259c415c321d306e98de05b70c9f8c4089bf84b384e08443882b82e5226fd09c089aa44b3101d822204928643a11100b7018de193f08ee4643a667031dc60e611dc8c8745af016c40fd485580575a1c291c2c870c43650365c1b3e0ddf038c81c901bd4664611dc8c874cd186694334c8b5e02d8016c40fd485580233016a0cabc6680cd0c3f5d0b505bfa1fb685a832a9195e333b0a9b08a9a4878c1cc6641201a872e472fa1cc10d940d9a0367037981c8e0e360379064e8617c23b90b948c874c1ca5ed81c8e872447252392d0d940d9706cd01b380dc00ddf038c81cb81b940de70733038380e04054e4cb3826a8137e84de44438111012cc082b42442176911ac0a6f0563811c9193e8ace428082ba832d423b9190e8536053701221193e88c70222016e0249436e90dbc86ca06cd01cb81c94100d30730aeb42cca5c5070bc1729190e8c3b061f030fc1fb68558023302cd9140e8e2746cf86fc872fa366823a648ce23a6491608cc05a80a09240d4475c16a02b3428e8c9941729190e8611060f971982e52307c184c63d2137e84e04c90a26a909645fd231580f7a0743992d84dfa60bc30d43bdc0f98076107dba303c14ac0fbe0c78a15140fc20fbb0c8407dc82e5230b91c8e872443650365c0d920ddf06f581c641bce09bf4270226a912cc04b204ed21769130c20ae11dc85ca4495812580b088be6199505ca4643a454d2f1e06e046e32371d0d9406ce06cf837981c8e0732037901cc4185c9841064fa1848183c09aa02ed2259826f41f841f7618d90fb90e4743922392d0d940d97036701b800e5c0e660381061040a9c8c9f453786379088812222e2618b346cb81bc01bce5f7a08cc18d60c6198ca8477262cd31800d97061721b841b940e4b4c3781b3809108702315b0c87464fa61051ccc858906cb81c9030d4618839741cb864fc62d027c41729190e98b34332030781b2e178f02ed21be812cc5eae19be0d7e18fd0a6a09110c87438001c900a9c8664185d11ba0d110a6f0a9d0549066b019a41f7c18a646078fb784772321d310018964292029280ef00f7707bfa1ef930fc04de437a236681bec04660a050fb74643a1f301dee07e107dd988b85870617445741729154c055415dd0c9f439721cc10d9406ce06f30391c0de4187e026f25ca84d5423b9090c61b21ef407e102e52259830dc86ca072383eec201a8e5f46cd038d80bb48589060f8c2f82221703839703eec806c23b910dc0438048701d44137e900d48d50de687e7a303cc2b41b281c8e05890c35185d08ad08d608e5067943388357826cc2e3e2874391e0e4893a509bd05ca4643a30ec187e0751052b0256c140c86f9437d237d90d940d9706cd0377c1bb40724037a0267909bc96e913550b6e287306ec46ed21b281b2e0ddf06f3826a826f4303c162c186a162c055806079669845f88de82450476847721221112e60a2274a1c9208008476446f211b9109e5d060b68172211dc85ca436481b801bd60719024424dac0bb48536030809da82e4a3219186e061c18f705c845b3859a83234391d0e488e4a43650365c1b340dee037d01cb0140e8640463584f884772321d150c0536053701221193e8b6f230318000bb504b209c10719471b21b281b340e47072f8403430c437e80a34289e0964088709c109da444d082b82e4a1f500fb02eaa11dc8c8742a725c4c0a6c0c9f4244216e0189e196a0d9406f90a0b06ca06ef837ac09a813b211dc849e049f848884d509bf836ca1b690d9406ce039701c08bea4377c1bd65a36184c276a201a153a19b41ac213de27de2f5a35fa190c8b6602e4235690d5c8cda066f81b001afc063e463f2317c0c44191a11d4954b207b100d20810b77055f8b3f838ca1c710d940d9f2b0705ca4643a2fdc0bf830be0d9286cc46cf21b281b340d9f07238397c0e38406e19be06ae2aef0c5b0a0b16d40d93100d061305dbc61741950323418c02d0c32190d6086b2466d0337c1ab406c22f330cda066f81b000d5c05c845c7a2da8883418f90cd88cda1af7066c466d033b81ab44ce60e328e364365036681bfe06e208a9854e856b2356919b41a8a0b948c8745e3032ac31741ac119b40d5a2aef06ca1bdd16860bb50fff034301ad0132c84cc44ab0bee8493048885878fb786652287c262c28fc3214321d147e448611dc8c8746070327d14dc054e452d026e80910889b09d90b4a0fc50b0f1f8f0b0f0f2316d91c8f05ca43972397d0d940d9a0723838d8203a18660d989648201b0cef48260570831106548625095a85e305da8338819e49cfc5d182e4c1a180d68168c05f7099a85d522fb90d608cda0d69052609b51743155f05c94b51099a82f102ee84cd4122845542da832a41b280e32072e267b088f0819040042e4a1288b97c17250998899645dd895a8233059982788f268278877086afa339869d410010b9284a104cb077084479673861301624617c23b9190e886e021c83a680ea20e87464fa2c580ab0072e457721b2838541bd91b2e397a193e85da4acf0e5f8b340aee836506c986cd0e268309029b8185c854e4725a1b38381416242bc423b908b808ba076321d910ec29700481a941286cf873185b78492836501c649cdc11d1152c239a0b948c8745fb817f01fae8fcb4a0922c581c1c9578185f0705436501c640e5c100d273714360e49157f282906020ae50400445721090455c30b909d2137a185c8c0e193f05ca4955a1349097c4eba097c176a0e108d9f1bbd05104b690dba8257082b836501b24415c1b286f5c16282afe132d28270d971bf706ca0dd906ec43650dfa82002103110ce866c466d0cea820021725115c8cee4677a19e119b4066e066f819b00d4406b00352035dc1a1e0d7e056b05a912d660baa45f5813310974040c425516b182e4a2efcb1dc10010b928c8644ab820e817548beb0266217b818f48c4e432882da82b9417252d40968c2d3d16242d3308ae4b08899a82fb0baa8300014a44dbc108408441416278010020800843004cb210a022b41b250d9886ca06cd036e80dc4115311d504d409d5168a0b9306c00c8d099a45eb09968361136e8230091b8365071988d5100d82e422e3d26a21674023b232190b6c091a02460191911568cbb032f0112909cc898f2c8f08ef08ed040046ad2357919b406710336019e408188876115d05bc171f0578430d238591b2e1c922354395a10f6246e115c8456421e1575866d01b009b743098a91413c409e03c5e11dc892a0497854e88d905c882e52321d0c540628202b08ee4247012442a74321d0c84864148b8a18a00cc20e36464fa366872fc19b119bc8cda066f81a680d84578a0e320ddb27470c0f09bd13891c9504ec421609d682f10adf8b00058dd0ea2565e2c628e9a0a7a159384f784fc82a12336834d423b92b62881e0483058702c46131804752541022fa8e564365036dc46d4336833641c650e3486ca06cb836e80db808da11d50c874b03058490e3286ca072b019090c82862806350c9f898c12f2833c2337c687c19511ab6866e0d8906c049f32336808780cee0aba845683972397d0d940d9a072b038d8aabc15302bc28e9a03a895f7826924aad12fe4aaa0c8c91bb1ab515f3438ca1b281cac564e29d01593472b21b280e5c133d1d0f04b6052f81498129e099643432343d19b40cdf0360034dc26dc150a0b948c874acb853d022a686e043712371d0d940d9a06cf8391c1c6c073108bea2fdc0bf830ba1ffe0ffa03a701f180ff014f40ae3856c52b72454e190e8a9b0334019a8193e872e472fa1cc50d940d9a06cf836e80d980dc7279d06e246e3a36681b3e0e36299b0719495fa1b28957c4b489df423b911d488eb42360235c08c81329091105ca46dd236f90d9406ce036481bb8255684d244bf025fc9b84366871b428fc0a3c3cbe11dc8c87452301490a3741729190e8c3b0a7a0642862b864285150297c2a141001095004dc468da1a390ce20ce60340035281236841c0ae504f404f58f178376036789afc12d814be283e0e0a917327ab0c0e052d89bf82fb143b86cb8dbb836f2366872542dac2e4412d0282c1001111c040c43362336819dc4e7e11dc85ca4643a555116be05b10a4e22d281fdc955b0320a190922e2062a02ed22f980b14141342c0a4e90382c39690d9c0e0f28290cdf1a5d05ca4320a53e8321454ec28e8154f02d202d283f7418e80b480e8e03b215438475a23a9118c046c1057058a099ea15a1158c49162820915343702371d0d940d9f072381cc499ec5485169415371f2d11710c33152928290b7f055b018a80c848e56472ba1b281b2e0e1f0389038ac163405ba0b310e0e4707a36680d9c0e4a072d045c40b1418662a34870549e681b2829a006e00a5a94cb8477253e10824081e048302d281d4c93180a7404cf50b94872e4a8201b2808e88e560320a19090c540b2f02ed22f98567c17290e5c8e5e43650365c1cac06dc0320a190911b4862a063585da82c514e28249236ed1b2e372a1cac8e5b43650367c0d9206e006df8454c9e7423b908b808ba08e9063419950e47472521b281b34072e0396117d82e524b7c0ad28568455b02adc0bb485f1030ca391d1c9486ca06cd01b240e5c072c0415a45f416943b7e0b483a3a0b483f1a0e6245f611964c2222a64f560c3486194302104b84772276c13cc04f404f5813d80a980a9a054781528296884860487016901d1c858a0a09a4f3416943a9a11dc8c874a3c22d5c16bc0b5f02d8016c40e900ecb077f81f000fa007f007f5012041e4e8f3f43d5224e8292207e4458b0526c0b481faa0ab0141243832365c1b5c0e160389015d90b32841e088b0b0f021f04f9826dc145302c501690169407ea47f7251ed0b80146842230504d0e0a8e0f436501b381c340e5a08b88b0789fa050d09f3c11382c1423b9190e941d4292147282d20f7f83670e5a82d202d281efe8f96462b811980c848a07472ba365c37d41725190c88ab4677233bd19b4066e068f01a880d6006a4056b02b790ae08bbe030002ea90c8c896f060b8197827441725190c84490a1a022ad19de866e067f01a300d3c06a4036204f9d0b800b7b02940191912368600032a213710ae4859102f0142385f58baa83650e67862d065a829405428337068c86cb8399832d410011ab48d5e466d019c40cd806790455a115908780430081904764643214840a44150a09522eaa20941b2609502abe161e1fa2129c265a095010320a50087a136f08ee4a0aa11700b480b4a03b223b7d263023ae169450420b1413d90b950b1626f7140c190f0c8742d204f700fdc858a0a0204914246611dd0321244ec2240185a158c11d342b4236681c1e870e038c039281cbe06ce06df0396811d4913b082ba447830b41001111c13e8466d019b00818843205b584e85171c867943388d5e86ad02dac5c7410010d8086c2466d0337c19dc0cde0455a22b9111c4efe0b94858a09ea815a50ad08ab602b105da8382a383d0d9406ce036481b801b7c12db264707054707a1b280d9c072e072d117d864321a881a9606c002b5019190c1815ea0860043208191334098c13bb881a0e5a89901323869b854289d20e4785e785da83970392880dc3ffc1ad40d7e275f0fff035a035ec17de18f212bc176a1796176a0b9485824583a17d0209205da42ac8aee86cb8de783650e1a8955a4dac269410f809e022ba10f622ba2710392a0a5419520ab420ae0e0a8e0e4365036680e5c0e4a270f0569496f82adc415c15c1106c2abe089820ae0e0a8e0e4365036680e5c0e4a20810d9a1c1d0d9a1bb7061a4824861982e524aad09a4937a49b9817c8159c85e60bb5093f0221045882ac05698955a134926e60ace42c221088085820ae0b948562056301769096220ae190c86660667064682e522578095c05da4260082b8677219e519b4067103600357826a21722255684d244bf0257c415c2d3c99c41001115c8456420c8213c20641725190c85ce05cf0646864322dec0b6c191a0d9286cc46cf21b281b340d9f07238397c0e384102200020ae124e11aa190c86c00323216d00c4446e6236e164a0b14410219be0678035704cd82e443679201c4cd208ec848c115d06c9436621b281b340e56072f917d88c11303871b24b491b3406e222a706e0437121b281b340dba0366023ad119620ae0d941b82263008ea496da23580dc091310365039588bec36e91b7e86ca06cf81cb81cb645f6190c8d5a46ada33680cdc06c00352019190b6c15ba12be134a162c0ab7058d0321d16fe459225ee854c08a9a1b810dc48dc74365036681b3e0e47071b01cc482044b4825d212f14365036e808cc23ae0d92082b4465823ad1b7c86ce07078463c7cbc4b5d0d9406e0096da36f90d9c0e0f096f8f97832901970323417290ad085694563917e8477223a911d688d622550dba0382823a910b605681f2f08ee438ca38d90e3886ca06cd0367c1b7406e206cf023a911d6846404658122111ac20ae0b9486ec072392b5838ca1c710d940d9f06dd01bb01b3c08eb426921080415c18690c3292ab4269217900be4176a1b7406ec04752216813d613460960176a190c8fff049d04a65162c0f9a45b30470c237e85c846ada19b80d5006b602c921944301449cd251a8719471b21b281b340dba038281b880ad09153042d88ea82e5249fd0a981153437021b280e0a0e4702b4215a50c32861a42f882f1c2ed423b923a68d9a037102b180ad08e0f4367036f811d488eb446b10328643a48cc247a12260922818590c3284f404f581530151e11c608ee83e690c080606064fa4478249a86ca06dd01ba40df207050727023a911d685694317010841056896a06cda2819236286ce046b81be027c41b241056855a02b4a383d0d9c0dbe046508eb8723a39290d940d9a036481b800dbc0e0e24530719471b21c710d940d9a06cf836e80e0a06e206cf122983972397d0e6286ca06cd0367c1b74070503660371c0ad2882b48a991d48911217f8209211bf1f35121c42a60454d0c3486e043650e4782e52321d0c220c1f064fa176923fc86ca0364820ad2072055c02b4a1c191c1c8e0f46cb836680d9c0e16071d839281b7c061a4475a471808400f9a45e7219582bc41c141c8e0569430d215648e3c32190ccc0cce0667819190fb486c04360a33680cdc0d4f06ab0478d1cb68d9f06df823a911d688cf045f016810b842c9a0c8486414310031780b2485c2167f0e56472d2396d0d9406ce06cf81b241c1e0dbf2079042111d706de0707023a910b615a21c8e8e4a4365036680e32072e0396113b85bd864687cd213d01e6e893a05b3010f80b9091bc15bd0b6602e4215b92098356e19b41b020ce235fe0b2485c84354219b86adc1aa10a84866e1a6d0cdf0d5d08ee44650231c8ad42d1c22ec118e08d491548365072e85a501f691f2e858a08d02396d22c28d9f088c903388cca446411d48dba436501c640e5c45f622da119508b88454030b41c650e3886ca06cf836e81b3c456e156e15a60a981153437021b891b8e86ca06cd0367c1c8e0e360398841010b143e5e0c50196a193e8c4f0bb50ab60bb505ca4643a19090c82862803150446864fc335c16941f6a1c762f3a0d9406e022a705ca4321219050c54448a1c8e8e4a4365036680d9206e0036f020ad22a6455a0b328b36432b05ba872b2396d0d940d9f0364836fc22ac20ae0910882b437123668366423ad119605a40f9d08ee449d824f824441729190e86424320a447819560bc6064fa17690e5c8e5f45f301b281b34070503660169010568f9743e722adc567c44a4643c321d1c8e8e4a4365036680e32072e03961121830205da847721cb90e6286ca06cf836e81b8e443208c812220c82912603308c9f82e5219090c828c4f02f805da8321244781956327e0b9486424320a2f180c68176a11dc88d6042d816901f2e87ce42b421c151c1e86ca036701b801b7c0488423208eb864321aa80d800b3f42de064682e52321d161e0f9747cd22b1821b410f043088307c193e8606030d2391d1c9486ca06cd01c641c1c05da42ac8ace84772321d0c328e4747252392d0d940d9a036701b801c3406de0381011c9118e0488422601611126c05be02a7214b064fc1729190e885702360235810b410c3030ca391d1c9486ca06cd038681c5c0719071f838380b0890574567219880ab20bea0bb508ee4643a1844184c0c9f4303018691c8e8e4b436501b380dc00dfe0381012210a70052e0a9d05ca4397239791cbe873143650365c1b340d9f06dd01bb00e0a0e4706e70386c1c5e0e3606e3841f80c348c2f46658335c0a8c07da4848a2c3c1f2e8f9a456302b39183e05590bb50c2607a5a41fd119e046c042d01ec109a20a2b06330297c16940f1e42d1212d80d588a1646730d2f883488ee88290186519960669066b815180fb4906b447722dfc161e0f9747cd22b18159c8ae702c0a2c1909342dfa11dc90570475211c9168e08c70244224980898093745bb02e3d1ab48cda033e01aa80b408b3f4633046a85b3864685bf8215c11ac085b05bf058482e52307c0bb48bc707cba2b18567419b83524307c2ed41b286dd41729190e86040303101584772235c091212220c3490270c33061a4818861982392235c244420ad11d684210ad3041e041f823ad0ad28dbe43670e0f86df88ea84638488860f81729190e85da46038184464fc18440c0c327e14be04b609d105ca4643a18400c2405da46038c9f82e5218690c328605030805da8277101382e52321d0c3486194302830380bb48c1e193f0a5f025b09cb82e5212b812bc400e1b3e1c72190e8669066b0c9f82e52134909a284ae04af025ec097c05da4415a1c711b3e367a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20905 25000 == neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20905 25000 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116)) (b8 : f 8 = true) (b14 : f 14 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 29, 65, 72, 87, 97, 131, 136, 153, 181, 193, 207, 214, 232] := by
    by_contra hno
    have : (neg 8 ||| neg 14 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 29/2=14 by decide, show 29%2=1 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b14 b32 b36 b43 b48 b65 b68 b76 b90 b96 b103 b107 b116
