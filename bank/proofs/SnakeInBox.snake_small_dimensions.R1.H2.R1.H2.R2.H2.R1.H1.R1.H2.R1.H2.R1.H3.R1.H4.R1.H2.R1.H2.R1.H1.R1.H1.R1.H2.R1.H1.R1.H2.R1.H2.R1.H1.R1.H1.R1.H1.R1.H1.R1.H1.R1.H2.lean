import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48932092846103)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 88520954912905))))) (.fork (.fork (.fork (leaf 101715094446217) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331))))) (.fork (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128105521160329)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)) (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (leaf 55531042054213)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 1646665) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59929625468941) (leaf 121510062301325)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 122609573945543) (leaf 114912858267791)))) (.fork (.fork (leaf 122609573945487) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594038632592)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 134704470319301) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))))) (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (leaf 106390194929471083827036192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 128108608430249) (leaf 128108474212521)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 131407143362735)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66528306077785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306077753) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4342029) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227385) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358509) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4489649)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4440517)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4538831) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4538837) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b04fd8591c12761efb1a9485ebc6a622ca906e8879445a512ca986b9823cc2e660db30bcd82c6c41532d911f94ca10417fd2f29867a85a6410e216209d94c300410f21fb90b4c8f4a613b20b409694c9b441afd3529910487fa4659209f716e4834bc4aa20b890f6a89624682208b912b88322c2d160dd105e885ccc15661e511c7887fcc18560cc9069483244186a3751042a823bc108a168496e4c30042f121ed50522832643fca09f9167082d043e6a0c29067885fb4131132c9860085e243daa3b8906978291411320c9904fc8b384143e0b41058a830a43eca1e210f548a5242e660d7306e8895263ca236d106bf4a52610020b89059987fcc2c960d81066485cc419220bd105b985dcc3ee608b3055987acc2e960bf3051587b142c120c350b928251277130ce512c48d04411720c8b0b9987fcc53e12589840082e2419d616eb04f585ccc15660db306b98322c181609b306e882f441a7238f104508332451130c9106c04c22618020c6106b48fec42f5e24090b99835cc1ba20bd10f288224475a2084705238356c2db6095b0b2387bec44121fc105a0836842f9a0d7e9104cd3443da93c0986008204417c20b409204c30043fe60ceb1138834bc682229f104fb8204417c20b4104ad8356c108e3ad1044882f444aa2257094f8c2e2419ca257106e882f4411223ad104238291c1ab616db0b9d87bec71e224f185948332271e317890f6a87aa416a20c2904778211459c1277185ae85dac3ed60ab30f5985a2c1a3636709ab8c26a41991257185ae85dcc11e60ab306d985a2c163636718f9c822e412460cfd0f5e87f7244e30c010bf0830441682095b06ad8211c60e308f51038c247416993fb18600825e46a623ab1069785f8418220b4104ad8356c3fb6084718d88eb4253630a9106c04c6c62f120a510554823d4169936b1858e89ac62f3a0b929d58c2004171234111f9885ccc16661ff30bcd8b64416360db31058c23cc54613f3185ae835cc1916161b05e88248c3c861f790fee833f42e713531840082e2419d616eb04f585ccc15660db306b98302c13662a3186e882f4415221e9117f04b0c610020b5d0599833ac2f362d91048d82acc2d1608b90f9c8306414320d8106ac87f727ba30d6b0fb585ccc3d660ceb0bcd8346c68222d909f68cb7041b112ed1862e829a26da30c0d0be649b463fea17cc9d68c23d43e992ad18514830a265a30c010f6a82084144234d186fc85cd43df138d1864c821e251a309230f218350c4ca13f518b99835cc17a1375184008322c2d161733055982ccc2ee60d8106a8837424aa30ae505ff4e5462f360b1b16c84c5462f861e430fee4f9462e660ceb0bcd8b6424ca30b5d058985f0c3f8622518fee82e4c2dd6345185598216a48a30b890b34879a4199130518664881463fe60c0b050585ccc15660db30b0d85bac14b62d909ec8c350c17252d9185ae82c4c12461e4306a18c6463fba0bc305c94fa4610d21f9c9748c3274172536918b998322c11713a91855985dcc17a132918f508ac0245230b5d0fe5828ac6e2217330f598286419d60d1b0fee85f0c124537118fe5830ac2e660ab3067585a2c68220b389688cf78412353511861a822cc105539118ffa835fa522317330fe54c44650421fca9088c2e243fe6098b0664829e43d220cf904e8888463f163c11845982dca58230b9104e84d04616ba090316b04e0463daa08790bdc831142c713fe18490836025fc30cc904a8836024fc3306106754ef863daa0d950b544cf862ed609131ef0c2acc13352de18b118797475c2092d06a685ab4175a1fad0534829942e0a1ed09d70c7b342d9a0a689970c7b14138a17a305584b38671c21ed49a70c266c49c30ab30bb54e3862f2a09f89470c7dac1ab930e186ad82a1a41c317b10b104fd8616660d8097b0c262410c21e3b06ad8376a56c309eb19b0c36cc1365236184d882ec454012d618b8187f726ac317b105a0495862f12098906c482bc43d620c289f30c5bc418512e6185528cf04122526618b998586a74c30df105f68262264c3096104708360278c3175d0b1187cf41b060dc706ad8249a60c3173306b54818611660a4a9fd0c7a642d3237a18f9e82f6416813ba185ae825a42dda0c350fe5830ac14561733055987acc19d6099b068d87f7412261f7d04914ea8616ba0c4b067587f741afa177d04824d28619d60aeb1c50c5ccc11660d6b04b58fc863f3a0d5c9790c346c186a1eb305154ec86780217c69590c25ac664308b3057548c862d321e9918904b48614ba0a689a90c30042eba0c99054c8c486168221218f9e8f88615b616db0fe34d8861ab60dc69310c5d644b813a2185ae897042f8616fd049187c3412360ab305554e0863fba28218b99833aa60430d131010c27143d362fc1845985d2a6f830a7b0fdc49f061ab60a7a9de0c22cc3c352bc1855e8344a678308cb11e0c5ccc2d353dc186e38b7061ab61e3a9ae0c5d6c1bf525c18be18e706124609050b0d85ccc18953ec186ad85cea5d8309891b60c33c4185126c1916087ee275830d5b06e388b0265830bd90f9e48b062eba1e830b4187cf26983080105ae85a34151a3d41047e8360416ea1fdc9ba0c2d743fba1f7d04898284c11ca0c629ea0c2d74166609b30b99836cc1156161b04f582a34124608fd0b5e87f727483324104914a9062c3609229920c2d742d1a0a8d06ba823f43fb924418b6c87ee270830d5b04ad4a10616ba1603068187f727f03175b04ed858826f030b89040e82c4a7703098906c485bc41b620c289ec0c2d7412462e810b5e87f7411fa0a8d0bb6859343ee92e8185ae8323411fa17f49d40c2e241626099306c98332279030b890f5f8317c199124818b99822aa71031ed50b3285f943fca0def0fe7822fc11060819045c4ac06145a0c83064648c0617121fe7064b833226a030b3b066d825ea7203175d0f1d824ec1ab6175b06e38276c3e7a0df50b104a80616820c290fad8f00611b608ba9600c2acc18153401840082e2416661ff306c0858fc1991) (ReplayFast.packedGroup 6 0x2840946ac2e2416260c15050a830d25eab175d06e38789c3e7a0a0d06014cd56168a1e2491aacc5542cf53d5584bd821e25aab1ed5062288e524aab0c010ff083784168131558bad8581a42ab1fa30be24f9562fb21ef11df24d956100208b9059c82c8464ab0ce106c048956180217890b18878c43d120c569c2ac5d743c760b3b06ad8336c1b8e097b0f9e87b643f712b95866d82cec13112395856c87ee27b2b0b5d0fee82a0c19d6173306f54a6562eba0a7b06bd8356c2db60dc704c387cf415ea0b8c994ac21e454d20af89e4ac5e9c2db60aba9a4ac79fc11060a2e9c4ac32741991289594208d0443e5d209586ad8331a7e2b0b5d058985fac197a31149d8ac28343e792b15842885884195a0ccc9e8ac5d743e7a39651ff28371a722b0b030f0187f72622b08d30ba14845668223e1595b08fd625c2b283905c64d85640c2080a930ac7acc3ee609d0950ac5d742e7608bb15728356c11b60a7b0be3821e43f720a9919604ff961ab616d91be04df962d3a09d293f2cd3841ab93be584c4829947dca1e3a91f2c2a6410f13de5863582a725bcb1e1b0459829ac153939e586718584a53cb2bc10ba14c7962c3621e58b998c0927dcb0d5b05834bb9615b209b89b72c31c42d5126e58fe1825541a092ae5860085cec11760d5b046d829ec3eb630649c72c91441ab928e584198357261cb082305c98286c5ecb08b30fcd4dd96128a1ec493b2c227449b13b65841a891445aca092291b2c227419913d658b99837ca5acb26610ff94d59660c20d5c92b2c5bac3fb939658bae8d4843e7a087913e08371a5ccb0b1304c58312c2f360c7905c987f0c12093c65843c87ee43db235209232c2d6c14da175b05634c19671a20b409032c2d0413321f3c97d2c7b54188a0a4504574ee963daa1fe504f2835da474b0b1306b58b6962e66179b18924969617120b130f8e8227457b121a585ae87f7415060aeb0bf1822cc3cb616329952c2f5413aa1ea49e52c234c17252ca585be858ca694b1ed5056c85d543f72322506424829610020b5d0f0182c0c3fba0ceb04f585ccc1b660d7304d9827441ba21f411492c79841b01312584a182e4a424b179b042d85ccc15660d7306598f5641ba1322593e0827ea444b0d7304e84f0962f121ed50bb4822a41b11382585c4824a41611302585c482c4c3fe6179b1748833224f8b1ed518448d76411222d850b32822d42c6a0b351062827dc12d234c5047a8ab1410a217af19748fce2558b0c0105a08256c1ab6084710384d31613da3f050b4385d6c188e30709062c30043daa1fe506f285f941a5e169f050f82ffc11060d69047a85fb4670a0d5b04ad821ec13f6244505c0858341b1a16870bad87eec19f63d790bcc85be2488b0c0105a0828e410a20c850bd7823bc2e2a0c55062c88a44186933858b1182a1c124e2ae896c2ce1e4730a09f692c2cd3e417a13985860085e243daa0bed128285ebc10a20c51184282da41852173b045d8356c11b60a870fad8fc141681308594828bc147e0b160d1c824bc161802178905a08256c3eb60d5b046d878ec117635059f30826224a0b097911024e41611ea0d8c9482c30042f120a870f438356c19b6095b0b9d82cec5d820b409102c5e243daa3ff917bc87ca416d20a5106148fb043fb53ff9860085e243daa0cf5041087e4473f20b69061485cec1ab60a871f7c4e7e61b120b3b066d87a1c7df3391106c64bbe616660cb304d985ccc15660db30b0d8216c13d62d909a7cc248413a124f9840082ccc2f360d8116c88248479b12f79847a85fb47af2175b049d85a1c62f20d8c9ebccb0e42f112d7986b9823cc2e660db306758e54262f30c010bc4826241b1217a1045482d0414a2095b06ad87f6a78f31f8d06c487a1c48f30cdb059d4e1e612d22078943cc23b42e3a3fb8903ccdce46f713fb9858e8bee649b20d5c9bdccfce417a20d7305b985dcc2e6608b30559833ac3fd6099b109c4a6e616ba0b1306728b0c42e660c8b0fe58586c11721f39049187af419fa0d430bbc87f74186a16eb06198ada27e730bd11a988b2a26e733d590599832cc136617330559836cc2fd6161b0b4d8216c13d620a9109ccfca417fe2e3985ae82c4c2dca16ed06898234c157a17429e1cc23b44ab12c39841d8311c14a20aa905a64a0e62c1a0b40981cc35ac3ed617330f59833ac2f360d1b1db44af6619920b930505836cc14b52dd99930820026bb30d6916b48dfa444b129d9960085baa63b308010f10836043e82254904e849b663e820d809d6cc5f0c3f861fdd052182e4a79b309d1166cc2c6c1b6608f2926cc2e2416261ff30bcd89ac419913f598400859842ec20d8093acc7d343f1a2b59862385d6c2d0d23599b6082d027ab3080105b0829841b01255985c482c4c16660cb30b9982acc1ad60c0b042d85c741aba36b106644896611ea1f4d04238311c148e0d5b0bad85b6c12b6173b049d85a1c3df63b1904fb8d26417fe35990570834ba6b3308010f6a83114148a08ef0bd782d8414c20d810599826cc2e660db30b0d827ac508228d09a4cc200416c20a6106c0826cc1b6609eb05ff85b94508221189d8cc5e243daa17ed06c6894645a330b690bb4830a24a330c0104c4836242f423560908cc2c4c16660cb304d985ccc15660db30fe58586c10b609eb16c88248c2f5e08d304fc82e4c162a2fe98619830d26fd31ed50b11822d4166a08f50fa68311c148e175b0b6d85a1c1a4e1efb04fc85ebc65d209f70ff285fb455d30d830fc64cba610020b6105308360416660cb304d985ccc15660db305ff8586c10b609eb1db4ca1045b212b6985598216c17252369858e8f5a610660b9296b4c8ea475a1356984f8858342cd939698bad824ea52d30b130fb68a10412460d130489899a616a60bd305c94a9a619f632698bad859ea44d3178d103485f3258d30d5b0b234d1a61ad6173306758d0444ee13069855982fca40d330e10b234fea61ad61f6b1bd4c5ccc3d660ceb0bcd8346c5b2123a984238311c148e0d5b0bad85b6c12b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c4386758d10e2e663f149221c2a742e660c6a9421c35cc504225709021c7fd41b193f838b998be0e16663f589bc1c78b43f19278385ae87af4148608b9105685ccc19152d839341833226b070b5d112882c4a73070d091bba835726307080105e8837442d822c8c9b41c2e244d070b2905e84ea0e16ba30830fee85bf41ab22e0305c483324600609291c7a4c20e10020b8905ae87d74177a0dbd066c8584c2e021ea10550833245602171d0494858243dd9310384c4895843de20b409701c20041712176d0676832343f460bc106c087dd43fa20c3105a1837143e313003840082e241b020cc90b0c85c7418c63d1c95fec200417120b5d05898daf4142a347d153e8586c12360d1b1c4e85ccc15661eb3056e82ccc3fe60bcb064d85a2c1556086b04cd87dac11721f391bc082464177a0dbd06c0829643cb21ea115808b9f43fa60a3306aa8584c1aba0cc90b8e87bb25cfb20ad05aa82c74535a264c953ec2c4c12460c3312668de046f79347d840082c4c2c7e08811dde8248c186624cd1bdec22cc3f363ca49ddec2e242c36091b058d85ccc15660db30b3985a2c11e61f3906e885ea4100a17509b5ec2c4c66da16930f498374c3e26331d052682d0c10020b5d112e82ed42f6a1fb50bee8585c3f3e1e3f069f82cfc1a020881066e85abc60ba08b90f9c87fa45bba161b0f0d8246c1a360b1b0b99822cc15661eb306d985c2c1a16099b0515823cc3e320c350f8a82b1468020dd105a8822fc19b21f630b094b7762f121ed5058985c4c12460c4305e987f0c3cde08451fce82acc1616088b056582aac3e320cd9158082f7c10223c0904ad87d6c1ab608db0fed878ec11f608bb05d38d4d412a61f9505fc822442ca20bd1045487dcc2d121eb30f38828ac2d4a1f45061a48976162616431c4e8248c10662f9d045c8c1762d160ab31fcec5dcc42192f9d840082e2416ba0ce90fee833ac15d616eb04f5822742e6608b30559836cc191609cb0fe58782c181609b30f9c830d41992293506c08228415420c689c4ec200416ba161b048d85ccc15660ceb0b4587f7419d208b8998ecefb45a3a3fec9e8ec584c3dd92d1d85c482d743d7a08b9054585a2c11660ab30535830ac186a17290b9682a72643b17170f8b878b4119a1ff504238b1a42f99281d8bdd823ec2f320bf89ff6c200416ba3d2d06748b7b277db080105ae8340419ba3aed16f6c22e41516168b045982acc3fd61773061585d0c186a08f905e84ebb617122f6d061a85ca42ef217430ff58206c11660db305b9829cc17220bd097b6c28ac43ea1eb30fbc87dcc17a1336d840082c4c6c5a2ead18d682acc2d1616eb045c87ce411d235ad06808a1b412460cd3061a87f2c145617330f598306c3ee627cc9436c786c1a360b1b045987acc1b660c730515823cc186a0bd1054a85a54172135ad85ae8290c3fb939ad8569830d2535b39e50f764c6b616260c2b0669830d25d5b0b5d05898d4b4795a1f0f062782b7442593cad85ae8de047a5a20ad0b998322c615b1ebd045c482b616ba0b130bcd82e4c51aa0c2b0f5e82acc2d1608b89e96c2d747042324c9a96c2d7416260b9f0b1f83374425b0b9319268b8b62e66179a9b16c2c4c579a29cd05cf858fc3e3a0b930bcd87e6c2e6608b306b98322c2c360a1b0f9c8248c4f9b0823050283742579b080105ae82c4c19d21f0f0627822e45b4a0c8a94e6c2d746f0236cd1f66c590c3fb92ecd8f8e82e4a6d9b0b13067585bac2e660ab30fe58216c51aa31249a66cc3342ffd24cd850d82a2c3c36270c9866c2e242c26169b04cd8366c2e660ab30f5987fcc18360c2b048d87a2c750209230f9c8c53610460c051b7a4f93610020af30ba58cc324c9b0b891a46821a41ab9324d864587f2c2fd626f49626c30042f120d8904c485ec41b6216f104f88a8025f1b0c010bc48371c2f8e1fc706ad8236c2db61e3b045d82b6c1b1209890b78827c4551a0c289746c33c411a20a689346c300446c217889546c7ac41681328d8ff98e28410153c8d86a282192591b08a106c04d2361ad6176b0fb585ccc15661eb3060d85a2c1a36270d8f9c8248c180a08229986c27141b8a09c105584b4361ad6350d8b9982cca4a1b0c95061a4e4361ac232549486c5ccc1ae6210d84a682f427c1b164d0b464b83611661f329b06c5ccc4c1b1e6b0fce4e83611662a0d84b587e72641b0801066082c62781b080106b587dac2e661eb30b0587dcc18d209d1069089b626feb0c690b998582a77eb0a8b0b45822cc15660dcb06158d8d26beb08991772497d6186a291105994a7d62e6617eb0ba1487d610563ef5845987fac2e8536f58b94830d24deb0c350ba185de4117132f58b7689f943c253cf58b3c8321259eb08ab0b2687c3249eb0aa106c04e3d611e21608947ac264417a130f5843082d0241eb17330ff94fdd613e20b4097bace45416b93775927082fca4eeb1e0905848359411e133758f9887b1246eb0c291e4a8254a5aeb0ce30f094d5d617120b130fa98268c1b460c350b588d9d25ceb0d65133a4d9d61b520908933ac200417120b5d057487ba43e1e0c4f06648295412e20ca4943ac5ccc68013075860087b542eba0c45043c87ee43db216d910324ced62dea0b4091dac201c160e0d450fd24d6d618020c110bf082d02536b0c010f1d82cec70aa0d5b066d82bd412b6097b0f4382e3410f2160d04cc82d02496b3b1505c64e2d612b61f5b06ad8236c3c7608bb1a9a8e9824e6b0c010bae85bd415ea0b410f9e8278c7ca935358bc48b4643da939358b4882f42526b0c190b0c87a52426b1e650b8a830d25c6b175b0f9d4d8d63d2a0c34931ac225418693a3592208f192546b1fe5045f8220c3f9d3c359fac83742586b1ed5150a89f541b62176906c482cec70aa0cdb054c8f5524fab17890f6a8e754185209f10b6c858343ea20b6917b04e7562f121ed5150a8f1941852097b05b485bc457293ad59cb48581a55ab1e6705088239a45ab085705088355a59ab09870b6d835ea49ab0b3b0f444e3565042) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22550491824ec188616431f6985d6c3fd2083b067d8d96e2ca20bf8932dc5d74142222550f1d82cec1ab60cdb06638371c12f608790fdc82a643e7a1ffd0401825b24f370ae5047282d5c2dae0a11044c889546b373ad505124966e5086210c9ccdc30842ca1299b860085d7413d20de905f48255c191e1e8f0bc78593c1a9e1f81148d8fc6c682216eb055988eac181624509f8dc2d741626221b12288ed9418160a0b0559836cc2dd60a5b128dc590c12863190948dc7b543e6a16b50bb48d4d42e760d5b0fed823ec2ca20af8910dc2d7416263f6b0448881ac2e660d730b0d82f4412463f590b218250c196609b30559836cc10b609eb18c84d7ae17120b5d05898590c12861fdd05c982f0c1246091b068d82acc3d66086b0fb58227447860cc906ae835542c6617630f764fdae4ed6161b0b99881aa4ed717890f6a85c4c12460c430b218250c1b86265111048783c11f616fb04228356c19b6173b04fd8269c13760c85051a8335415aa0c2904a9836c4133a16a89035c200417120b330ff98fd6450862bab85e88caac1ba123ab9a088f6ae19d616eb04f585ccc15660db306b98302c13662eab840082e24422a3c3505e88caae726a099117f04f2ae149a0ded1f158220c665538ab86df8a2ae4f8a1e2d06bf482ae117e28950675884547ea1272b85e88ecae19d6173306b94ccae117e2c43144a4f4ae19920ad30434830d24a570b5d05ef8f20453b21fdc9095c2b0c13f13e2b840085e2416ba30631bc08c8cc161a08f51c998bfcc146e1e8f069f8220419ba1edd06b48c92c18c23c0904ad82d6c3eb60d5b0bad8236c2d760bbb045d8d4d449960bd106e8822443ca2298b061487b542de20c3f15fe831742c6a0a689265c2c4c1ae60b730bb987dcc11e61733045982acc3d660db30b8587fac2d16086b04cd828ac16361f39049185d0c19a60b53061a8301419b21f251e8e4c92e7d162f8b1a9a85cec11760d5b046d87b6c150e1f5b0be38e62a5f172f8d1626878ec12760b3b06ad85d6c19b6095b04ed87a1c73173ab3061f4a62e3daa179506d88982a7d171ed5045a832d42c6a0b3506218d82c10a20c511285830fa69170c010bc485c4c12b6173b06dd8269c16820c2904a9827c43ea22d209985c2c4c172617430bcd85ccc2fd5250b8bc4878b43fea0d8d05438356c2e7637f29b05ca82c187d260b8f4e85aa27417167d06b14a82e3c5a1ff506c682a1c2d0e0d5b0bad85cec1b760b7b067d8311c77e52ff386b48fdca6fe72c5313f9c317418513bf38bc4827e4159a1e790f4e830a418ba16f11cf9c2b4414d129f391d18363263e73ef30491487ce3fd20bf89f79c2e2416ba0b13046982ca449c60a9d0f5e829ac4ec608b89a79c586c12361733055982ccc4dc520f3848e85ab27ee72fb30b998322c3f9617eb0b0d8248c16ba2da31ee98dd4c2e861f9b0fae87af411660b39050d82e24629a3de49d39c30043daa1f350b5a8d4d42e7608bb06ad8236c11f61f5b1059481ce10a20b409fd9cfb046a692fb3859987fcc7eb228431e1a8f6cc17a123b385198f68a7b67080105c482ca4199209510bd4836042d8208b91759c5a2c156631ad1e994eace1802175d0f16836343f1a080d060687cf416820c7d04288838241670b41042882fe25e671ff51b99c78b41b19273385c48346c5bca1eb305158dbd27a670b890615859ac788525338b9482a7272670b1305cf8324c3d260d69146a87f2c43ea173317c1882b26467379317c98fe4c124635d3067689f0c16660cb30b9982acc3f960c0b042d8277c57a70b1312288234c7ba70b131ba982e4a6ba70c5f06b488d4c59a60a431fac8fb4e16ba0b3304d985ccc1b660c8b04f582ce419fa1fdc9669c2c4c5f0617330fe58dd4c1726085b0559832cc7eb1375385c482c4c18660c350b948f79246a70b5d058987af47ca617430bf58a54e2e660ceb0bcd8c6427ca70b1305a982d747c2a1fdd0fbe8fe0c2f56169b1e8e4b14e1802178904ad85cec1b760b411746830a27f273f830b0d4be4e3dc20bde9bc9c200416ba0b1312c985ed43f6a0cdd05ef8bd0c5601259385ae82c4c5086311304918a24c3eba32e3067e85ccc3e721ff30545822cc3fd617430649891445025289385ae8b68c64c61ebd045c8322c15161733045987fcc14d623e30b34879a448a23c8106768277a6227161b048d85ccc15660b330ff985a2c11721f3918c1859a43cd23c811db18ff8c7139281385898248c11a624e29ff1c586c12361733055982ccc2d160aab1d3148f8e17120b5d05898248c3d7a2783045c830cc2d160ab3054e830ac6de926e38b45822e463061f389971c2d741916161b1671c7ce419fa09229271c2c4c43ea32630ba18a354178617eb1bb1cb8b417252763845982a2a76c7080105ae8586c12361733055982ccc3fe6168b05558f2046caa1f390b7e835646f862b009d31cd95458c61f389931c2d743fba29f506754b18e10020b5d048c82ef465220d809831c2e241626081d19d14be8e7dea0b6a9bd1c5f1c5f1a08db045d8d4d267472da31ad148e8e6c420a869ed1cfa4417112da3846982c4a6b47242310d1879a448a224430ff94868e17120b5d05898b48c2e660c8b0fe5831ac1ad617eb0b0d8357412460a9d0ba1820cc2e521f5d0f5e82e4c186a0b390fcd8301411660a1b04114b48e17120b130bcd82e4c47860d5d05b587dac11d608b30f59836cc14d60d1b0b1582a741246172917f44908e17120b13060a8285414920d691de1830d26f870bc106c049f0e721a08009de1c2a74105608b3053548f0e17120b1305c98936410660a330b948bc84124521c3858989b0c2e6608d31da149b0e2f363ac385c482c4c1aba394305c98f50c604934c3840082d74162617b50fda833743e1a2f438655822cc3fd631149da1c2d742fd6169b14f248d0e3eea1f0c9ea1c21a42ea631ad1ef08344a72870b13041985f4c12462d1104894b90e190608830fdf4990e12ca0ae506cf4a90e3f520cc89921c35ac7f0634689e21cdbd41539) (ReplayFast.packedGroup 6 0xcdb04ad825ec76512c2f8fe1825542c65242f941782e22705f085b1ef34a0be13520da91e06837427f9f17ed053b4bf3e2fda09669be7c250c5b9e3bcf8b0d8346c2e661eb3044e8fb9a5b9f0b1304918590c76f60bc305c985e6c10b61733055985c6c2d3616eb1ba04cb3e17120b5d05898246c1a3631e5055987acc2ea6099b0fb58284c1aba0ce30fd485f0c15fa0b0491a7c2e2416260c6b06b58586c1aba09230469820cc153a0b930fc48993e741a1f9a9d27c37b419ed2a4f85ae82c4c19d6179b1ef38b6441726176b17d182f4c15660abd04cd8284a6f1f1fbf05f685fda771f17330f5987dac50f1238f840082e241922162906c087c843c11298f85c482c4c10661fa90fce4ba3e17120b1304918234c56ad2a8f8b99822ac2c360a8d0b468248c11fa0d751dbd4a23e10020b8918938b85c1ad60b6b0bb587dac2e6608b3055987acc3fe60c7305f987dcc19920bd106e8826a417220ac10f044983e162608d31507c200417122bf70b0d8246c2e660ab30b798936417e60aab0fc4824a4151a1e090b50823c257ef0b8905898248c69f6083305c985e6c3f3617330459831ac12d60a9d0fc487e724def0c010bc487904128216310f18824c41a620dc905e485f242d6e0bb70bc0821042d9209c91edb83574123a0b9d14bb87edc2dca0ded062b4e5de2d7a168c94bbceb5c18ae2e77189387d5a5cef1ed5163b85a2470ee36370fdb8265411ca16d6963bc7b543e6a16b51d2b4e1de2eba1e3b049d8356c2eb60cc706e387d1c3d5a1fbd0f9e827f43cd93db785ae835ac2ed61f6b0b9982acc3d660ceb0bcd8266c1a360923115b8290c656f39870fee48ade16ba0b1305c982f4c17863b7b055e8284c3f6d20b78bcd88f0a7e6f0b5d136185ccc2c36169b04918344c12260abd0fbe8edea6a6f08fd0546494de1626179b17328255417252137844c828927c6f17330ff9833226c6f31270fab8ab5c3f6e1ed50bae82b9411ca0b6505ab85b5c13ae0a45044c82894140e16070f038356c2eb608db05bd8371c2cf60c3b057d836e41bb20ad90f9e879e415f216f906618594275af16e50fdb4ab5e4e2e2897122b8955c2dda1fb69a6bc5ab411ea0b369c6bc2d741626357b0f8e8248c2c86094d05e88a54c1ae52b57841982e4c3f362125045987ea4541925578f6a8315c5cae0a451b4b8951c126d2e5785ab8966c79560b369d2bc7b54126a36e6992bc2f4444af0b89058982ca4129a2d06922bc2e243daa2f17049b89a5c1ad6176b0fb58c90c2e660ab30f5982d5c3fe60bf30fb9829141ba20bd11b4b82c241a1216291ab84da5e4cb60c56934bc35743f6e2a9785c489b0c438639430b99896941ae638978fd483742512f0b6d178b827b4126d3f178560836025e2f32471ca38d3ea4e2f2b170fb687eda562f2e1706b585dac3ed61733055987acc19d6179b04cd8346c52d21fb6970bc2e2416260d5d058e85c7449b2173306b98586c1ba209230fd4820cc651a0cc8900bc35ac2ed61f6b0b9982acc3d660ceb05558346c74813de7858988da41ab935e78b0d8346c2e661eb3058e8879e2e3a3ee78fb58bee25dcf0d5b05034db9e2e5a36c70fab8c49c18c222550f1d824ec16760d5b0bad8336c14760b7b04fd82c1c1b8e16070fa3825ec3d0e0b270b3c8ee9c78ce16230fdb82b9411ca0b6505ab85b5c13ae22c1051287a642f4a0dd904c14f19e2eba333b0fdb82d5c11ca0b6510fd87ee42dae09d70f4c837643e793ba78fdb8c0e4454e161b0b9982ccc3fe60ceb0bcd8596c4d863f59067682d5c126e22c1119d823d46bd60b369153c5d7412460b4314688370c166e0cd7064285a142da2332706fe87cf43dea1fbd04d64cc9e524e09370f7082d5c70aa091d0f7a85ab2524f08f51bc14c49e10020b891a988e09c5b22179b042d8296c2e660ab306d9835cc19660a0b15184e09e10020b890b0d82c6c2e660db3059987fcc41613bc785c48586c1a360b1b0b9987acc1b661ff30515823cc186a0bd1052a8bb1e3d220cc89b63c25e4417609371b238b51c548e1fb705728239416ca0b570b6b8275c11320a2505038581c1ab6175b0583824ec2f4a0ab9112a4b51e728e34fb12a3c33b43f6d394784008586c6af617330fb0879847ec13647933d8bbec149a2a47990387eda648f0b5d10c387d74408e09231cc3823f42f36248105464811e10021e1b048d82c6c11660ab306d9824ac155608f30b4682f443d821f749cc3c2c4c12460bc31e524861e10023f070b0d8246c163617330559836cc16660aab047985a34151a0dd105e887b0419420d809f83c2e24162609231a8385ccc1ae60c6b05e882ca45a0f08d3054e4d41e16ba0b13067585e6c3fba16bd052185a3417260aab061982acc7a6532078400833b473f6092310e1835ac2e660b331ffd8801e3ec229249ffdc200419d626c30bb587dac15661eb3055587dcc151a34c106508374273f70d1b0f5987dac438521fb912a8d40410f12efb859b87edc19da34fb0b0d8346c2e661eb30fb589b0a69f70b5d05898248c2c8609431dbd82f0c11fa0b9317168b3d276f70b5d058987f746b060ceb04198d5926af7080105c48586c1636173306d982ccc3fe608f315d5499ee66760b5716dd87edc11ca0b650b6b8275c11320a2505038781c1ab608db05bd82c1c18760afb0bd28594415b21e79057c4b6ee2eba1fb7047282d942dae09d7044c82894140e090706ad8336c160e0dc70b1385e9410ca1ffd0f9e8330c3dea09630f3e482ee6fb60b37047a8d0ec46760b571e558ccee15ca1fb6919dc5d74142222550f1d824ec16760d5b0bad8336c1b8e1f4704bd87a1c135a08790fdc82e342cfa08030f9e4d0ee57b62fdb05ab88b0414220dc716e0889525fb71e391e554df6e149a30db19ed8af6e4f361fb699edc976c44aa0c6105088966c16ad25db8f1d824ec1ab6175b06e3820ec19f622c10b2882d5c40d6259b0b998fd642c36092306218590c43e63ed2986dc7edc4f36265b05ab881ac4b36173306308fd642c36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7461900f8a652a8c30b89058982ca4193a302505c985ccc10b60d73055982f44ff430cb31eac57e861ad61f6b0b9987acc16661f731eac8da0af74317ff3ad09fa8416ba7da118f29ea84197a0922bed0c2e24141246411812536864c9e0b92bad0c333c193a3582b2d0c200416ba7d21067482ba42dd20b4f0f8082b7483434ca135505fa8643ca0d6aaf50c29ec2cf60d5b0bad8201c2c0e0b451d0f5ea861aba264f2ae05aa8617120b290b9483274113a3025198585ccc2f160cf8a650c2c4c3e2644a13250c5bb4199d44a185c482c4cc6425b2106ae82ca414660833061a87f2c145617330f59859cc18961f73048285d4413a15b2185b5822cc3f161feb105790c82c643172905c450c86113a1742be90d448416ba0b13059185c8c8a4155218b9982ccc7ab145218bff85bb4f0821e131eac8d4342d35512185ae9a7047ab20ae105b082ccc196616b304d98f0e42e660ab30f59836cc1ae6090b0bc582d2c3f960d6b0b0d85c6c18160d8b042d8352c13d679c126e0832f4a042089d35e05408616261f310f8a830d4af820b5306a182c643f8957c1858982e4c3f46165504a283712d78317191f8a87a44192a20af04e8830d43ff20a78b6e0c7c4c3f394dc184918227457a555c1858983574193a3d68bce0c5bb45082221eb4e0c2e24f082171d0b769dd04cc825a4132a0835cc16e61f730b99822cc3d6616f30b25833ac1a16174b0ff587c6c14563411040082e2416ba09290b9483274113a30250b049a904186a6e810b2a8255411e20a01065e85c6442221742bba0c2e24162669412d20995041ae61f73047985ccc3d660db3051582c6c12466d418b948bfa4604975418589820cc3f39654185c482f44988216290b045a50616660cb30b9982acc1ae61fcb0b0d8302c10b60bd104918264457a566418599919062e660d73134156906d0820b88b520c2d743e2a0c35064e8c0942caa094506e2832f43f454c41840082f44f3020c910f9083602f0830b891c129a10616523a9105f95c10610020d09058487c847e2d7f8191d982c4abf030b89058987ea42f3a7b80abc0de6041a1230690bb95ee06424a3ca4adc0c200417120c350fe5828ac2e661eb3059987dccf3020bd104d482544b3020d80a2c0c35a45dbd79818b1683742b3030801058982b042d22160905f982acc185639ad1e995ba0610021609061a87c842caa08f0a340c357411a624d8ad40c35cc771e1f72a540c26a412a23f170f0458a0616260b9306a188e9417216c818fe185d429903080105c482d742f6a1fb50bee82e7c1a0208810446822ac15561733055985dcc2ed60dd105e8835743f52470185948d002f603337f11ff948041ad60b6b0bb587dac2e6608b3055987acc16660b2b067582bcc17e60aab0fb98374417a27a01208087c3c5ee94101840082e24199233df04d48e60c3c121f65056085ac2f403080105c4829244bfe1f0111c75480610020b8906ae9d004149225ff0f8088e7ae8030b8905899c0043e1e09490f498bdd4741a0aeab800c2e2419921fa906e8835cc16e617730b99822cc156616f3167f48ffe3fe63dff8b99835cc18d6325692ffc2e243f1234ff06ae82ca417a20d7305b985dcc2e6608b3055985bcc3fe62cff85958f8fa69ff0b8906b585dac3ed61733055987acc2de60bf30fb982f442c52277499bfc200417120b5d1e9f82ba42dd21f0f048087c04657e0d6b05b585dac3ed61733045982acc3d6616f30ff98232c16560c9b0bcd8596c18e60bf3055587dcc1ba20bd11edf87e24116227749edfc2e2416260cc9173a87ea42f5208e30bfa822343cea0b9106a182e4c557f1e230b194cafe17120b1306ae85c7450f2173306b9837443f520cc904058ca34116608330519879cc149609050ba84f4fe17120b1311cf825243d2634a117ba4c4fe712e0d5c909fc2d4410453e3f8579824ac17e60aab161f4e8fe3fe6173306b9831ac421a0a9c961fc2004171233df0fc482274125238250f048359411e20a010b5087dd4111933df840082e2419920ba90684878243eca16b10500837042fea088c976fceb7c177e1f030bff4eb7e10020b890b168a37c19020a810f088245c4e562f74946fcfd7c3c6e1f030bdb4fd7e4ebe2f5f84c787c0c199d275f9bc088d7c18be1f0304ef48d7e10022b9f05ef87efc50820d030b01833ac13d635310b99836cc1ae609b306e882f4448be3f1504a88d17e726a0d80922fc94ac13223f14942fca1041a06160306758d4c44a561733044e8fc52573f1f03045f88e7e171220a517ba833ac2dd617330559835cc18d60d6b060582f44453e1fa906ae85db444ad229f927882e22793f1f130ba14b27e713e17bf0f8187ffa713f0b0d104f8fc7c17ed209f9b0f8fdba7e3f0b890fff85bb450822eaf067585bac13d617330559836cc1ae60df30605826cc1ba20bd111c78a90a6c3f08830fff4987e3c5a241e9d0fc7b54132a08990b124887e5b463f369e0fc3424704a0ba906644907e3fea381f847a82632503f1e2d0ffa85e32403f1ff50fbf4ffbe3c5a1f7e97f7c7f943e5d37ef860085e243daa0d110b888339c13ce0ae7052282264132a329494f7c31bc3daa0a45150a8226472de0879053d825ec1ab60cdb04ad82cec5b5d34ef84df82844125d38ef868b8284419cd30ef85ab82844126d3f6f8b97828442f7d376f8bae85c4c170617830fc18210c3ca60c3d051e8e2ac18fd396f860085d743e5e0bff0fcb827fc1bbe091f1a9a85cec11760d5b046d829ec3eb617c710d74e1be13120d890b78827c44d193faf84d382e9c2f4e0d5b046d85b6c3c761f5b055d8b6be1802178904c483624176209b111ac486be10f23fa10fdc4babe19d616eb0b9982acc1ad60c0b1c7248abe16ba0d7d16524b2be3dca0c349a57c32f416b924af86af8a49c3cbd28af8bd8836c4520920af864a87a4419f12f2f840082e2416ba16810f4087f4410621fdd04848f59419d5252f8f9d832ec2eb60cdb06fd87dec79e92e2f85bd827ec79e9262f8f1d82cec1ab6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b057982eac2d160d1b0fae82cb4172609230fe182af43d7a16bd0b9c87cb419b20a01065853526127675498bad87d1aaa9317330f59833ac2f360d1b195b5a5261916168b0b9982acc2f36176b048d97926ab820922b724c310c13f14e49858d836cc165208f305e85192616ba176b055982aac72ed4a4985ae8edec3fba09231330833aaf8930b131a3483574193a20b738e8991262e66083315205e12616ba0b1306ee82f741a460b230b9187c8c13260d9306cb87adc1b6e1f4f0b6f85cfc15fe0dff046e85b7411260a9324c494a2287133c110ba55f6263c761688aec4c7ea4f3016d89923c8e9829b13080105f985a2c16120d09045c87ce4138224f4a4c4dfa24bd1217ff0b098fe0c2d357e89857285ffabd1334cd0bff8584c2d36099b0b9982acc18361773048d9e604427e0922a944c7b54165e6bb106fb87f94f1120c61050882efc2ffe0ced2eb85e226d7e20b6d238493c246a6a08bb046d85f1c458217ff067682efa9e1317ff067682efcce132f8d116051c26a81217ff0f6a833b43eda0bbf16268be343c760b3b06ad8336c12b6097b0f439c424148a1faf05a1829fc524e0b7eb884c3004171208790fdc87fa410b26ef10b0f823942c26169b0f4d85ccc116608cb057985d2c138a0bc504ea878a415620aa50ba08f4a43d3d54098f6a85ad46a6a173b045d8a8542ffe0d5b046d87ebc14f61f5b0be3821e43f721fe937788587c2e2a08e510108584ad7e31ed534b8925c4bde216b51a9a85cec11762a1506ad8236c3f5e0a7b0fad85f1c10f21fb90ff49bbc42c3e17150bff8239460415ef1bb789c9c2dde30c011fd085d72ede30b890b4d87a6c13361733045982acc16661ff306258306c3fd617730bb58246c1aba09232bb8833241452089d0594829fc1bda080104e896ec412420bbf05bf83604524e1741148255dc617121fa904348208c13a2080104a687d042e860d8105bc82c843c095d71850985a6c3d36099b0b99822cc15660b33060d959c2d2e34a7124b8da9c42e660b33060d85ffc14261e9b04cd822cc156656718ff585dcc1236092321d88208ad4e3169b3938529c6a4e27271850985ffaa4e3169b0b9982cccb7620bbf116082fb46f457471840085c842fe96471860085e24458217ed06e385f1c3f8e0d5b046d85b6c3c7608bb056d8d4d41852098906c4833c46ac17bb1988183002b763200704005aec68b6216e50bff5cec619920c0b31d8c2accff4143b1840082f44f302210d06a88a6c42e8555b185c48e8fc199145b1a098982c42ffd59b191ff83322d3630b893358833243fe60c0b0b9982acc1ae60df3065982f44e0827980b358c2e24c5620d5d1cc187dac13521eb30fb99e602c5630b8905d487ea4af015cb186b585dac2e660ab3059582aac2fea0a8cbc58c5ccc11660d6b0b0d825aca163463106ae582c610020b890b768584c65ea169b04cd82e6c2e660ab306d982ccc3fe6098b06258306c1856091b0bf98ea041246086905d487ea410460c3506848242411820d810590878141af20c78a098c2e24fc631f892f18c28a48da16e319488830d29c63169d06d65d8c614ba0d6cab18c217412a5663185e98244a8c63754104915e8c611ea167ead18c30d42caa3024a518c2a64193237a0a918c220c167162318f168e07a84632b213aa05f0c61ad60b2d0b9987aaa98630c010bc4858c41a6234d6a218c7bcc11e1783185c482c4cbfa20d5d1f9b828cc2e5228411888830d2bfa30b1306b585dac3ed61733055987acc19d6099b068d8a10412260bd3049158f462dca0ce50f975f7461166096b1ed15b7463cd67540a6e8c7ee41bb209d91032597462f36085b0b9982acc1696094b1bb25c74616260b930bcd8216c2e660ab30b758d04465c627831ac159b46115a096ca368c2c4ccb42166506ea82f542dca0ce506b287d9484c20a9306e987c4c9ea20aed0b709a3443c060b033d805a34610020b5d393085c741aba2a0f0f8082b7413ba25fea7a8dc14413fe1fbf0fff8377c13da1fbf0f9785e243daa175d0b8985a0c3d060acf065f82ffc3f6e1f9706cf8247c3e7a0dc705e385f1c3f8e0d5b0bad8236c2db60a07054385d1c2e0e08bb05d382b6c185209531ada87d542fe21e6305ca9e14414ca089d0f3f823d42d3a0aad0fd68ffbc1b1978518600832e413b2601106925c1461bbe1fff3ff082db4113a09ff0bae85c4c159e0cbf05ff87edc3f2e1fbf0f978367c123e1e7f047a926443cc6096304a98269c174e0d5b046d82a1c3eb617c71ada892d2932369111ada9c244dd220d5b054397a46524e1f7eb748c30042f121ed50bae85c4c2e760b0706e38269c185209530faa85fc4172a0a6506ec827643e7a0b410fa187a6414e21e7d06928589c19b60906b848c7b542eba171304f19b4441ab60dc704d387cf412a61f430f4c82e543cfa0c27051385d6c11b6167b06338eca43d6a4010b688c3004150e174705c6858343f5a0b410538826b2d22317890f6a85d742e26095b05ad87d6c15b60d5b0bad8236c2db61747041385c1c11760ba70fe3830a412a61f550bf885a741b5a441104f187cf43e8664118f4c879f28823175d043282994104a0dd90f9e87d0c3cf96011853882d0280231f431bf25ff86e1c20c6105308333c1712178905ae82c4c2e265fa11eac8357416661f33059482274173a08330b99822cc1ae60deb0b0d879cc13a209230f2885d44197a0a830bfc825f4d5c21e1d04df825fc10fe09ed0f168a49c3fea206905e65ab862c4678e10fdf879fc3efe09ed0f168a49c3fea0a8706ad8591c114e0a230fe65e3862eba1e3d049e85a5c98c170e1840082e2416ba0b1339308357416520929044e820cc17a20d7305b985dcc11e61733045982acc1b6616f306258342c3fd60bf305f582c6c3c1209230478832f41506177d0f80828043e4217430b8c82c1442216e618bc485cec1b760a690614599862f121ed50b9d82c1c18521f5505325c98610025fa10f808d3fa84c30b5d3dd085b7413ba5460a630c5adc6edd) (ReplayFast.packedGroup 6 0x1fff05ff8247c3f6e1f970bae837c494f21fb10b44878ec12760d5b0bad85cec198e0dc704d38581c190e1f4725dc9dde4ecf20963048687cf2eef31ed50b899cde41a4a0d9505ca9a5e43dc60952b9bcc5d742e26417934bc82d0c18de0b9906cc82fd43e7a0dad048682674ac620d6cb4bcc2e242f120c29340c87aa460a141798bae8278c3e7a0b991893831baecf317132d3c835b410ba1e6304a9569e63dc609e33acc529e63daa09350f9a85ad416d217691a9a87cec624e357b0bad831bc12460dfb06e18250c2c86265105779bee44d1a0cd10bec87a12df7377b904b192c62ef735be926f455ee63c76093b06ad85d6c100e160719aa52ee6161a172d365c54ee62eb60b5ab1dccc49c9b7143b986ad85aec2d515db996f28f9447bc94db985c49cae419921ff3040585ccc1166087306b98322c2c361e73375c8248afd730b5d1d6c82c4add7308013cc082f4417220a010b6085d44140a1738b55cc231c2db60d06b95cc5cb4b97152b9860085e243e22321d068b572e699720b12b65cd9ce43dd94cb9a25c82dcc11660a6b1683512e6f3020bd104a882d4410020b13112b8234c18d62de50b998248c166679390b6083602ce731fab0435822cc15660a6b0bb98c95ae6731ed51a9a85da43e76732926ec85d6c3e1217d905ed82182ca731ff10bec82992f2730b13046982a747bca0a6b0b99822cc2e16179b05b982a2c172679810b9c82f0c12a20cd8bd1cc2e249db259590664940e42e5a4238b11cc2f0c1245423985ae8b68ce3a22de506aa8248c5d6630ad1271510e612b60ddb05a0827c410c1483985e185d8c2c65503985ae825745b4671d106aa8590ccfb2092305e191762cfb30b5d0b0d8246c713a1733055982f0c2cb6168b0b1982bf43e715dd9851e8a2ac18fd4dd986008a8042f1155d98fcb85bb412cd45d98fee8be746d220ceab4ecc300412b60cc705a0827c412d941d98fb6823b42fed5ed98f3f85bb415ed4ed985899da64586208b90b99828642c3632e3049182d0c1a86358306198f4b2f9b30c010f6a85d741a8209e905f485fa43ece095705478353c119e6b590b328a10caeb20a0f14dc9d56418ee17e5068755d6612f25b59063b823b4fcb15b5984049b562d6b34e59068785d945086655904049d564bab30a0f36acc5cb45fb6299abaacc2064ed3208b8b2acc31dc11da29b93f2c565663fe60a0b0b99836cc2c360a5b2e348248afcb334f312cd8c7cc17a14e59b32c9d96618ee16ed0567599661012425906f885c3c12ca52590fb682b3aa4b3312712cd9ada284b31713056782b9450861fb12fcc85a24cf32093b06ad85d6c134e160704928798c12a60dd316d19c742bf331ed50f9a8d4d4144a2ee70b9d59e6611f6312705e88283c11220c4311045ce6617121f8905149cda42cca0ae5067285d949d3175998bae85c4c1b8e09a70f9e8598c12a569998f6a824d46a6a1f3b045d85d6c11b6170706038f2329d333127254c5da661916168b0b9982acc19d6179b048d8b642953309ff0fdb8990c159e0ddf065f85fdc3ffe1ed5310c87e5c123e0c6f05ff8798c132a5a1904b187ec42f12175d0b89837c4963216890f1d8356c2e760cc706e38269c91d25f68a58cc30043daa175d0b5a8d4d42e761f3b045d832ec1ab6175b046d8336c3c7608fb0b8387d6c2f8e1f7b0f4487cf413c6086505328309413421fd905a0879e42f820af8ad0cc5e243daa17130faa8235446e962198fcb85e243daa175d3c0c8247c18de0bff04ca87ec4c0317819848f82ffcd0331ed50637826543f624de8b00cd6fa418523535057899da42d120d5b049d8371c2eb616073ef456fa62eba173b045d8356c11b60a070be39f7a61a4a0b9904f187cf29bd30c010f6a85d74d5d209351a9a85cec3e7608bb06ad85d6c11b60a070b8387d6c2f8e0d2505cc836643e7a0b410f78830e414c96ae986f8830042eba16890f1d824ec1ab6175b04ad8371cccc21607069282e641b321f3d061c82d0291d3175d0b898371c134e1f3d0b718254abed36661061487cf412a608033b1859da63c760a070b4482e943c496b698bc78f8ac141d7369b53482acc196609f305f982c2c1116168b0fa5834ac1556086b0b758226c133608b90f9c82e2416ba0b130f5e87f7415fa32e30b2c825642e661ff3046985ca475056a6986158246c10b6092329d4971a42e665068ae34c2d7416260c8b1971822e43d7a70690f89830cc10662f9d12715c1a6794a0b12a834c2e24da820b12a034c200416ba0ce905748313c2e720a8b0b45822cc15660a6b0bb98333c3eda3256a9d4c2c4c1a860c9517f482e4abb53080105ae9a6a419d20ae90f878313c2e7259a9b4a492f22d3530b133fe4820246f024ea920d4c324c3d2609df0572997229d5357c906f68599415ca1765137b8990c123e0acf065f87e5c13fe0ddf2a5485c74163a0d1d3e648b85aa9531fb12d1487efc1be273291a9a85a241276175b0f5d92ca417121789189388ffc18de0cc90f54830a4d65238d70f3f5aca618a2298aa594c28a49a5173298b9d822ec1ab608db0f1d87d6c78121e88a694c5e243daa16890f1d8356c2e760c290faa984a4dcc20c5d0fbf584a63ca27a2904919e6041ae61f730b9987acc2f361f6b2ae05e8a69c920b88ad14c2e24d05278290b99833acbb920d1b058d87acc1b661f6b0479835744d064ac905c45e0a61ad6161b36e45a0a63fe60c0b0b9982acc2c3616eb2ee45ff266f0267c92be482b9419ca17f6abe4df124ad9167c985898324c3d260b7706729972297930b13064585a2c2e660ab30bb591a02bb934dc936e4d6b241ab94dc986b58b8b48d9155c99a9a9eec2cb930b5d146a87f2c18560a2b0b9982acc3d660ceb105685a2c1a362ce30fee53b2684623240bb64c2eac3e5956c99a349cb241ab946c985ae91924656d5ac985898234c57ed4ac9aec483322e5930b1316d19c744c89224d8be64c200416ba0b1306b582dac2ed61f6b1a348f7442e6608b3055987acc2eca096517d185c2c3d56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x895126c85ccc1ae60cf3048582d2c2fd65c350bce83324181674150ba1908d6156639353c1a570d610020b1305c98d60c10b60d0105599e0d615620b1904a5825141789703585c492f54afaa17330b2589834128a08691a888f932afab0b890fe5830d410d20cc93ee88202a97ab0b130f89828ccdc6224d8a1eac2e243f121f1504ae97b5443ca080105c482ecc1ae6090b05a5824a416521fc505e88274485aa320caf6ac200417125cd50b9982ecc1ae60b4b049482ca4113a3f150fe282f4413a242d5868c8248413c15cd586758596c508216170fe7991143eee59851a9a8b134536a2c2f0f375435610020b8936ca87e24d72a0d010440837bc3e2a615506ae835ac2ed61f6b047585ccc15661eb306d9859cc2de60bf30fb9858ac186a302504aa85d4411e2798104e8958542c520908b0aad61542e6616f3181282e2416260a330be9830d411e2082b0615828ac11660ab30f59829ac3f660bf304cd87dcc3c2617a3112b824a417a2090904f05615617120b1305d9835cc1be61fcb061a828cc12520b29064e82f44172609e10fcd8242411664430b5cac2d7416261fdd0b7582acc10b60c9d3c1882e4adb2b0b8905ae82c4cad2a0def0fee833ac2dd62eaf0b9982acc3f960c0b042d8332410d2179d061a82b4c1725569584009e454c12a2eaf06ae8a1041ad61f6b0b0b8340411021fcf322285ccc3d6659851a0087dcccd6279810fbb82d446a6a1e6f3cc28b552c12b0b89058992c54f9ca0cc90ff98282c2e660db30fe58296c186a0a331e5252c5610020b8905ae85c54112a24d90b9990d1419920c0b36a282acc1a022564bc8ac2004171260153a0a83324c42a08952b0a893642f3a17331ac182ecce029561584008babc1aba28410bb58340411020ab30fd982782c42b080105ae94794f9ca0d01175787f72e82b08010ff98302c2e660ab305d985bac5082701586808220413c1601585c482c4c16c20a6132f2833246802080b050585ccc11660db306f987f2c1ad6169b0f7982a6c14b60d5d2d92830d4146648e505c959796a3ca0895287287f3c512a35830bce8babaa3cb0b133e72835741ad60b6b047585ccc11660db30b2585e6c1a16174b0b1582514186a7ca506aa8f64416317ce585c4821a42f3a0c350fe5830ac2e660ab3064d89364133648e586718368c3c2550e585c4827542e2a089535b2893641752173306f98242c12120b19046290c92d6cb1ed517578357450820d6b0bb585ccc1566170b05f9823645cca1e6f0baa82b645aaa0a7b06ad8201c160e23b506a282d8c2f4a32f50f3885b1412115665840082e2416ba0b1304c0833a415d216e90f748359c2ece0a57062782d3c12021f01056e827743fee0ccf0487966143e0608e504c79c094e78a4c2523129d2941aba0d6b05b5823ac2e6608b306d987fcc1896179b0b2d85d2c2c560cc93e5282754112a0b9322d297a9465e945a58f6a82c4c16c60bd304828583c2eaa0ad916aa89f0447695ea58f6a82f8c2c6609ed0fe187e3c2c1e1ff50baa82b645aaa0a7b14ca8356c13c623b4be52c2c4c186a09c506aa9ec92e94b0b89058990c9419921ff304058282c2e6608b306d9837cc16961fcb0b4d87bcc14b65b25061a8271414667b2586d182e4ab64b0b13044a82e4c11e217d33192d78941211432585c482c4c10d20ba90bce9b894172624d90fcd85ccc11660df30fe585a6c15360909061a8338cbc4b16c50f095b896112a0da3061a827145f82082aa312c2e2410ee09e11a9a82ecc3f661733055987fcc1896176b23a283322984b0b890fc487c54834209e10bd9822cc2e9609290f625c09618020b6d0b76821dcff8b353516268e2d49f8b0df1059d8336c12f61fb9043c827641bb2478505a05cf16b28a08771a9a967143e2a0b89049482ca43d8a438905e8597163d2220af110882f42b38b0b132b6285c549d8a08b30415825ac16d60c3511d9835729d8b0af30ba58cb82ad8b0b890f6a9b514199243450b998312c2f36165b23a282dac3ed608b30f59831cc3ee60bd13cc08794416a21fa90bd48583cc5021755056c8b55414f60d5b04fd88ed43d0a0b6306e1858ca8e8b0b8906ae87ea410d21e0505f68e984536a160ea1a2c2e241ae60d6b189f5b5163fe617330439835cc17a20b91068e88ffab28b0b893358978c419921ff3040585ccc11660df30f79823c41a11764585c4833ac2dd617330559835cc3f960c0b3cc0830d42f520cc8a122de104d3617c45840082e243c221e9705e88ecac50816445845f87c0c17bd784585c487c74113a35833822c5e74199150458b169fe12c08b2dd926c45011612d27784bfc2c35a451aa4bf91fc187f2aef0b16ed29c255e1645823e211ada51e161802175d04cc828843e7a3dc1064454e16bb0a16e514208c44451a95d8585ae85b9451aa3ba1061582acc13362bc0bcc2db62412f55985860085d742e7608bb06ad8236c14f61f5b0be39374410f14e8585ae833ac754225c10fee51a162eba08790fdc8eca43d320dd9109054a1611b6177ab142c59e4110942858f6a82d74188a0a4505378c544195d548586ad85d6c12b60dc70b3d88b047651488586f68de04d40a59051be788d3c2e660ceb0bcd96c14f60a16e504f68e93af60b2da32bfc56c1616ba0b132ee48786c12360d1b045982acc3d661f1b05558266c3ed6168d06ae950144d85590584f687efcf05268290b99833acbb92091b068d82acc3d660bf30fb5835742fee6bf906b28983ad40b171d058e97fe41a3a7c0514478de3af80b4805170b570162dca0912b602c5b941a254c058bf687efae80b0bed1d275501611ca2da305c985f4c142609bd0631520161ad61f6b0b9987acc1a362a4f049157fe616ba201706ae8aa3c49b157f985898fcdc60723b432fe88dd8ad7f33c1f05c452fe617120b132ed482db4dbf208c90f87906a2dbf340691bc09ce64e3f249f904ff82b9450864ed93f2c527e63eda09feb8fcdf364f47216650572833942eca096531dc829342fee0ddf1321832fc3efe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178f05dc8b354524d611d8599833acfc3b34112e0e5787656b2174cb70ec5bb4508216030681835742dd6358305598302cdf594a1d8bc485c4c3c2a09150557884dc13dd5c1d96ec92fe2d83b0b130599832cc2e660ab30b0d8216cc9d9581db00e82a741aba0a6b045982daac03b2443126c500763caa095512d28910c60494fed845f99fb2efdb1fdf1493830facfdb0b892098917b419920aef25f6c2d443caa0b1304ae82b4cabda5dedadc09e604181237f506b9557b67ab20a0912fa517b63fe60c0b0b9982acc1ae60cb31eac9e60417a26eed06a1822badddb080106a88360415220c6eb376c5b943c2546ed858987fcc1416173306d98586c14b664ecb176c2d4413a142ed8589835ac3ed617330f5985e6c1a3664eda5e682e4a89db0b893c2098ac4199168ed8f289b98291db676d06ad87e9c13a6095306d382e9c2eb608db05ed87d6c61e9676d86008256c1bb630f4adb6c5c4c150e168706ad85d6c134e436d84339f5b613a60952aeb6d59b43fe60c0b050585ccc15660db306b9835ac196616eb052d8a1047ab25b4d21a28da0c7bce55b106a1831baacdb626d3336c2e241626426d06ae9beb4172621250fd49c832c4db586d2136c35ac2ed61f6b0b9982acc3d660b3305f987dcc7ab2660cac36c2e241aba0c9d3e265c1b650820ceb175785ccc3f9659acafd6cd2bc7b296fadbcd682e229f5b0b8914208580c1a066b9538228babab75b0b8905899f3d47ab20b33065985ccc15661fcb06b58302c10b60d5d2cd682e4cf35b179d3906566b617120b13064e8f4aae35b08010f6a82d7413020ce9057485ba43dd217670ba78240415ba09dd2ae694f34995a48ad04c2831148e5a160f0f2a82d443c094cad8f6a8599413ca0be505878243c5cea1f1519ba522b616265b2d0f8987e14f79a0b8932e682a0c8e5a1f891aba8b9d45ae9472d85c4993d419915b2d8f6a82c4c17267bcd32e6908343f0a0a830630948b48f9a160f3516858cc186a1f630587904c42eaa0ad916aa9599414f6174506ad87a5416f609fb04bc823e42cf209d10f2882212d45b0b8906aa96c841991522d8bc487b5416260dc305e9830cc3f860aa5061a87e3c2c1e0b0f0baa82b64b30a2d552b32829ec2e8a0d5b04fd8b8bc3d0a097905688ab443d2947cd84aa82412f79b16e5054185b8489e94bcd86c287f0c124553cdbae693734199e0b890b729473412254dcdad6682c4aeb9b1f85049155736140645ccb2e6c5b84841945cdbb668333c171216e5048990734a39b0ce32a7a8b9d2839b0b130f8982f4c12460b850ba15db3616261f8504918250c17265acd85e997014199d4acd85c482d7416260b330f99832cc2e6608b30559822ac1ad617eb0b958302c10b60d5d046982e4c2f3a0cc9044e85d0c3eba16bd27a6dd1c43e19774d840082d742f6a1fb50f865ed365b4620b6ada6d48342cca17d5067285b943eca0d65218683574dc9a0a0304918586c12360b1b0b9982acc1b660b330ff982fcc11e60ccf045f99832bc9b1f1d13b25b936ac9a094f069f9c932ac9b1f2f2d2687da43d1e724cad26d71342ece16173926d04c42e5a0b8911ff9f136bf020cc8ae26c377c3f6e6c8d0586822fc10020c0105c487b5416ba41310667832fc1b3e091f324697e0419921ff306059b3d42e660ab32d40895641a3a0b1d0f15836ac2e3609ab3cc082f447e2a1e7f0596832f43ca208910548825e410c60d810bba87cb43c420d51059882bbc2eaa0ad906229ca346b6a0b4116aa833d42d323f810b3d5ca3616b61f5b0bad8236c1bf6177b31425b236c61a6f0d04c791604c91b0923170b8586c12360b1b11ff85ccc15660db3059982fcc11e6660cb786c200416ba730d170b88ffc4c1e1f01056e827744bfe7000b986c780c160644f4b186d320417bd430d85ae835ac2ed61f6b0b9982acc3d660b330ff982fcc15560beb0fb98346c12460cbd370687b74f1ea0a82b706c2d74cc1a09dd227a82a0acc1b080105c48da0cf3020bd1254083322e41b5e31066454836a01a7cf52106c200417120b5d057485ba43e021f853358978c419921ff30b99835ac657e23fea806c200416ba17dd0680822043f0a66b105c4937d41aba78411a00833242e66080b36a2835cc11660bd104b587e7411f24bd4a6fac35ac69fe2874aafac5e1411060922a2fac2c4c1016328d045985f4c14660ccb0552587d61802178d0fc68583467696ef5966a826e29deb1fdd0bb182e4aadeb4cf52d7a8baba8deb169b107a9c3d2b5eb4cf5067585bac2e660ab306f98302cd7f17cf58fc290912b9eb284104895b3d63f0a23fea67ac5e1468224bf8aa7ac7e24c9eb1f852f18513d63f0a7b00bc7ac200416ba17b50fda82232e1eb099b05cd82acc1b66176b0bf9935d2deeb08bb150a8236c2f8e22c0b3bac9f0cbae94775931791a14b30a0a7b1c208b6bae6eb1e5524ba54dd617123c351fac87ea45b055d7585168320c97f14d75b5fc83572eaeb1fb93778821e2caeb5bb13cc0515d617127975add889a0ab2eb5bb11ca38811a92eb0b5106825c5d6180238b527e28e98282eb1f4105c85f9d610020b8905ae82a043c2209110fee8ecac13a17a7586009435416da16ed0fb685f8c3fc6547504f38273c2fde09772cc29ff12a8eb0b1321ea984d4d96a6fb50b8a822541726179b0b99833cc12160b4b2e1a5bed6171279b50b9987fcc2c960ceb06648251450823e4d0b0b87f3cc88a1f770459966146a6a2c4d04158a6d4186a1e550f375e6d610020b8905ae82ecc1ae60cf305a587f2c18d60c35215a85ea4f30209d10fa082ac413c20dc50440825143fba0d4b0f5987baa856b0b1312d28b41ab96b160505aa5b2d617120b130f89973542e660d7306798242c16961fcb1ef29bcd4186a0d55066482d0ce2696f358400827542e2a533504a292cd4726a0cc1046082f12966b0ab1058c82f12a66b1e4b06a5822cc3d661e5b0f75858cc50821fc30b0b87f3cc88a1f770b578b0d43cdd713586059d0548469613585c49c0d42e2a) (ReplayFast.packedGroup 6 0x98b0625833acf69a08f3063c87f742cca0dd537919f08c3ded6f23840082e242f125fc3259e9f08cb2ea17c3131093a141a0a0a29059482fdc15ee16f7067b8360410b20b590f2882f443c5a1ff504f6823d42e820d77063083634deea0a8706148356c2fe2676cab11c2c4c124608d33fe15e88ef84609f6ad11c2d741ad655490fb55c88e16ba0add043b9088ea0467c2385c49f8c496796c23840082d74101261c3057485ba415ba0ccf23e185fe4bf8650239af382c7412467fc3a2e18cc2abf870b89259e87e24adba4d3d33e1c2ca4e5b947c38b079d70c2c360d1b1af38e7ec2e661eb3259e837542f361f6b2ae08e702eb870b1325e68234c661545c3858987c4c10662fa306ae5270e3fee0b3928e1c2b94199d61c386f69070e18020b890bc496d0cec860d110b8882b9c8e8672c3063092fe4fbfa38eeb961c7b542e5a7743052287e5cf60a617d05b28279c1bce09950fd88226415f20cfb057d85d6c11b6093b0b3d8781c3d1209b906d282892ee870ce72ed49fa0c171147438b329ec143f2d5b43860085e242c621e31049887d5cda8616653d8287edada8741430f44824ec2eb6160734a182d5cbe3a1fb6b4a1c7b543f6e617d0b6b82654426d4143863092fe44dee30ef32ce8c91aec870b890bc485c4cdb066703060e858743c9e093f067f85bfc175e087f3ec19910c18c24bf93efe8d3bac8876d0305c487b54967a1f89059483274adba4d3d05e8972f48106092f04df8291411ea09ff3d82985f416ca0c1f054f87ec42d5a17472a4287d1afb0716653d82827fadb070a8f042f8237c3dbe0aaf3f819260c2cca7b0506ef5260eda060b89334185f3cbb527e83a59e87e2416520c9d2b6e934f4b97966838f6a8291417124b3d0fc482ca4193a56dd269e82f4481060a5f3041827bc3f620899250e8281c2c0e0d5b0bad8371c2cf622c1043c5820ec2fa0ddea041db2f4b7617f0385c48318497f217cf05089f7f414bd6703860082e242eba5e03043a859d4820661033a818318414227dfd0bef5b40e6bce68dd04915d40e123a490305f787ec42d5a71031fd985d1a9207617d065f5c40e1b124d490b565840ec406082ea081c5994f60a0cbeaf01c30042eba75fd04f4837a42f1e0a0f35fe9c80c2cca7b0505675c80ed006080f3101d76a47eb20b33065985ccc15660d6b0b0d8216c12463de72ae092cf2d0071ed50522826e414f6167b04bd8356c2eb60cdb0b9d87aec1676353504c485e24d6523e60b5fec2e2418c24bf90407828441b1e7dfdbece92cf416524d3d05e85d7f62e5a7efcaafec30043c76093b06ad85d6c12b60b7b067d82d043cf20851057c5fbf610020b8905ae82474967a1f890514824a416520c9d0b9495b749a7a0bd104e88318412421e512e5e94af482fa617d31be8586c3c360d1b18f285ccc11661eb3396e82ccc2e16164b129b85d2c3e360a2b04aa83604186a0cc10f3282364128a1f5d10aa58df616ba0b1304919b204604a0b93198585ccc10b61ebd055e82d2c156617c50fe28252cb9b9617d84729ec1282fb4cbd373e82d94f6096e7daa3e8586c2e6672dd0599894dcb7620b590fdf92924e87a08bd06219b1f43e5e69bd048f5b1f62eba17130bc19b0f2a8fb08010bae82c4c2e26092306218370cd9020b93198587e6c10b608bd045982acc19960cb304a5915d41b021e45396e85d042c0a0a050fdf9d0f4d87a1f2f30de879c4134a0b6327ee8356c150e49bd34ded91c453dd49bd8ff78207cc8e22926b0ded3af41ab61e3b0543900f43d114ebd860085d7412b60ddb06e393f7416821f3d0ffe85ff410c152bd8f6a859943fca7b050f97572f67eb26cbdb60e9cb72997b0b13299e9bcf412466c81181282e4c2e661f9b0b6587f2c11661ee50be5972d418696f3d848d8346c63ca0ab30f599cb743d960a2b04aa8b2ba967b0b13046996072a67b0b890fc482ca4193a56dd389e934f61ae61f73047985ccc3d660db30bcd87dac16365e48b89ec2004162609d105e882484a7ba7a3d04918346c63ca1eb30be98a382f47b6c81181285ccc469d4a3d853d825ec1ab60cdb04ad85cec167655c8b61ec7e0c10865dd8ba1ec5d742e2608a3055185a8c2e5e086f3d188787c155a6ab91d0f500f6c8e21fb10ff78a49c103d4fdd860085d7412b60dc70f1382d043e7a22c10f0682f64180553dd85ae9977412466c8118128cc2c2e660abd0b4d8284acbbb0b5d0b0d8786c12361733045982acce5ba170b0f8d8266c4a6e0a13046c87d7418c556dd8b39879cc2e6608b306b58586c3f365e48b96ec200413a20bd1049085d42f9bb425d0400573763cca0944b66ec2004171278dd06c082ac42c522584bc6ec200414025c5cb46ec2e2416260b1d0b8e975747bce0b9306b587dac10660c330b9987accf8620b330ff98582c3ee6545d0664890bc18d209512e2e5757610020b890bcd8296c2e660db30439835cc1ad60a0b06ae8b85cccba0cc92a2e87ea411822c10b72ec586c1a3617330f598fb9accbb0d5d0b8e89364165a173304d58586c1566382f04915097613a2417506e85717610020d81262ec230415820bd0aa2ed5e742e66179b058e9c1741a361eb310f35c17616ba09231ef382dac5f4608b30b5e82af4ed91779d84198248aaf3b0b1d05ae836ac2fd61743055e85af43e59739d868e9ec12a73b25590b8e8f564511d7d9d8bb699674ed3a2d0d2dd85d67616ba251b0589596762eda0d1d100b9da72b33b0b5d0589835ac3ed617330f59833ac2f360d1b128d8248a9d3b0d0d05a05da7616ba0d5d058e85c74bff224d90b99822ac2fd6161b049185d0c7bce1f5d0b5e87e6c3e1a08b30b959d1c2893b0c01204e85d72b13b4bf90bb692b34cee9709dbf5c8248aa13b1e87123c9bc72813b0c7d051085e62be3b0ae53d825bc76515e0d88a78ec5bc49bb1771d85c48332414aa0c35044a8f792b63b0cb30b759f872963b0c010bae87e342f1a16f5057a82034181a3120a68ec2c4cb35a4fad05c9594761802175d04f4837a4109e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x504b858988ecc3daa0b13061a822542e2a5b25054e82e4c2d5e17d30522830fccdda1ff50f5185b14198a0c4304a682424154a09d1396e879c410b21e510bfc87ee414f6167b06ad85d6c16f6676d067d87d1c3cf216f51968836b2cd171ed5055a82cd417ca09e506f782c7c18020b130b899fe04186a0895054e82e4c1ba617d3061f99bb43fea1ea30b62833141886094d048482a94b6da09d10f3882164171a1e510b7a923b2f6170b8905149502c1aba091d0b9483274113a1fdf047a822fc1626590b0b9987f2c186a0a3326d05642e18020b1318129b4cc187e0a330be985a1c3c5a0c350bad820ac1856163b062387d1c11660ab30f8d8266ccdda1ea306318310c1b5a17450566820842ce1540b85c4835ac16d6176b047585ccc11660ab306d985bcc1316179b068587e2c3e360bf305f58266c2c560a833b7994fcc12520908b9f9c258c762953f38589823c4164a5af306f785c64b3e60c350b4a82e4c18c61f630f09567ce3daa0c550452879bc14f266ed0622882bc3d4616af2f508e8d2ede71ed505f2827941bde0b1f2d79c7c54b4616af385709e10417126cf5066458bce17121f890fc285cb43daa0b132439835ac16d6176b0fb5823ac2e6608b3055987acc1b66160b0b858232c1936179b05798372c17e60beb04cd87dcc2c567873335882b843f9e0a833e3982e4c49b20d55061a9c5cc17ca09e506f782c7c12e21f6331925c5ce1712567304d4825c413a20b1f3b3985d14cbc97673847c87a52ace70909063485ac416a217450b8a823145f4a1f5906529e9d4163d7c73858987c4c6aea66ed0671825c414aa687304845e1ce19ca16e505415a1ce4c6a16b0a439c2e241aba091d043487ea417520c3f2bd98339415c262b0abd9c2c4cdb66173306b987f2c18d60deb054185b94186a0ad3054e976ce129a09d0b6d9c7fccda665e4d126c85a1c3fbe0d530bad878b411ea0c470fa382a9cbd667eb38b72822fabd67175d2cd6820ac18560a2b045982acc3d660af305f987dcc121209d1059885ac411220dad0ba282b3414fa0d62aa59c7b543eee7e332f19826142d6a0d6905f682e243daa08bf044187f3c188a0a450f3785abc2e5a509d269983574da66173305d9835cc13c20bd121a29b3d45d8d6d33af269dfb29a670d6b0bb587dac2e660ab30f5987ecc3ee609e105e89e6043d220b511a005f8ce546a1ed4af19c35a4117e08830fe79d0cc17da4633b8ba9e8cefd262c4d0b06828343c760b3b14da8356c19b6087b04bd858e43f71743385c48d4d42e7608bb150a966143f0a0d5b046d85abc163e0a7b0fad85f1c10f21fb9183a9bbc43cde0def062a884d43f960c2b051585ccc15661eb30fd987dcc13c2798105e882d448e0165d38586991128ba7171d126c5e74e18027a1304bd8336c167676d2a8e9c30041b8e1fc706ad85b6c3c760adb3b69c3624131217b11fba51b4e16260d55176656b4e17120cc9146887954186a0a9516f250b4e3eda739cbe69c7fd4a1a60d8cb669c300412b60cc71ab482d02c9a71e3b104a859b2f1a71ef1057893762d1a70d1d1be75234e77820922b869c5bc42cd950d38bc482a1c3d0e0d5b066d85cec16763504bba9c7fccaea70ceb0bcd8596c6bd57b5385c48322c113a3e36a5a9c30043c760b3b06ad8336c12b61e87170a5b54ee4a61ed4a6a9c5e2413b61f4729299294a8aa70c010bc487b5412b6173b06dd8331c2d4e0b410614831745d1a0d6d0b6a87d541bc566538f6a85f941b2a359b06c45a94e12b64852a529d894c2eb972538ff299c22a4a70aa906d65894e18fa087d0b105f14e2f120b5b0fad85d6c11b60bbb045d8bb441851785386008256c9d3a5f92a429c30042f120b4104f882a241b6237f2afc9c30042f12175d04ad8376c2e760cc706e382d0418521f3d04688317410c21ffd06b65f64e13e24f1caec9c334410c16d938bae85c4c932609cd042e8bd8412a61ffd33688274a932717130b36835b4115a0ae33eb65fa4e8526353517c68b1343c76093b059d8356c2eb60cdb04ad87eec12f61e873d099624a8527173b045d8a8541ab608db0bdd829ec150e1f5b0be39624e10f21fb905c69bbc415ea16f50fcc5024ec5c60b6d057685bb411da54130bae85c4ce9c65de3209887ffcaa261e3d049e82e0c2ca61e530b4b85adc187a6c7d06df5544e1bbe09ff0fcb87edc18de0acf065f879fc3efe1fbf0f16823d43fea5613116095e1453e55613bc098987acc270dc706bd9e84e1802175d0fdc928c410f172138599832cc2e660ab30fe58586c1816085b15e98248aa82751e30f975904e10e60d733e6e5e04e150e168706ad85d6c2e760c4705c482c4c123a67e3066487fcc2e6608d31ef259f8e2f121ea9061483144d7c70c43056652f8e16660cb30b9982acc3f960c0b3b8e5778e71ae3d5926f1c2ccc196609b30b9982acc1b66161b042d827ace3c7759d04915478ec23a0ce52d8e970742e660ab304d987f2c2c360c0b042d836cc124609eb3ace8af4ae5c71fcb1bd4828aac5c763632cce8250c1aba089d372e8ba3ae9c72ef91eac8c49ac9c761c30b3b5138e91c6168f31b19870c11ed48e3a07185d9cc6c661c304b35038e10021ed505ae96d8c148a4763067482ba493854763b1b19870cbd455b63b6119c88cdd4608bd21b198d8ea73a7c22a1b1c5d742eee0bf704fb82bdcbd461e39333183184910a65a3067b8d6d4af0a095b056d8356c2db60a870fe387cf42dee080d31185998e3daa17f73d82985f416ca166504bb835dc132a089932d1833dcda06080105c482c4c967a1f892b6e934f4193a0b29396e82f4413a217f9360e90bb412420d5d06c094f742e820b630be98c79412460c4306e193f741ab60a7b047d91a142df222c10f3c94a142f8d65a3b68182e24967a1f892b6e934f4193a0b29396e82f44d83a5bb0af51d880c14ed6ea3b55196a8c2e660b332111829dc7eb25da8ad51c586cac456aa3b9519088c2eed72a385ae9688c1aba50233d119588c2c360b1b0b99836cc1666) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48e2b1bdc7dac3d661f733015575ee2e5a1f8505ae82c4c8cf60d131bc0835a4cc560c93146a87f2c10565e7b0515505ee17a61f7d1ac1579ee2e6608b30f59833ac3e360d1b2415519ee13360ab30615835a451aa37813315549ee2e660db306f9835ac14164d74b63ddd1ec16b94c7b8b6c82182e8f71fdd0fba823f43e19447b8589835742ea617d305c9521ee16ba0b1306d182e8c9de9407b9d1a8b35417195fbb840082e243fa2083104848215acf770bed0508996ec947a2d54b5ddc200419821f41067c54eee2e260da721b650eee2c8e1e4706ad85d6c3c761f3b1a9a82622cb776d5311608ec846a6959bb861e9b1f2d3772f75142087efae3770b1305c985f4c106609230bea8244c2d36173322e955aee1496096b050d8a63c3c0a0822b55dc30042eba0bb5043a831d414ea16750b9e8285c186e168f0f9f858f42c5a1f85065f837b41ad21ed5399d8280c11061f03041785f7c3fca0b8d054387a1c8e770d5b066d85cec16764b3b9a9a9f66ae677703b05269c4ecdc7635350b9d8356c150e0a3f1b9985f7c19da645b20e1564ee2cda096d049985972e2771ed50b3287f94820642d306769366adc77663b067685f7c84760a3eb31dd98ac83860b651fd485c7c1aba0df105ce9934c1311423b8bc48dccc3c5a16870f439434c2eb60cdb062382cec1b123c25065485d32e0771ed5041f9378c1a3a5d9b382d828fc2fbe1e390ff29fd6cdbb60d5b0b9d9f66c1276175b0fa39f76c1b6220f2beedc5e244fe6785ab6edc2e243c7617473ecd826241b123a610f9d879c43f62171f0bad82fbc16ca0ac70f5387c74c0b60dd30b2a87d8c1bc60a6d05ce82474113a0aad0f518584c2d36099b0b9982acc3fe6160b0b858232c2cb60c2b048d833243d4a4839396592f3412a21f58bfadc7b54126a35350bb485cec3e7608bb06ad85d6c11b617470f6385c1c158e1ea706039c96c10ba091d0f8e822742d5a0aad0b8487ec43d46096d05f78351416c60de304728584c2f4a169b04cd8216415b217330559825bc1236401d14688b992e4b717130f2e859b414da0df10b848378c2d5a179306ce5516eb76238d6b22dcc49c88b72ef92dd85e16e2f12173b06639c34c1851705b84179416e7eb24bf8b02dc2d7416260b931b6685e6c3f36173304598586c199609230b2187f7419fa1f7d0f52829544b49439b848e8274afb373b810bc45766e19da5ecab6cdc233cbab14d9bb64d82b94c335559b85c487924c0560d73047985ccc1b661e6b058d918c2c3370b89274d83124c0562cd93d4d53a6e17127c9b04249ea6c5b462de4bd4dc2d741626092316d18f794bb7217333a0d975aaf9374bf939098fd62d93717890f6a85d742e2616230497834bc16ae172f0be7820bc101e0ce704738355c14ee0c2f0517823d49836166505b2823941b9e09cf06f887ec4e65235350b44878ec12760d3b06ad85d6c11b60b0706638371c134e1ebb0fa387fec110e421b04a9823543dc67c1b0532829743c660c2906ca9aca43d3a0db506d68591412c61fd90f9e5086e3cc64e30be0dc7b8c1ada1ff50b175306e5b46701aba0dc5e6c157a6f6b05c95106e3daa3a7305b4836649bb1481b8fc49d502e0370b8905ae82c4cfad616cf2eb587d74157a1ebd2ef58248c2c36091b13998b7942e660ab30fc48266c604a1fd30b09577ae10020b890f6a82c4c8ed66f6b05c985e6c3f36085b0b99822cc15660b4b0fe5831ac2d363de5054d832cc44ae0a290b94824a473ca0bd104e8830d43f8a0b25062a831841242085504e787b3c1b0217e50fd8826542e827d93399487a246a6a1e3b2bdc8356c3cc6348ab7b5c2c4c18660bd31e998f7842c25476b8589835cc2ee61733055985e6c13360b9305e98584afad72d7932b5575ae2e863263198587fac178648d2b2b5c2004171272e3177c8c49cbb721f890b9482ca4186a09d10490836041982626b0b0d8786c2e6608b304c58c0943f160955053c882bac4d70923146894ea4e5ba1f9b0459879cae8d70b8905898220c512a0d030b018304c11ce1e2f06ab833ac15d616eb0b99822cc15660d730635837ac3ce60c0b042d8b68c1726095d36d58f4cc153a095506aa99f0adb570b89044e833248da665ab8f11886928b570b7104a8831a2b357172d3d958280c1106289506818580c3e06092f05ab85f3c105e080f06738239c3c5e0d57067585bac5d5e0c2f0b9982acc3f960d6b06058216cfd964d1d0517859942dca0b650472858bc14ee3fcf06e78273c1be2261f0fd887a1ce6520cdb1a9a82cec2d117b2b85898de04cc5616e505728239411ce0d57053b97b2cc3864d2b981c83574469e1733067585e6c5b221e1b048d822cc15661f1b04cd9f8ae11a65e2b858982e4c2fa60a130f218318acc570b5d0589990ac1aba39432a1585ccc2c36169b04918244c1a260b530fbe82af49491542bb41582c4ac8570b1306b597f442e66682b8bcd8f29290570923055e8dd02a05742850491580ae10020b890f088244413a16fcb8fe5858ac2e660db3047589b0a8f970b8906648d0041416173306d9835ac14b63de6a1e5c7f5448a21e1336e5c8f043fe54dcb86008362478f21e3b059d833d41ab60cdb04ad87a1c16820c0d0bc65072e15ca5230bf65de1141ab95ecb86169a34add97175d06fe827f414c956cb860088c842eb946cb8bf6942741b124b1d1d60878eae5970b89061a87c54112a0cc9126c831a2d9970a2d3c659c84ccee954cb852a884d2c9970a35057c5132e150e261ebc65c28b4a196589cb465c7ec41b123ad504925432e145a2ef933ba5032e18be1ebf204957d2e68220ce52b7a827ac66c22dd8b3a5c2b4418ba6e60bda5c5bb4117d5b4baa598202412d209ed317987e142e5a7eb3357987f3c17120b133d858d0041992173304058282c1ae60cf306f98272c3f960c6b06b5837ac2d3608b306d98357415061e730f798332c12d60a5b048e99a2ca09616b10484823c4f0960c35056987a5416860a9cbc25c2c4c146608a505c985d4ccdd9) (ReplayFast.packedGroup 6 0x16eb17579ae541566601d06059c1b2adaf6497057b59b5ec6ae0bd504ea9ad5c81ae171505ae85d743efe1e7f048f8987c11ea0a870b438356c2eb60dc706138310c197a3d9504be87cf412c66410a06bc7b5418de1f7f0f3f829144c3e575785438261c1ab616db04ad9984ad6af28410b7582acce40e3d32b1abdde5c50820ceb0b7585ccc15661fcb06b58302c10b65f97057b85bdc524e0a870b438261c1ab6175b0b6d8256c1b8e09a70433835ec60ea1e77212b9c95cf4266256b92bc7b54148a625786a1859da84af1ed5058985c4c17260dd304aa8254c186a0c430b4e8239416ca097706bb91a14172a1e630f5a8274abf2f6e1d0b7285bb4e0d977978bfb879fc82625e9105c482a1c130e0d5b0b6d8256c1b8e0d7b183a82bbca32e08790fdc9e84cdde2091f0fb296eb4bd2e45ed25f683322a32f1ed50522975b49fda5e9785c494a5c19921ff3060585ccc15660d7306598f564f3026eed05e854a5e16260b510f2a88494abda0b930bce977b2e92f176f149382dbac92f29270b7b5125e14061e830b4188b04af0a0dc705e385f1c3f8e0d5b0bad8236c2db60a7b047d8281c150e17270fd3837ec3c8e177b0bc382e9c15b667a727d3835a48a2e08570b7285bb4cc554517a049827b4c0ce1f6d33f3827541baa406705c49378c71ae0b43280b9e85c2e66179b236988d92f42f0b1306b9833cc12160b4b0b0d85c6c2d36092304a18590c18664307190682e4c2c260c63366e87b14cba21725302d5405e3fe60c0b050585ccc15660db30b0d85bac14b671e2b3f3c7b54162650e7058a82f54bece167705229019c149a4de3042685bdc3fea77530b99835cc2c36169b04918310c19a6164306e189944860e1e770b0987a8c71ae080139738274411221f4105fc836043c423520b973c200418021ed50b89879441242082d06c0821742e82095305a0824742db209d32473c34d43d0970e7929982e22a1cf1ed529b3829142cee5f6785a19019adecf0c01127c827442e821e5105a0858343fe209d9043052d9e2e660ceb127c54d9ef4ce5ed92eb382d0c2ced5d678f6a8588cd4ce1733067585e6ce3c60d1b0f59828ac186a08e505b2825dc1aee089904ca826e415b278510f3c8798c2d8616f8bd33c23d45e6616f6b533c7b543f960c35047282d941886097706bb82264132a09b90b7c82b643cf144678664836043d521e2106148bca416815067b5dd8ff82c0cf68d32033c5bdc15ee1e2d047a8810a9f4f17f70bdb825a4812567a784049d014cb757ba7b6e589142b74f0db132385ae9e17120b13040a83054142a16150ff387c3c191e0b9f0faf8337c15be162d36539fa9cbd4e578504ef9011416ee0bed32dd5fa9eed4e5ea7862f8277c9d4f0ced2e535da9ed54e0d6904ef9011416ee0a1132535aa9e13be404505bb8284417da7e930ffa8257ab94f1f0335135b29e3daa1fe505bb9011413bd64a78f6a85ad4188a0a450537832bcae4e0c35047287bbc12be1fb12365878b41686165eab93c7f2c145617330f59833ac1a36502b1a578ea82a64f0d6906ae9549c2e3a0b1d1ac185e74f44e0b88aa93d389cfcea0b89249382124f2e96927add882f42924f0b13054e87c4c17121f9d0b2487ea441496e2786f685fda9c4f0b89044e87c746b06179d3d13df9d42f6e0cc8b513c2e24c10e16650bea87f54e84e1f4936135709edb820a9cb613d8decab360d5cba13c2004171241470be887f4410620d4905a48599c2cae0bd7061b87cdc156e1e010b8082124a78e08572de385b84ea8d5bc7848d82acc17e616e10f0454f1e878e0ae50bdb50f1e1aae41c706309d51c3c36091b058d822cc15660db3053582aac11e6168d05e887934da8d41c785ae9d31c69f60d1d0b0d8786c12361733045982acc3e3a0b2b0f8d82aac133617b733838239414260c630fae96feae98f0d372da387b543c8617b70bab82d9411ca0a450f6b82b5c1bda1fb106f8928f4132a08990f44826e415b209d92afe56d1e16264347049185cb411a666fb3f7d50d1e3c3608b305359b51e2e5a4d4796d182a72ea8f0b5d05898248c5b4671470fae9192451ca5d06b8a3c2d7494927e071a9b5051ebd0e378105c49091cf48e09492dd882cccf1621f32bd23d116ce20e34fb2cce8586c1aba17333a435091edf0e7447388396674b90e0d5cba23c2e2416ba0b1305248252419261e9335c38248ceb0e718736e885ccc11563e0cb7c3c2e241626312705248252419261e933ec39ae1e2c360d1b0b9987acc3cd61f6b1f905f61e16ba092305a19c61ceb0f0d5d06b585dac2e660ab3067582aac6a6e1fdcb8c3c98342e6608ab063593b2415395e8785ae87d74a90e46491bc0835743c860b8905ae82c4cb90e09490f4985af42d1a360d04555721ecb3a74870b999e0a2e90f5e4d38835521e16ba16bd2dd882ccc3e6617330459822ac2e564f4cb043c2e2416265d7b040e8277c3f0a6906bb83ce104f3a5570797f787b52ce0f0b130b0d8346c2e661eb30bcd87dac172617d306ae50c1e16ba417b05895741e16ba0b1316d182e4c6b06179b0b5e85ccc1156168cb483c5cb4940d4907acd49841ae20f59a9204996deac20f409322719938afc0f0b5d0589822ac155617330559833ac2f36091b0fee988e417254a0796d19481ae40f0ad305895481e17120b1330fd8586c3c360d1b058d85ccc11661eb306d9859cc3fe6098b067585e6c14d61f6b047982e4c97f647fb06b483574153a0c49105b51fee17120849054e56fee2fea09750f8652fee16ba164305a187f74bbf60d693015577ee18f255fb1228882dc1ab955fb85c482c4c2c920d6906ae828cc44ae164d1d109cb72c3f7092306b491beafdf75d6b16c885e6c2e661e2b04559b1eacdf72443067551bee69f642fb067585bac2e660ab30fe58216c7ba542fb85ae82c4c81f60b9316c8830cc10660bc322e18f4cc1aba16bd0559937243e560aab27a6503ee1712179b0fcd85ccc11660c6b06b5825ac1aba481b054e56deec38664e3047b831dc18ae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab306d9832cc14167c1fa2ba83322b83f080105c482ccc3fe60ceb0bcd83324e13a0b1b06d9823cccaea692706a88a222803f1ed5066a8e7cabfdf4de32a2d5bfbe542a35353ecd8be34ee0e1e3aa3f7c2bb4f7df6a270f0182c0c5eea0ceb057585bac13d61733045982acc1b660d730635835ac12d60c0b04d994c9ad3df0b0d0b169adbae3df0b5d0589973d450820d132b7782e4c2ec60abd0fee55bbe16a60b12b377c23d413da2f32bd77c5fb4e76d5aef86008e044168253b9063d54bbe1be617f30b99836cc19d6179b05cd8a104d80a487b0489513be3c6a17a4bc77c7b542f760a7b0fdc85ee4148a1f98b077c5f1c60e940ef85438261c1ab616db04ad8371c1af67574b3b7c30d43caa3894bdb7c239416ca16eeb5b7c20041712449706b49093c149a4dcf05b69c8bcc0de0c611ada85f8412b61f5b056d8356c11b616db041382e9c3f8e6e6f0fe89123adcdf466f0bfb9d9beccde28411c6b599be521a0ceaa337c5d74162617130b76823b481260c4305a18590c12860c6f1eca825f43e7a3521057a879f414c6095306e982e4c7bfe179aa837c33441681606f8f6a8310c1686164304a19dcbc3c4679af0b3b82914aeae17f714208580c2fc60aeb1ac1822cc3cb616f70ffa82e3415ea16f5389794f3c3ced79af8f6a82d742dda3d9504be85df42f6e0c6f209882914e8c20b890bae8e8d410f21fb905778226415323521129b8247c3e7a09d90b9987d941b8e17c706cf835cc3f960d5b046d83154186a08fb0bbd82c543cf209f904488274417a20b5139d85dcbece5e778f204959cbe3daa0b5d0b3b85bdc3fea0a452bab82e3415ea16f53897879dc4ca209230b0d85ccc19d625370fee8216412fa29950fdc5c4be18023a351e8a829ec3db20c2306ad8bd5412b60d870b2382d04109a0cd10416831b4ced9722f85089c0bc1686164304a18788cfb9e7fd714208580c19d635830b99825541bd6095d10d25c0be16ba0b1321e782d0c2c86094313288248c2c361733067585e6c2cb625370fee82e4c15fa53cf84aa825742c6543cf85a19f73e5f4a540eaee7c59cc11e672dca6e7dfd3ca99e7ccf2767835ac2e660ceb142097edc3daa17f705089543c8c660a4505a1831ba9d9f4acf371385fdc14220b433feb5eb3e17126cf521a283322959f284106818580c2dd62c013f655f33e1a3a1f1d33368302cc76223feaa67c20043c021701354785edc50820ceb0b9982ecc1ae609e110865fd3eb33a5017068e83574113a1f1d292792d3cbf6e5ecb0bf68215a969f080105c487b548c9e1fd10f0085c04891e08572a8785edccc562dcf05b28239412360b1b0f6b82b5c15660db323ba87ecc11e60a4504f085d5c1b220bd0a327c2e24199224d90fd485ccce49f094d11125493e809e17b731715093e10020b89204787f4414621e010b80821242c920d37224798a3cdf1e4f8f3fc785edc809f16e533155fe3e10ae53b725475be3ef71e4f8fabc79de3e2dda17b6abc7c215ca76e281f0b9b5ee3e16265a8f040485edc50820d030b01833ac15d61733045982ecc10e60d730fe5878ac1b560c6b06b5825ac13c2177506ae82f4417225c27058982c743e5a35830409828cc11f20c34ad47c215cd51f728f0bdb52a3e524e1736b947c5b941a06648eb147c2d7416da17ed042b85edc2dca662b065e9923e2c062f2ea247c318445aa588f8bdb85b942dda0b0933158e3541be5408fa7db9024cd41d5f0f860085834141a35211cb2821e419860a7b0b3d8356c2eb6095b06c38276c188e0c2705a083134562a1e7cba87d18ccaa1f0c010f6a85d742d6a35350b9d87cec1176598521498356c2eb608db053d831ec3eb617c7183a87ee43f4208030b1c5a83edfee710705b69e03c142253b70f6a9503c148a09af140f836baa81f77d706d78a854e86d780f8f6a82bdc2dee1677052297fdc6b6a095b3ffbc356c89955ff7abab95b5adfef31273971881445df20c613fdb85cb413da0801060082e242f124cf7057b95b5c150e168704c38356c2eb616db04ad8376c2e760dc704ed835ec60ea1e7714688586c3c360b1b0b99822cc1b661673067587e2c11e64977047282d9412ee0d7737b3822443d220a912233533de10020b890f6a9b9dc51a2161b0f0d82c6c2e6608b306d9859cc19d61f8b0479925dc11ca0b65285b9b1dc2e6a509d1626878ec1ab6095b06ed987d4b2ee6f67044887a4415220cc906c087aa43c42091d331b565de193e1e2d044f525dee96e5ad2b8bbc2a1c130e0d5b0b6d8256c1b8e4076b73bd49dc6a6a173b045d8356c11b60a7b054387d6c2f8e30753a4b549de3daa509d3a4b83114cf767a32b63bc7b542d6a35350bb485cec11760d5b046d829ec150e1f5b0be39d5d49379407786bd8c1d2ff6f6fb72fdbd30142fed6fb7b5db85fda9f6f4bd70404828442e5a6c3730db93014d76f1e7f0fbf9cede524e53b785438fecca13943b786c4826243f6217b106d88247cf1a61e6506cf516de3c760b3b06ad8336c12b60dc704bd8c1d2c36f2841067582bac2dd609eb0b99822cc15660db306b985e2c3f960c6b0f398216c136674051a9893cdca16e6cb7ba5b8350c153974b7840082e243f120c950f489cb74186a09d10ffc9419aa16f08e505b29df5c193e081f251e91a129e6f080105c487b54162617130b5a87ad42e6a4d470fc4828a4192a1e91396e8274412420d810ba09aeec520a1ff9061a8310c1a86091d047282e4c937a0dd31fd78254c807a1e6306c48e5a4a7756637860085e24589a1e3b049d8356c2eb6095b0b9d87aec168236e506145b0de886e2c4314205d0de6a6a4632aa1bc2c4c793e1f9ca21bd30143daa1f7f0637879fc148a2a1514938d4d4a1397fd78f6a87dfc18de0a453bebc7fd4fd2557d7840093174156147d78be2973743f895bd786aa88abad7af1e650f5252f5e2e5a69d71ada8256c1ab60a8722eb9975c13da1e7f130f87dfacbaf16ed24eb5175e15ee16f704f68987ad3af09ed336b5275e2dca71d794208340c2c06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca00c3a0c2f559682c8816500bec0419f21e912c0e72d0612860d4365007cd061406644517af87b54d3760ceb0b7585ccc15660d730fe5831ac1ad60c0b042d891452c825f5f06df85efc2fbe162d06ae92b3ccbae0b9d268e8e93c19ee166505b282394f3be8a810f8f85fbc3d5e4a3d06f887ec476521e890b5a878d43c760d5b06a18895cc03a09d105149a3b32c831fbf0516a98034c830b6d0b16b5e04140664450f6ab8904199e1fbf065f82ffc3ffe565f057687f942fede24185c487b5416ba0ced0b7685f8c2c060d0306098263c1b7e17bf0bef833dc3fba1fe53cef833ac15d616eb4340a2a042e6608b30559835bc3d5e1fcb0f2d8302c10b62451602082a54ceddc041858982e4c4ca209550b19830d42f3a0c951e4073e06189e163f0f5f97d7c3dfdd781f3c0a5e062f3e6ba6f3c0c35a50f01a781840085a056a018781d9c08333c117e1fbf27d3832fc17fe1fff2b839024c8f3db3818f6a833b42dda098f06df85efc2fbe0bdf067b87f94f3be9281454087abc40a22ef939718c49c16860abf0b5fa1a041ade28d13c2f8586c3c3617330459859cc19d61f8b24bb82d9411ca1f1f0bf7928f41be21fb11d9487a242d6a1e3b049d8356c2eb64b3f04ed85d0413ea1699127c822442c418681a2db8b1346a6a173b045d8356c11b60a7b307762a063daaf28185229bfbb650308010640b34032503bc810667822fc197e0bff0fff9597b79030ced04c7836fc2f7e17df528073207a902b4811de78248b6903860105897520617120b13237690bb41aba089d1ca19b97419920b930491879551e01c8818f6a82c4c1baa0b65047282d0c161e090f0607829141132e70121768e7041aba1fc305c9a3c065eca56bafb80d1bb485da0d5d044e9193bce03160f056c826e41bda4a3cfd80c5e2c3f16084b0b99822cc15660b2b0655834ac2fea2342e980cb68cb03a1e9105c487e249a7a56dd10579cb742f1642ed0b9989b0b9a030a81048b97d7c2f2db501840087a043c6e5f5f0bdb6940617bef200e280c2c4c17be34c33ba6822ac19560aab0b5585ccc11660ab30f5985e6c3e36176b06cd9f8ac1ab9810185898250c6f9e0bdf3ba6822ac15561733055985e6c2ed6091b05c99de741ab9a601845f9efbc3f7d8601cd00820cc17a633e106ae6680661ca0b12f500c59543ec62e60e500d238c181d8a01857685fdbe403740569006c8061b3671eee900de5fc3d5e162d10289cb8c5df2dc0106308c49bb8030801060082e243daa312705a182afc2d7e79df237f824d42d6a35350bb485cec3e760d5b0bad87b6c3c76092705ed98ffc16824ddf3ec9878841ade1e8906c09e17c51a21fb105488586c3c3617ef349f85ccc116608e50664859cc3f1674b6b1ffc20042e8217b104fa836043d12092106f887c7c16ca56ff06b7987fc112209d125b3835cac3ff175d0b118588494a60cb904c187bf44a5d56ff862a89434b5a546ff840082e242f122c4d0f1d824ec1ab6175b0b9d836ec967e09db0f5d87d1c154e17410bd8827d41b02092129bf95dfc18521ea9062e83324803e1e9106b79e17c13a1577f8b8987e443d3a3be1252985aa41b5a16d306b154dfe2f120df10b7887c7c18520a290fc887a7479023be12a6585fbaf2ff1ed50522858b483be79df209f85afc18021ed50bae8588cdd7e1f351a9a85da42e761f3b065d8356c2eb60cdb0f6d878ec14f608fb06a385d1c124e0bdb063d8791c3ef61f8735df82d04fb264ddf0686835bc3cf2785f33df832e41bfa16f90bde8260acf7f08610f288274411226e48b5dfc30042eba16230f2e82e04193217b13eef826e43d12084d0696837f41be209830b1c8310c3f7a087d0b7c826b43e0a086d0bd683732dd7f08010bc485d742c462c4d0f1d824ec16760d5b0bad8336c2e760dbb04ed87aec12f60b27389f82afc9bc65017259f85d04193217b106c0826e412420dfd04c187ef410fa4a5326a982244185209d10b7883174f0be401f06b752cfe10020c0105a0878841a1a09f106c087d04927e0a291e409a4fc1ade16d9066899db2d27f785f3176524fec27e175cb89fc3004e47e175cb09fdb0fcf0a5413f860085d742d7e766f055f930fc589a1e3b049d8356c2eb609db0f5d9c8fefbbe6b2905a09f64cf0a60d0d361fc20f48aa54c3f860087b543e6a35350bb485cec3e760cbb06ad85d6c19b61edb047d82f6c3ef67ddf05a09f64c9bbe0d0d06b7879e4f0be798105e88794411220861065c82be2fbbf0c990428827d441c14ddf860082d04fb260d0d0b6c9764af3bf095b0fad8356c11b61e3b045d8d4d4589941df863085ae44aaa1fe104ad82d6c3eb60d5b0bad8236c2d7608fb05dd822ec2ef635350b5f9337cd652766f055f5337e2f120c293ec987b5418ba401f06b7879e4f0be798105e887944112264cb3e2957d7e145a4ea6b7afc5e24acbe0c610fdf828b48fde7bef0bb6916042f6e17f712aa87f8412b60b5b0fad8356c2eb608db06b48c49cbfde16bb05dd822ec18de1f7f0f3f8d4d4e4be6b290577830a4fb260c5d200f5597e1ad2162d0fdf91fbcf7de0b6d0bb691e7ae4bf785f222f82ccc196609b30b9982acc1b66161b042d827ace139445fadd89017af0bf0d73047985ccc1b660ceb0bcd82c6ce139405f840082e24d24e657506a882d441b020c912cd851e7e2f6e17f739cf9916c2e1a239eb9cfc7b5418de0a4537f78280c3efe5fef0f3f9347c126a35350bb485cec3e7608bb06ad85d6c11b60a7b05ed837ec3eb6509f0b0d8786c163617330459836cc16661ff30639823cccaea69270f289b27c16a25c1eb64fc300417120aef384f87e241722174105a09f64c1a1a4c7ab84fdf07c1711509f84918310c1b864b1f3b8f82bbc979a7068bb8fc3004b63e09b90f4283264a0dd5b1f865c85b6474e54b1f8bcd8216c2e660ab306b9831ac1966225734935347e171217891626878ec12760d5b0bad85cec1b761ebb3594830a43d5216f1062e9007c15de5c1f0b99835cc2c364bcd38348216c14b6) (ReplayFast.packedGroup 6 0x89d3c22833241aaa21a4ecc8c30043daa0b5d0bae8588c176a0d3f059f833743dba0c3f0f1687f7d05220b6d0b7687ddc3fea65bb0ff29fa4caa1e53b745408be34589a79df0f5a85cd4171a1e3b049d85bd415ea0d5b0bad82d043e7a0cc704d387c9c10cee29184f88247413866d92c148c7b559d4209437b80879bc188ab4910fbb87f942fda9f10da48c34758341d4918f1d824ec1a760b3b25a987cf41ab6175b046d8336c2f620999051d85cec1b76087b058387d1c168e097b1c808e0443f220df116f0830a33e2365bb3a877bc46947a0ad906f88b55418ca1e8d0f83825b42db616c6d388c7ec411325f9934657ec463daa1fe50f6a85fb411ea53b70fc688b04c8e25ba706e385da47da1e311c5408303b4623080105c482d742e5a93e104c0833a415d216e90f7485a3c129e174f04ee87e3d7fc290110501a2045502208777b08aa444a9ea581cd488c7b5413da4b1d70888350c181e0a452bab784463daa0be504f28243c161e089506d19b894138a0a5505a5883d48e59f611852687c7413da4b1d05438356c1b0e16470426904c4dcbaaa110ffaa104354230d6b05b585dac3ed608eb0b99822cc15661eb306d987fcc189608cb064d85e6c2cb624d9057985d2c1b961feb05f982fac13361f730b159c6b308230d5d05ce89364179a17330f289c93b50231ed50ff2b4043102316650b72821dda02317ed47f064047efc209436640859942dcac881043b6ff863daa0b6d0b76821dccb761fe547f0d4edc9639f7e18f6a82e3db7c2bbe105b685bb410ee65bb0ff29ebbb77c359a963a076f863daa16650b728239410ee090f3d7787ec5e3426470c9f0c2e2416ba0b134db0b478419ba1edd72d085bb42dcacea137e58b68cb03abca106ae89b0c2e5209291ca185ccc186a0b9306f985a6c3f3609090489822cc114a0a9b0671747863daad8e12049a138416dad5a17a7082bdc13ee16f705fb823d4cdde6b6f054385a1c2cca08b5059a8356c2eb6095b0b9d833ec188e0c4365708b68d19c1cae1860085e24117a1e430b3bbf38417f20acd064c87a75d9c1fce1860085e2410a20c517670c2d0418520bf13c2963386fad65d6afa70c7b542eba17130ff2b9e84d6dec4e185c1966eb09c30b132483985f49a55d8e185018a104cbae0ceb057585bac13d61733045982acc1b660d730bc587f2c18d60d6b0f398302c10b609b37db0835749a3a16656ad0a1d8417ee167f3d7785dfb0ec3376f35b77ed861826bb619f8a9b2dc6a619b61e0d0b96852b420b6d6ad0b85841406160306818a10418260ceb0b7585ccc15661fcb06f58302deac21f1d42b08d60beac31ed50ff2b9e84e45e0d7f0ffa94edc2f19856185c487b5413ee0bf735b782f94774a09770b2a830d43e2a0cc90bce996abc2c30b8905ae82c4c9bc650173b378590c1286c86104fb82fdcd6def6618b328ee95d0c20923132890c1d8cc3ec6105e18595574c308330fee833ac15d6089d04a685ccc11660cc906b987f2c3c161f0b0665916ac13a20c350fac826a46549ec61840082e2416260b93302d85e6c3f360d210b99822cc1b020d730f7987d042ee209a904e87a1862c36a8618b9995d4b90c30c010f6a85d742e261fe573d09adbc2f061f8306bf87fd4f3be53b706c685bd5fb420b41066882e8411de43bb3c2f8c763cf430c010bae85c4c19460aa30bbf94edc3fea79df06c685bd4d3b20b4106ad827c43c76096d162682b1c5c6a3534fed0c30042eba17130fc1835fc3fea79df0be682d0413e243baead0daaec11ed95a1d8d09a34bcb431ed505da834fc167e0c3f0fbb87f942fda53b7258e991c4b74ef1a18bb491b2b634316030681b3a85c343284113f092b3b834316ed0b7287c75cd4216030681b3a85f1426e1ce750c2004176a0d3f059f834041102cca0f350c2e2416ba5ecb37e5833743dbabca106ae89b0c7286173312d2837cc2e36169b043482ea41a260c35048485b1418c5bca18fb590bb43d66b481068d8248b99430a032da5632863fe60c0b050585ccc15660db30b4d85bac14b671eefc50c35ac2ed617330559833ac2f36099b38f7622863daa0ccf045f8277c2f6e1eff0bcb832fc17fe1fff34f7859943fca0be504f285fdc123e0d9f04b4b9c852e43162d2dd679c8611da87210b169024b0e430b5d629082254695e3d9505be85df43e3a0b890b16904c497c63d5906a1bb4842e661ff304658332414aa097135eb7b48610020b130439835cc16960bd105c882d4c158216c10fe271487b4420c2d2098a64842c863d94cc90c2d7416260b7d0bbebc8842e660d730635af8841726085b0559832cc7ab23256df10c5955ec426fad192b88abc7ab22e0d0f2d7d8861002080b0605822cc15660ccb06599af5c7ab20d711a2f768862c5a413125f18f564bf5a3dff7910c2e2416261ff30bcd8596c49b20cc92deb82e4bf84398210b96b9f03b8430b132faf9dd341ad208ab055585ccc1566179b0bb58246c75860d5d04728234ce3765e4d62806608616ba0b1306ee82f741a460b230b9187c8c13260d930f4b87adc2e7e0dff046e85b7411260a930bff82efc145a1f03067694a24f74e0a12f3e0eca054f02cf814bc0a9905e682ebc10667a5903d7830b135ae087f5448a21ff306058282c2e660ab306d98586c2d3616eb052d8344c12268dc10516899a412458dc184c782f7ce3ddb5c1d5608263c1b7e17bf0bef82f7cbd96162d0589966a48196610730be88d3ccc5620511fd48bbe4e5c63a4f067b825e42e66166506ea82d941abadc013cef8312c19d60c9b0bcda1a045b220d6f0f0d8246c11660ab30f8d8266cbc561f1319676ab0616260a2d2cd4b9304bebe81011a619dd3411560cab055585aac2e6608b3055987acc2f361f1b0bb58366c75860d5d04729f8abc98308010f6a82d7413020ce9057485ba43dd2168f048087c0415ba09dd5ba08599417ca09e537e58243c161eea0165a0b3205940221352a658315463cab48104916dd07ce8216e543a0821dbce832da36640b1d07a602)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1613066c836f4839584098bae825f490721f3d0b2a8230dd5e21ed6e404c35a51013162d2cd57c02612d20908d804c35a52fe216ed7004c5b956961a00986f985fcc2e660db3067585e6d6fe19ff18599826cc2e660db30b4d827ace3ddb7f185cd9c7bbafe30cb3302265fc757e29bf0f3f8c356c2d75a7f1864587a2c2e661eb3067585e6d64019bf18b1687e14b355abf185b6833b43edaa3f105ab85e159ce2e3f18616a77c347e3d5a1573882934185a9df146f8830bb3be317850441ab7c697f24de31fac637c63daa1f853a359405c9bc6766f05a18fd641886164304a1834bc2e5e0a770b67858bc3fea82f16e78824d43e6a0cb50b5a85da46a6a79df0b9d87cec11760cbb06ad85d6c11b60cdb0fed823ec2e0e0c070fbdbabc41b9e0b6553b8bb185d0c24bccf578c30041be273290bd887ec41682165106a2827e42f4a17d90f3c60bc613aa0dd554309e85bb9e30801487887b3c4ca209230b0dba1842e66166505b28262c18962e6516268373c18f208590590878ec1be20d0506c08356c3ca2174133b6643c62f121ed50bfca9dc41b9e0de506f885d5596e22f8d3cef8b1344e6a17b10f1daf5c41ab60ac933a569dc617120b5d058982d95d8c2e8610fb18248c1786ba60e5b8c30043daa0de506f89e77c589a0b410f1d833442fb20d5b33b66f5c6100217890f6a85d041b020d210590b45c41b9e0de506f894edc589a732905c6878ec12760c2906ad85d6c2f220b0704ed9bb2c94a63c60e8b8c2d7416ca605b743087d8c12461ea505e18332c66421fdcf738c7d8c2c65ae718fc2b39c62c5a8e71ba359366bece30c010bc4878e5e16209410be8858c43c62093106988299c3cae17d7051b822dc2d6e0db705db8210413921fb7413897d7c126d82718f6ab86c43eaedbb105b685bb418ae1fe50f44878ec12760b3b06ad85d6c19b6087b05838331c138e0dc704d387d1c154e097b0f4388b0416861ed50bae85c4c166e4c31140f823d54f62169d505888cec135a0d6304a9828343c6a167d1c0887b8c10c9a7b18bae8a07c11eaa0b139f9826b3b763b8b142d8859942dca0b6504728315c13ae16d70f6ab92c42fda0b37112a823d43c76093b06ad85d6c160e0dc70fa388b04135a421b119d8258c3c6a48e90432616c76362b4b1062bb92c42fda2255049d85d6c3e8e091d26186c6c63daa1fe55a588315bc3631ed504bc829155d6216650ff28315c12d2eeb18b76ad2c35d63175d5158acac416da16ed112a878ec16760d5b066d8331c1b8e097b1160821e43f720a990f9e87ff4141a096cd958ee2c5c9620b37047abb2c345631ed50b728239418ae16d70bf6826544f35ecb1ea588280d69620c570bf688ceb69631f854b90752c62c5a1f853883792c6185ae1a10fc29a34b096368d37c5092b3b71631fd546508914331631ed5044c82654144a2355043c7c2c63f0a9730d858c8b041b8e90b186ad82a1ccddda0b18b8987974b27580b1df98a28043f7dbf31867685bb419ed9f3184a797d7c1b7daf318b4d8266c2e660ab30bb5979341ab99731860087b5416ba175d05898588c3cbafc210586ae0c41bba0bdd069182c8c2e461f2304c98364c3d2e1eb70b9f837fc2ffe162d6a18820243fca8e3105b694edccb768a814f889e77caa1e1eb50b9a987d45f1a2c4d0f1d824ec1a760d5b0bad8236c198e09a70f938219c168ece31049687fd4171a16f5057a82d05c5221f3ce718c23d536a18e31a1e59e1241406172d0bf694edcaa1eda31053f823d536a2fb10ed18c7b54113aa2310b0f823943c261e9b04598f9342e2af2810fd7688c63daa1fb106c4878ec16760d5b066d8256c1b8e097b3aba8291416861faeea18c37dc12d216ed0b728784c2d365521237a6e0c6100288a11bc0a0f453fa2bfd1681882a042c5aafd0e818c20043daa978164e887a04136e8bd134f76ff461ace0a5764e867f46142e0c3764e86bf4617121ed56de885d25cfa21fe50bf6af743cfa31e6704b485bb4809e160306819f9d3b7a31ed54bc0b2744136e6b6f45e8c59943fca0be5042b82b5c12d216ed297797eeb07a30a97055bb27437ba30b890f6a835a533a2174904cb980ad3e220d730479831142e660db30b73833ac2f360b1b14209c27333a3978158e8826dcd6ddc9d1cbc0835a563a1f1d194209c78b63a308010f6a82d742c5aa31151a88260415d216e90f7485a3c129e174f04eeaed44149a1f8f4e6887f950da20b6d32ddb73430da31ed50f8eaf344140622c17b80b32041b8e160f05b2823941ab60c4505a182c3c121e0a7b1afa8303b79a30bed6e68c2d0dc6219cd185c487b5410ee16ed0b72904c43e3acc81372e8280d54220d5d2f26827b43fea173306b982d0c181e0a4577a88583d7ea209e50587a03444b4a1fa92ed960346df5a179d22fa6fd4680f616f5057a9c4bbdea30b135ba8820cc8f9a361537d66dd4616260b9312d287e6c3caa0b5104598292c3c09bb5185c7878b43f1d9b5185c685e243daa175d23198be34589a0a0d0b06878d5a921a351ecc8b75452b42172d6c70a1383baa31ed505b687db42ddad5a16ca8be5458aa269ef0ff285bdc3c5a0af6e2a8c5dfc3c5a167efca8c5d7589c21712eca8c7b542eba17130526af644a02e4de305a19d9bc1286164361c8a4e451f2269ef0bc18210c1afe17af0ffa9e77c148a845149288248c2c36e8610b998375416ca08e504c585a7c143e0c79251eaf144113208ef04dc821644b819251932882f0c11debc510b4f82d95d8c1bc51860087b54947a0ad906f885d5413720c85064c82fec168208db066885f6c10c1845184008300416ba1fdd1ac1833ac2e66094d06b98586c13a24bcd0f288248411de0d810ba082d0413e216d905428218417f608db0bed63e4617120b5d0bae82c4c2e2608a3065182a8c2d46086f53888787c11cae861049189944860e0cef7788b1984133d939184fb82fdc892e606ee1c8c2e2416baf66105896f6462c060d031420833ac2dd617330559837ac18160b8904a18788c6b06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f521db878ec12760d5b0bad8256c1b8e09db1d59693a75ad2b8e94274c79fc185a9168dc74c300417120b130526a75a42c5a324306ae82db43efe8b6905018a254422a20ab06758d4c4165217335b349d91410e60c8b04e5831ac3ca20ad3387382e4483b21741149a834e43fea281f042c82a1c1ab64438c5b4c2c4c97f23f590599832cc2e660ab30b0d8216c124608d30b96bba233ad31fbf17219b32b5ad3a1690b16a45a532d228950b81833ac15d61733045985fac12d621151a98950db32d34bf91fac82ccc3e66173304598586c12d64630c8b4eb7c47b562894d0b4c2e243f12179d0fd4858b5ecd21e7f56f88240c2e061f1d1ac17d9a6149ab669e3348a254422a0ceb1a98b69a38cd34bf91fac82ccc5df2da698b999904b34d30b5d0589bb1a4164617230f4b87adc165e1785044182b942c26169b0b9987fcc48a2162d3c247b1a610020b5d5c2482ed42fba0c17041b828dc1a7e0b3f0680822043dba1fcf0bc28220c15cadfa905ef828b419da774d045582aac2e660ab30ff985e6c2ed624511d6177ea73c920b6d0fb685bb43eee0d690b16a62a4149a08f55154b8aa42f121ed506a1a6aa41246d6a90b99835cc2f161fcb1ef28f74c6ea60a290f48832543f360c5b04e8830d411661eb30f28821542c0a17cb05c5829e416aa20af059287fa410320def0bf287ec5c3520c290b9d822ec1ab608db0f1d8301c589a0b452fcc786a63daa171305b485bc470de3faf0f1d824ec1ab6175b373087d1c14ba421b04a975aa6162616730bcd8d004172653a90f489b2044c2a0a2acd54c586c16362de513998c7942e660db30f4882554bb9de2a997ed85abb45531ea9061f85e243daa1e2d337782a1c2d0e1e8729db8356c2eb60cdb065a858d42e760c47059d9a94c18521f910f4e9af8b31531fdf0f8e830fc3daa0b130b8987fd5045209b5049a87cd4196a16b50bb48d4d416d279df0b9d87cec11760cbb055d8356c2eb608db066d85b6c3fb61e3b047d87e9c1bf61707060387dec2f4e922904aeb18a43cdef5290b998586c2d360923048ea680417a60c4306e98584c12a61ea304e97d4a616261713046585e6c2cb60b9306e98355412a6ce2906e182f4c18860b430b57babc4163eb129848e8253413a61ea30f3191dac1bdebec904e86f8a612360ab304cd8584c3d46439ae714fe1242c660b1f05b1837c4ca726999134687a238c530b130f2a82d44e49e17330b798582c2f36165b063482e4c3ee21fc37c24648a6113a34010b99835cdc29182298589b33242e66160b04c58312c1196179b0b2d82e4c1ba6089d1a00893643d520d550f6a8310c168616af063caf3243cde0845676482ad42c6a0b3506f285f94163e0def7c2487d8c1b86e5c906ad87f6c3c7617bb047d82a1c2e8ee7c9048eacf23cf930c010b7a82bd4503a165106d882a243ce209f1063482d057d9235c105ad6cf26171ab5c9054485ab43ce217ad0634879457d920dfb0bfd85d6c2db60b8704a3821341059b5c986d8912742f62365af2e4c5e242e26173b04fd8269c1852095306d8826757d920c690f3882a241276175b0f5d94eec2d521ea3044891dac13a1bec985c48794413521e85042c9af5b9d930c010bc487b542eba171328e99e77c589a1e3b049d8356c2eb6173b04d387aec3e8e0c2904a9836c42f2a099d0b54bb3242f221f3d05a0827c5b991bcc985a889b93b9930cd1041c99db3d9930af50531836b399931ed50589835cc191609cb0fe5831ac2c36169b05a18248c2d5e0dc3062182275c292934905c9a68043f360c5b0bfc8795416a208b30f59830d413a20a4b05c582c543d2a0891063c85d143c0a0859062c82c7c1bca0df11d30878ec12760d5b0bad82dec100e0b07067d879e41a8a44ef04fc64d263daa0b1306e9830cc3f860bd3061a879bc2c26091d112b82c543d2a08450f5182b1413a241cb0f288216512922c4d0f1d824ec1ab6175b04fd9239ca77589498f6a82ad42c6a53bb1ae087a13c2930b8906648202c8dda08b30f3982534e5b99e49e92487f7c185a09437d24abcc57942091306ae99c1c728609237b80a6803f4930b130b34879a448a23b651a0091bb42e669a010b4d998c3a4930a4d06b482e242e5a162d16d19bf2cb03abca10fc495b749a7a26c310e185ccc192a1e910b0d830d413a272dd0b028248bf093165577386e12610020b5d4744833a415d21ee906b38295c3cae168f048087fdc2f0a088305729072c19160a8b0b4587a2c2e6608b3055987acc3fe608cb0bcd82bcc2e9617730bb58246c1b36245145c48244c1a26162d223d62e2617121ed5058982db419da1f6d0b768263c10eefe89061682d0cf6a609230fc787aa43f1246d304a187fd415623bf505c982474129a0bc525e682f4c13a21ea30b0782a943ca20b0f06f2837c503123535399c85ec4e6518189d484b2dc3fd130b130b168248c11a6ee89858982e4c18663d32c744c20041712ec890f088244411ceb2810bc28220c161a162d4e4482db43eda16ed5944829341ad28e70d944c2c5dc5120d6904e878a261ae608f30b99836cc19d6179b058d9c78b39130d692cd57b22610020b89580485f443fa20c31061b82adc136e17010424859241aaeb5010bc28220c15ca0b0d640482db43eda16ed042b835a59ce20a4d0616a1c241246164304a189944129ab70938f185e6d2e121f9adb84c33ac15d697098b99822cc1ae61e73396e61c262c361e1b048d8346c2e6608b3055987acc2e160ceb0bcd8596c2e960dcb0b458266c145617370ffa82d0c3daa0b130baba042412ba091d0f8e82e4da2121fd304aa859542c2608d70f6b87a8d96e20de55484ce9842dea17b1049d9d5241b59d10985ae830d490721e95560487f7302131ed5049a87cd4196a16b50bb48d4d4f3be173b0f9d822ec19760abb06ad85d6c11b60cdb0b6d87f6c11f61707060385f1c3ef617a704ae82d74162617130f8e82e4c1ba60953420487f7518120c350f4aab02617461e1905e26302616ba0b130fe9825542caa) (ReplayFast.packedGroup 6 0x81105f08f02418de4dd904adb86e62ed2e7f13594706e619da81b9bb37a39c3fd731ed50f1c9a7bd01626f5f12aa837843fc20ced05b28256c9bb21f1f06ad85da41b620df13ec46eae63f6e16ed067682b95557330ef062b72ae61802175d04f4837a42fd2095705478793d1bb20b6d0b96a72e4ecde0acece5cc7b542f1ee0b9639c8203c159e16ed0676831dc1b1e1fe5047a828459172b8b985018a1046a620a0f05229947391731ed518938213c141e2f3305229bbd3c17316657f9cb02e61b1e5f5f05677fce6161a08f5056785bb51ce208e5063b8343c3f620a11042797e64cca61e2d3e6971ce699ea4bf90b81833acec8a35310b9985face40e1742c59cc2d45e471f339b4f79bd7b6673166f38bb892bb26730b13267ab2e6419d676450b9982b4c7bc9dd3984b38e3bc6fdded398f808277578b1cd39da9c858b41ad28cd8da9ce54e4f6961f76ca9cc22fd4b320ced050882f7b0a730bb50f0b830dc2c6e085f049f835a52472b639771cac4e68126611d1a0885ccc13d60db304d98b7646a62ab98ef1cf8fc53c731f6d47387b8e79732ea3925fc823dc18c26abadb1cc20bdf4720809631c833b4197dc6398bef82845ab41fa39847b85bb4197dda398f6a8291447c9ea399a088845419d635311a217c8e61abe281f38bb859bb24731ed5501c87f5c1bbec1592cd585ddc3fcade5958ac8297c1406e1a114208284419d616eb175785ccc156617ed0fe58302c10b64d1d125782d9411ca1e87068f827bc19b60df10fd8893534073cfd96f2cb7f641a2eb7d955ec77f674b32b7d9049b85f7d05b1cfd9acd587e5c13feb758dbecc284537b2dbd960ac87ffc3f6e0bff04ff832fda6b1dbd9847baf36337b31f9760ac8259b57b30c010bc4a966418820d110f8887e5d82b2b1590501b86842e2e2fcf047a824743e2e281f0f16978731bb30c010f6a85d741a8209e906f485fa43ece095705478793d55b296d96f2c8363dc5b20c770ff282b3c17daf6d9050185cb46f9e617d0bc78213c1a1e08f50f1687ec4bf3266533e697db662f720a7b239d825eb2db3080f4acc831dd9732bad972cc9870b75b33411108a8d4c517326d9ad56cc3185e5b2c75904077cb67bcb20d8f0508831ddc5b35bad0b7282b3b85b30937416cc36fc2f7eccd8de6cc2fdc18ae09f70f7bb4d6359b3092f5bac73366137e8cd9840082d75a6b2b7590680822043dba1fcf0bc2bdd6417be08bf05728220dbf522da32cd483185feb21f775e5083574552e74051c408aff3feb30b132da691bd412260bd305c985e6ca4f60a5afbacea9641625b7598fc2966ad67d21f2f0630b1d6697f23411067585bac13d62eaf0b9982acc1b660d730605826cca6e9d3598f1c87e1567d20c614f2cb79659ab2964135b7828442ccab4b10bfb7356762b2e1a11420a45642e5a0ceb0575827acd6de17330459836cc2cca995986b985e2c3f960c6b0f39826cd76c1b1598b968df3d09c19159942f9a6ec50424344e0acc5b948126172d42589c75bbcb35f5f3df76796610020d010440822fdacb20b0d32e9b7083acb30bdf050887ddcb69a16e53358937d41aba44ed3c2091f2cd9e9aa59b2e99dd3411560aab0b9982acc2f36176b048d83574124608331e526f16748b28c590ffba966418c2bb9925fc631674b32d4593250821dba8b30a1104c7833b4199da459d3cc87fdd4b320c610667bfe6590b20a11782c8263b90b308770b7290833e0b31f032cd4972c41aba2e173d6785ccd968224d8ffccc2e243daa1f8932e2b9e64181e0a1105228263c3e064d3d147a96d8bcf335e31043b69e662f0a162d28e1b566577330883066776e661ab60a8717997ae663e3a9228d5cccfc55973323ab56f862e662e063411049c833ac15d616eb04f58babc2e6608b30559836cc1ae617eb21a2825ac181609b31755950dbab3359a9059c65666be964092f2cccbbe4a0b5a5998bc487b542e26b3e90ff683074143a161d0f0e8225c3e6e0cb7052782d7c3c7e093f067f82bfc2dfe1f9304ffaf2658532092f04f6a2a642dda1ef70ff287e15b932f89905b28239445820a9f060f8371c1be21fb106ad878ec3d118a998f6aae2c545321fe57258b046410fda299f00487bdb85331785044182b95b7d1bc99afaf826fbb933ab1905018220c50821f03049785bac137e0ab306058914413daf899775887bdbf1331ed50ff2825fc3feab09906ad9b34c2deaefe905c66c2663daa175d0f1d829ec150e0b8d057a85bd5ee321f3d7d8c9e3bc3f721fb10b5a83623ee330c0105e387f1c2eb616db056382b6c7eea166cfd8cc30042eba0bd90ffe891941681ab198f6ab6fa4125ea7e94bf487db42dda0ced0f7b826fc3fca0d690b16b046410fe501726f182d0c71ae0baf04bf8250d05e2e8610b21829143fea0923132887dbd4ee20a9f06f882b642cda0cc705638356c2eb60a7b05e389b0382331ed50bae823d5dfd29819460c82e34141a160d690c85ad534320d5b06e39b34c3e7a17b104cc85ab410f232690fa3668662eba0a7b0ba38329c10f20aad2b658e82ba433175d28e99c40c3e7a17b1366992d4c1ab63a61053d85d1cb5de167d055663066458251d3116087a341b8e0bc706ad85d6c2e8e0ac70b5685c242cd9981986008588c1b1a1f8d0b0688b043d060dc70fe38356c2db608470b9382b6c2e9a0b4d103987b0bdfd30a870b438356c2eb66cd30fa385ec42d5997e9dc58858b4cc55a7e985b6ae2c4cc560a2d04f6826fbb7d31e3955f4ae2c51011abe98fb6835a42c5aadf130cd6cfa617120b137b3882075ebd20be706eb87c3c173e0cdf05e78277c2f0a0883057294113ebd39a690667822fc2ffe17b70bcb832fc17fe1fff0fdb87cbc2f0a0d69527485994c7a21765132185fdc123ebee905018b90d09d27aef0fbf6fba618021ed54274829342c5a4bf90fbf8fd643dc20b330659826cc5df21fbf0b9982acc1b66476306378586c10b609eb05b69c27418860aef4e7485da416d2441b05c08303419a21ef1399c673a6a76e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbac5055795d5d7cf209ef0472a80942cde882514208340c3fc67415067582bac2dd61eeb0b99822cc15661eb306b9833cc12160b4b05258362c1a96320d063c8fc54113a0cc92beb9cdd48fae0895132862096495e501704a18590dd0c22651049168097758a3a35053d879ec1ab608db04ad82d1cc3ead7c50f16823d4be1e407aebe2c588c3cbabac5049687fd57ea187c58fc2a48e3f78b1fb104f76ef1618c2d544ede2f2f142c221f855362a9663978b0b897ce2878e42f0a85396ae2b3f642c920857067297eec1be60bf30b9982acc3cd60ceb0bb58246c682250b0eae2eeb142c2e0837051b878fc167e8cd8fce2eeb15638a0bb50b0b820dc146e1e3f059fb4d643f9db1c58fc2a14e50d8ac1c50b33a80e3838b080105c4aeb158d8adfd90be887f4410621f3704db8215cd6de16657804a80242f6da6c58630b8b138d8b0d57566c61b161a2e1e37616c6eb162eba1713049e8794c2d2e08ff0b1687e141ad2a5990630a8b13c58b37815162c20041712af45064082a042c22174905b385f9c3d2e16010580980ac1ae60b730bb9823cc2e6608b30559836cc16560ceb0bcd824ac3fd60aab04cd82c6dde8a09170bcba9664f88af1d116c88b8e455aa0ae514217bd165eea3d80d7a2c2d741626e34506ee82f741b260d970f5b836dc3e9e16df057f9e125d68a08830bff7ad16165e17ff52cca608414220df70b7685b94f9e9e345840082d75aa8a09810fb4833a415d216e90bb38295c3cae1f0f044785a3dda71d545cca28375c2fae0b9f05afae5152f020bcedca2d2fe4110609decca2c20041712d4450f4085f443fa216670b2b82f5c186e1f37055b826dc2e0216492c478215d988a1e390bdbad40411060ae52cd587db4161a284305b6837451ce2fc45055985a2c2dd61f39612285d442ce61e730b99822cc2c361f9b38f17091616ba16591f667f11612e6091b042d85d4412461fc33834731163daa0d570ff29a7bd4f01d445fdfca3015070a166579c2a21151bb2a845040792fe411060aced422c7b543fca7658c422e14e53cf21ed56dc2878e43fca0be504f2a48e501620b0d67c285bb4123ee72106cf73e162fee177705fb827dc18ae766f52cc95e14bdb235b504ad9ffdc2deddb85c91cb08143e5e16ed06769d9bd3c71f385860082905c70ac205067378e163daa1fe52aeca48e3070b0c010bc4b5a1414821641058887c442d2e0b970b9687b542eba1f97491c957642dda0ced3b3782db41a2e81b90b8b82845fe0a3127057387c5c148a1ff53377878b4150e098706ad85b6c2c8e0dc706bd85f3445821fb96d1c82ff43e79d685d34282db51bb29238d342c5d742e26ac85069e82cf418a60a5305dbbcde417125d75267ab2e6497f217bf0b75859fc14062c9f0bbf82acce76e0c0b390682fdb590b0b895f8287f5c151e085f046fa08142f9e172d0f6aa48e41bbe16ed06769d9bc2eee0a5f0f2f82845fe0a312705578357c148a66ef05438eb04aeadff058609abde37e0b172d4b828793d1e0a4bf90441827fb1e0b092f491c827fdff72a598cb82c30043daa175d6e82827a41bd28dd9056785bb419da81b9063b8363c1422766f0bc7af414624e0a0f042782914ddea66eede82ee2e43da9dd05c29ca48e54b32c2057bdcb941417fe9f31069785bb53b71e5058f6a85c4d440a16ed0676a06e4d3de0cf722c0895541bc21fe118938256c16b61f5b0f579d9bc2d7e0d5b0bad8236c148a0abf0b5d823ec17760ac7045d85dec174e353535949f64c9bb24cdf062e8d484803e090d06b7879e41ada785f057182f4412a608910fca884ab440bf3390f9770816171282058f1c933d497f216eb0441882ac15660c0b12786301610020b5d05da8585c146e1e8f0fcf878fc1a7e0b3f0680822043dbacd39466c87f3c16dab4f94e7c85994117e1ed50b768220c3eee0de50bf282c7c1bde87f90f8abae643fbee2a91c408ef1c1a860c8b2afa85ccdad5187f9acd882e23f7f3080105c487b5416ba175d058985c4c3d521f896a7c82ed42c2e0a370f4787e7c3c7e0d3f059f822043dbacd39466c87f3c187e0b6d4e7c85994116a0cb5055a858d4166a08bf52cc85bb419da08830fbb82f7c1bca08891e048204417c20b1f04ad82d6c3eb60adb26ec829541ab6175b046d85b6c66da16bb0ba387e9c1bf60ba70fe38374c3e26179d0fb18efb412a6c62904ce879bc2d52ecc9044887cf417a20c2306b98310c2e66be290465ac4a4abe99cf9845fa96642dda0ae504418aff43eedb4f98fb6822fba9f30c010bc4a1de414821641068887c442d2e0b970fcba48e42dda0ced0fb682db4abb20d1760dc82844ecde17174fbc88b041b8e90b10f8b67de62e2e08f573bc6bde650820ceb0575827ac2e6608b306d9a6563cef31f170f168310c4eb187798bae85c4d86f20b3d0529a2de42e5e361f25fc62de63c72f3798fffa48e54b3216ed06768fdbc17edc3798f6ab2ae50a72de790feb8237c1bbe92390b76833b43eda0b6d0bbb8297d83721fe505089d9bc3cbe08f564bc88b041b8edb9906af725e71672798106b9823cc2e660db3067585e6c16362841384eacce37cf31fb14c58779e7dcf29e7985b6a48e3dcf31ed5783c85994196a0b35501ca96654cf209ff713c699e63daa16ed0fb6abee43fca1eb9062ba02c46b6a095b06ad82a1cecde0af7130f85bdbc4f31ed50fdbad1e43c721fe505f2827942fee41d927d38247c1b3e0aed43906d1e63e5e9fb965cc92fe53ad241d910558f02410220be104448224412b6091d21dc93763e0f3172d69dca80e54b3283b94fdcb3ee413feffb9de4c85bb414221ef6cfdcebee526721f2ed7dcc5bb58371cfb98f1ca5ee5ef731fb70b76833b5557197b98f6a9a7bc8b0280b137af8c49c1bc21fe112aa833b4ecde4dd904ad87abdc3720abee9dce80e54b32bab976dcad6e507730bff0b76a7cc583729db98508827dbdb7309ff0b76833b415ca34ef0f7b6d6e63daafeb931e8b06e43e5e17f72eba933d597324bf90fdf8d4c4692a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x16df06b4ad294161a162d716283185cbca17cf1facb479597322115177c85ddcc3860b6d06ef87db49b35e5e5f372820542fce081705eb8223c151e1f9f042f85d7c2dbe1edf725282db50f89d1e5f372820542fce0bd7044787e7c2ebe16df589c77b97cdca08150bf382f5c111e1f9f0baf85b7c1106c4655e3279b9775ca164f0fa787e141ad2bba4dd72c30042f12dc650b20858441a220b110b8887c443f9216670bb387f9c2c2e0c9706cb82e5c3f0a0d690b16b8b1418c2aca50586a899412ce1f97491c87db416da816560b2a45943c72ab650bf187f8c1a06160314209d05419d60aeb0b7587bac2e6608b3055987acc1ae60cf3048582d2c3cb6085b06a5bfc141686dd39190682274460257d7236991f5c112a35830bce8aafb56cbb5650b8b823d43e2e17135d628a49c3fea1e2d054385a1c4eb2226906ad85d6c2c8e09a7062382f3504ca174cdab2c7b54a02e0b4326f182b9dba7209430b218291411ca82f174308248c1b8626510f73a9dc4694a0de6c8b2c339ce8d6adf126cd705961406be64c0b2f8e15f0ca0ce6df32c7b55758a1f176932b2e64a02e0b4326f1a319419ce0ae7062188b04148a82f106e38356c3c7608fb04fc82c543e6a0995061a8e984f6ddd265dd6285c5d61624d9ad132c2024abb2dbc4c132c7b4c1a660952de32cb7653f49dc65d2cc831843f0a0d690b16b8b1318cb1fcb051585ccc3d660ceb0bcd8346ce3c5c46586598d1453fe1f865dfd2830042f120d110588858b59732d545108a8fd64166617330b0d8248c1b860c43048e94ae37f4ba5990b16aef133f4b08010b76b5fc54012a7f1055982c241a121f39045c8216c13820aa14ff883603774b0c010bae87da413d20de90bf482d9c3ece165704ab8323c3d1e1e4f7ad28203d81720b0d0b16a376416da76590404b78e4159df5a58f6ab02e50b4a16650ff2aa11569620c76c2d2c7b55e34a0a0f0522858b5c58a8dd9063082db52549f1a58f6a858b5c58a8dd9063082db5254a16b506228783cecb20acf0fb682d0c2f1eff05047a8bbe440a272e33c2f8a3442c361e1b0b99822cc2ce61f8b0427925dc3c5a7cd30472836c4cca60d0ec952c26e414f6097b06ad8336c2e760b3b056785bb496760c76d652ed295294a5f5f0fcba9663694b0a5f2faf8377b294b0d1752cc792962f121e397c5282f254b31f8a58bc485c4d4b320829040a87854122a0d150bf382f5c111e1f9f0baf87b2410a60ddf0b16830043daa16235d62a1f1419da16ed0fb68297c2eee1f856aa2b74943d0622c106e39474c1ab616b50fed823ec150e1727419282abdfa4a0a4d0b61827e4733616f8c192c2d0dfa4b1e5f33778357bba4b1ed5709285ad4188a0a450b3782abc1686ff050f2f9cb8c5df2205114689e17c2c361e1b0b99822cc2ce61f8b06af925dc3c5a4dcb0472bef13c24bbac55d1282d0dfe0a72e3177c881456672bac514689e17c2c361e1b0b99822cc2ce61f8b1257925dc81de08e504f76e8961712) (ReplayFast.packedGroup 2 0xfc2b6f942cca0d690f6ab9b94102a17e705eb8223c3f3e175f0b6fad294161af0150be787f941bbeeeb10bbb7c0563c72e6e506ef8220d802a16ed6f7270057cdca177705f6b9b94102a17e705eb8223c3f3e175f0b6fb8fc42c5ae6e5040a8223c3f3e175f0b6fa78e4cc55dbe5f372820542fce0bd7044787e7c2ebe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 4 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 78, 86, 93, 97, 106, 109, 113, 128, 144, 213, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h78, h86, h93, h97, h106, h109, h113, h128, h144, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107 b124
