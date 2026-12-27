import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 119309428007061)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 14698127515) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 88859811084653856798556166)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (leaf 128104447402149)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723179) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))))) (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 101717107859607) (.fork (leaf 135802102669463) (leaf 105015642841239)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061)))) (.fork (.fork (leaf 128107668971721) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 112713566560397) (leaf 121509793849485)))) (.fork (.fork (leaf 121510062301381) (leaf 130306155323589)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887)))) (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 122609573945543) (leaf 131405666967751)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 131406606491851) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))) (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907527)))) (.fork (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 119311441748119)) (.fork (leaf 122610110881943) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 119311441666201)))) (.fork (.fork (leaf 119311307448473) (leaf 142662397308512430458470552)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 122609976598687)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051105)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7718330403)) (.fork (leaf 6644326435) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 1908841) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440148023) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4309257) (leaf 4227341))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4243813)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4505991)))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4473273) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4538823) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4456913) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4588009) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x538b43c703e9c1f7c55615f8721269197ece3729c5a15141e3e07d407df955850a1a050e050f0287c158c056107b7a1eb90f44cf7002dc016e40b740b7603eca3ebd0fac88be022a8233d0dbc8dbe46dfa36780da006d2039014f150df40de708b1401aa9c5a15000e860ec703c703c7c1f4e07d407db03ef8a9ee8a66056b815b0a632538b42a001d0c1d8e078e07d383ed81f7c4f6c42c6154bc0f448a7e053b814f40ef887ca43e0a176471763c6a1ccd13c2d0b74049969c5a15000e860ec707db03ef8806c1e574563a239dc22c18a0a856538b43be214f00a7c07ca43e0a1770a716854003a181e381f4e0fb607df10584a9f685b903eca11140bac3c6a1df78e66809348cbf671b94e2d0a80054603a183b1c0f1c0f1f03ea03ed81f7c0fbf065711b850cbad086036423dbd19fc2e3f469781b791b3c06fc03904aa4a9c5a15001f6c0fbe569b538b43c703e9c1f7c539527b62163008c2538b42a001d0c0e8a0ec703c703c7c1f4e07d407db03ef81f7e54c02a6f01e89088c54d29ed3538b42a001d0c1d8e078e07d383ed81f7c54c403be21114a9a285d49e17538b42a001d0c0e8a0ec703b281e381e3e0fa703ea03ed81f7c06285cbb538b42a003ed81f7d32b6a716854003a183b1c0f1c0fa707db03ef80b7005b902dd01f651f5ed41503d1352b5086204452991077caa2a218900a72542b29c5a1df1098205d602ee01005a716854003a181d141d8e0765078f81f501f6c0fbe057b8f1a877de399a2370b52300f5c8514022a888f9a742add6423cafa6a9c5a15000e860ec703c703e9c1f6c0fbe054b02b1da8ea86ce46cf01b781b8e2e3f024c23dbd08e4047a20a58155084141f06080285fc671b94e2d0e8a0765078f81f501f7e5468109c21620161f052a09348cbf69c5a1518151e074503b283c7c0fa8070d470faa8ec1b3c0da7037e01b985e9e092f424c350e47b7d4e2da85a856e028a028980f5c8f6f6a1601df10a7205dc271b94e2d0e8a0765078f81f501f7e4ca0581f21c351c3e8d9e06d381b380dcc092f4200b4e2d0e8a0765078f81f5008f4047903e0a1059384e04860f955420429c02eb8a716854003a183b1c0f1c0fa707db03ef80c505157a5b7538b43a281d941e3e07d403be21304a7428d9e0367017727b5d4e2d0e8a0f1f03ea03ef81f7e04e8028a811189ed285d40312938dca716854003a183b1c0f1c0f1f07d381f501f6c0fbe07df94e8da7b69162431501c810e448d9e0369014e878d4482f1cf092f10931a3bef1ccd01b780df206e829f412ff03d741269197ece3729c5a12a0151e074503b283c7c0fa80fbf1207aa7f4e62c1269197ece3729c5a1514151e074503b283c7c0fa80fbf29db81eb93b2c04551beb0a76c13ee88cf422e052cd161e6a020802849a465fb4e2d0a8c0a8f03a281d941e3e07d4036701bf0082c89be4767538b42a003ed81f7c053a1ccd0f1a8905e39e125e21263477de538b42a001d0c1d8e078e07d383ed81f7d2ff2a71685dc0ef9049a465fa190417cc538b42a2815180cca0cce038401cc80cf22b7ea716854003a183b1c0f1c0f1f07d381f501f6c0fbea633040142fe34cf1082a04c20263039bc0e72075803ad03c780f22079803cc81e700f3a51f02841212e812ec0977025e015800ac41958477721a391a3e86904348a33d80cfc0cfe067f81a541a6e06a10361019f40d400d36036614d14a6bc84459f7150b729a603c390a2a5356431201898a6a83c9a32aa2bb26cf7534d179bb3ef00b7c367b43cb2df215d941752018c31389958301f15d9071ec0f1085146ce10a7e029f018941e1c8f166018abd9017dc24ba0f110401424d34a2d104c088f044b81130089c094f039a01ce00e880e8f074f81d500eaa041128f814c71086253214222811180e6c8e76425e014e285041d2916ec4dfc14960b3aa767d4c649ee4858ca62b04ba025e01588a16f37b6a5b4848e029d017649e08bbef28ab816e00b7205ba03a6a3a5da5c45306431452db82fe232fd9c6e0e76428a8233d0dbc8dbe46dfa36780da006d206ef81c580e40072d07138379c1c3c0af7059722d39169e8b0f05e3817980c1885f84334a18600bd204f144efa2db914ee0640139f4e37031214b6c1cec851508b125158467c6e2684ad38dc0e6c84c1295ca1890a52c85b802dc816e8119c874d474ba1b791b7c8dbf46cf01b400da4071603900389c1c3c116229608177295f417f19c6e05905c7505fc671b81659169e8b0f84474e37294f839d90a2a0a7e1666a1b791b7c8dbf481fa36780da006d2038b01c801c4e0de702782f6990bf8ce3702dc016e40b74074d69490e978314014e4a5288b7e0467236fd0da40e1e117323d29ed2a175183843a5d0b74ad36a51c060c4587818842db417f10af80618169f50b5123e948c4a5048a1f0563147c1a1dc51e81fbd524042dc016e40b740b7605bb94940a4da5244293a949d11dbc52710f050764a49d5270446b03ab9097949a6a4965269425e5249873383a780e98d1ee1d2d4c894218949810ee007e603c1349500a7450a01e9f525a476781df50fc48fc7429d51d1a8eb14959a1400eaea49352534e480111a923c1e990f4a8eb7a3dd07590797d21683ed01f61a3dc3eba1dacd1ef0ed9078068f70eff87ef81fb5a3dc1fba0bbc0edf07f7b47b87f3d3b5ca1dc298f2919a1d380edc07e507ef243710f02cce3035eb382c7a74dd640bad3c12091c5220446b0399c0eb20764076783b7ca3e0522545bb142583b5537f09912cf0b422282ebc3b55322508625217428681438143c0a1f0563015867584a63e908c16e40b740b7703cab47bc793d480d0e8c07d203f281f98a40c85b902dd02ddc1f8ed1ef0fc54dfc277b22ebcfbac1184a1b8044502220fa14772c3b981cd2930a00f48d1d60314147c50b7005b902dd01fb9a3a21fb69bf8b70a158d3ede0b7a059d28e8b479d1e5c07e503fe51d6a6718f4ea8f1a1e340fa407dda3ad0bf768eda18080e8c076603f5138180a723d1aa3b2298fa3ad4c89429c814e91bec14e40a744c89667908c926b9543849912843128a821630088c044502210795910fc06ce46cfa1b451b3c06d0036901b781bac06ee037c81bf40dd00def0cc694638a3680781039a81df68c5c1265197c85d928d4a2ef8177e074e03b703cb80fca4c8b1e9d204128c523a9808008499671b946290890044a039d343c80c5049e5229e8275d13ac84c9026c945a89c6e09e7073bb32ac0e7a88be1496b42d8284c1e341dee85d9996905d6020022fdd197cd175430083258192e0ee603d4a1e110cb88628036321b210d928cf6067f033fc0cf40d2f0346a474a71b94594a2c8238b4314127948a7a09d74264945990a28045511bd943e50a988772132e1de2931ac1d2a2aa078626853263478d4482f1ccd0e78497883bef03129427897f81e7a0cfa99599259040045fbb4281098604c499c54e8328a4a1f480fd407e045bb02ebe681d446146f88444021f091f40d9c8d9f4368afa4477303b9614c78fa14a1dc4cf846cf01b400da4399a24c68efbc78d41c8e436f037580dda06e80248a1241331a0472023f14489093284b2022f02519a1d42389a1c90499424d212a531f604aa05e7025190962d0ed02a40ac7923e8ee60772c298f1f4294444734a1e920c50292c284a83bf909820440021e88db10d9c86d146cf01b480dbc0dd6037701be40dd00def02eb127948a7a09d7684f0265c3d8538dc08841e56443f01b391b3c06de5f6505140513039dd99561cf616ed3b6209640aa70c7daf33824d212a8152c04a943d82117a84fc2b1d0bf0855048d9097604bb812f0a1b68781684b4e83a86b21f480fba0ef7684b3e85a86422fdd197c8c96064b83a981dcc10c14347233d80d8c4c89465ba18a11bec126599128431285d2111408883b961dcc025190d1c8cf6034a8a6e4733b37f29dae873503ab02fba018c1564c7dc15c01d1c0ece03c803e981f9c0fd72854a12f0158c077e684b4f6ea7db93db9a14a50960efd053a2644a10c4088c0f4743145095828a1fad824d338dc0a2804550fd6aa4dd08bc4f6f095304459913040042ec92469931a49e5229e819f80922849044eb2275d1b2e041c02149248040f432b809b405510fa938da8200a17f1098404c604c70263c09900e6f039c81d600eb40f1e03c881e64181c060927ef83c39a0484fb842c6018a00a7204612827141401ddc84c1282f2177082c2079445bf0b8790b72505c0f2d0788428a5042824d22bdc38468d9e06e70b9145f2604a943c53052c0f188aaf5ed12d8c42dd4fe5824ca10c45eb0255c4777216e80bb2399a24c68124192522fa4128d502820b081e5116fc0455281d93f9477741269091c04c117ce05c816ce08796436f253559fc485d606cf0251c0a9005641e350bda0158e85510f1905d4180513f940bb83bba14cc0ad702b6015940ad04fbd45bb816e00b7205ba03cb21e519fde843117ac03bb9a00007885b382be750954049943140176473344bbc24c68f1a8923489464248a19f8154e0d970563b32712dfc18a00bb2399a24178efbc78d4491a433f01a681aec0d97248c0279899280f16453b102f43c653f880f10862827f283bb90a78053e03c623c598296bd3a0bb2399a1df7c9b5824d2be75128ebe869f70858c27e8a299814fc053d053b938341ddc8f1643c6334fd931a05ba7ee7049a4ee28145413bc86f246f3a36780da40dce06df866349f7a85b802dc816e808d2879643ca211785c8c12a60bad34fe0b7c0b7e03cb332283ca533c8793410050bf8850d028702878143e056127c921308098c098e04c7839bc0e72075803ad03c780f220799078721e290f10b2f027cd83c9916ec4ecf453f367b82c60111813bc856c053f138349e0c85b902dd3670a7c6a1d100fa407a16671be8594c793e1d0e8c0e8f07a33380e785410050934ce3727b8a2098112e044c03aa839d90e7c873c67ba13dc9088c3f0e42dc0233d0dbc91923b85056c18980e6943a55322508633ac2179c95460fc28b769ae139a50fad0401426091d1824d213a09eca84a69913049a465fb38dc991284a802a0015140a8c0a8f03a183b1c0f1c0fa707db01994199c4f0c42dc016e40b740b7605bb81f651f5e87d6428a93d090a1c0a1e07b7a1eb961ce08be27052c4c4e62c190417cc4e372798135291c3cb87211e8935490da438441e3521c241ccc05d9033c81df109822b7e0c820be6271b8189022c487204723a36780daa06de037c81c200e1a0732036a019e415be84c103be217640a74399a1cf0920bc931a4bc41e350efbc08028af702cb2162097f8041643d72267d207c17587e1cf6961d1e079107d39380677b53c117e1d34fe0800cefa440b8223c0e92cefd450fcefca77d9338c39d413a182e53bcd09d00a1f182e23a3c0ecc07e69a0d4eee474781d980fcc4cf81e8d3f0e26b813b699dd287347b4b0400424cb38dc9db6cd45446b0235c08d80ede077381d5970448a6624c6c9c3875b4d0a83a501da6684c1632767c12f0158c073503bf01dd81dee078107774dfca761017549d8c4ec8275f03d180f0d34060984079199e50a1f2761a1f4a681ca63e68443cb80fca237e2707078182ea93aed0fa4fa160800ceb7440b0205e6794a63c99e48570074781d980fcc4cee9c0d4e7842c602dd89d504ea5426101e440f38fc3a0f1c0fa707df3f0ea741211109d304ea043ff4e94a74a217781d3c0ede079781f680fcc4e950f050738074781d51f874176268942fdd197cbe91274193a21192c0c97033103a981dcc078454cd065c9dcb0ee607d123e8514c7ccf883fe3b9c87a301e181d6c073a07a7039d80f520f4f03d0817566814a2f49cae0f4707a301e181e1c07a2075b01ce81e9c07a4479f21e791cec0eb707a781e84471884450f2b21b390da28d9e036901b780dd0198d05d7134490b7205ba03d328dec3d2c1005088c1c94021f0110408881c900ee281d241fbc07d603a501f541fbe076903d821e48082c86ce4368a36780da406de0374066349c783e919a1305b902dd073380fdc9fad0fdb05fc465fa1828182c0c5e062f818c00c620ccf033401d440ea4077103b901e681f6e07e807fb03ffc181e4e1642dc016e40b740b760d80a1fe50fea87f042868287c331884460f513f0e26fe133c80fe0cc895ed2a1764088a1e0e0bb1343214fc05d91ddd067e56831e104ed001bc99a9276729c024e0326fe4d0685bb1338c3f0537fc0bb21df699128baf044707e08200212e812ec0977025e015889bda8e8f03b303e9c080c040903beb32250862435e09348cbf66d2b37490a8c0a8f0763865610d1c86916656033d819fe07ae436101b300a280c4e0e3d8c07c3990abb203eca3ebd0c740f6f445f25598200a12699b52195843472347d0d22ccac067b019f819fe06950361019f40d980c4e0e3d873210c92abb2031d018c857448431102813225112e044c022681d290e7c874d439e214442e3c86de46df236780da006fc037d1c84839a01d5999128445770f4d9a446b01cd01d8e0ede03b883b9c1d6c8756453f0e691dc2c65610d1c8691467b033fc0d8406cc26bea1d140eca07dc07df81e890ef88a7e028a8111080629d4203128f7bc0ba80baf03eca65541f5e87d643d7247ae0b1533c89ae4a3242644a1d540e948e76431281454576419556261073611c5cc8982b801d201d9c07d41ed3212e8097805620cac21df90d1c8691467b033fc0d2a06c20366135701e8e844499134cac06270c07c0c90864955d9071ec0c742ba24218b6499bf188f446fac387207b7a1f290f5cae690f8305bc99410c7f04df836780df8142a9912cd0944471350099e7342e99e61cda080285fc4263026380e72075a078f81e649a34305c667903c990a2a4cf30777229f8098209de43792379d0de88d9e03690369c1b9c0dbf0373134880bb841fa16fc05be03ca2860d0f2c9df366450a839b3dc10c49a260f0e65518a4b01ddc84451e4d4cf23b8b4d0a6685aa70d0c884d0c02234d0982c6373e83c14cf887a7cd0287efcd0682c6018a5b9f42fdd99f00bfe9a054cef197d4d0042c6373f982e22878143e07a46546b339d08622f3547194cee25ae333c499e41c8e4312ad8c82c639a59192a1631dd2cb9e1dc2428780ac24b5c4218933a099cd339e088cfa3e806900d6189e064414e19c8e82234c8982740287c996c85b905bb01e550f24cc894218811143cac877646cfa1b450a7006d003690a6e50dda06e8034aa34b91a5e998d067b019f819fc068e035e81a300920847e024ca1269090208fe078ba2519095423890254a17e108bc0aaf48d9053903144cae83a103b180fa407a1450f9328cefc49250275431396c643138caac313894288d37434e233d80cf806ca0361cc9d8355219f8189d246a0b32859842be38e397f20cbe865f2679d09328cbe42a50331d128c85ee5e290cbe42a4813283c168ac744f72331d43d206740bf10c4e968b06343e97049a465fb2d710bbc05e102f102f181d3c0ede03b803cbc0fb407e607e783fdc0ffc0ffe0252012940cc84c28661f03d3d988005d620189314d14fc4c5a260ea14d414de0f9f47c72f6950b7005b902dd01fe10fe885150260847ac984e046a52ec2229971441434143c0f674260847ac2e4040340fe90782429d13075143c0f67601a01fd108aa0b7e057b82d391c4c8e2746cf01b400d9c0720038704588ed441750806330ee143e0628029ccbba82ee01e090a744c1d428681438143c07bd47b3b00d00fe88b7e057b8fc395c6285b90567015a80ad8cd0e734a3f7e080286f246f3a36780da406ce06df811a508d4845c4821062525dd03d3d97e005d620188c02877de39e11ccd120bc931a3c6a25e2095850fe885b802dc82dd816ee07f847efa145415ee4bf907b3b2ff00f048a7e02608b9b15c50847958f304996370a24da5f9c115466948b4e42b60389923250076152c491825e98ac7824ca17508062300a1df78e7847334482f24c68f1a84ac287f442dc016e416ec0b7703fc23f7d0a2a4baa457b91b85126c4bc207b3a2a5892300ac765e212f400aacc07d817b0cbe45eb019c80bf0865d51c4a1b1919ec0699035b035bc0b8124e61a9cc99b1a9f045519a522d390ad80e2648c93d678352b09cc353413a00bac403118050efbc7334498d1e350bee460b887f447efa16e00b724ba964da817703c1417f19720c91a433f0365c92581b890248a2bdc08e40b8e438e21c750e3c8d9e036801b480d9c0720038701c500b2c9da842d3230fa111c17f10c82078242608cd2815ee4b7802fc22f58953e8c9f02e321c710e3a871e46cf01b400da406ce039001c380e28072a17199da8824ca2bdc66940f676370a12b809580ac742a812db1195c0aa6953d0f9f429e0b1e508f2047a07c721328615cc1cf464f815500b8c87bd438e228981b3c417609328cbe609792c6d177c0bbf066301d380edc0edf079701f941f9c0ff603fe01ff41e9cbb9c450f818a00a7205d625a1212f0923499370bf10781426092c9115ae053e03e3217580bb84b3707f3a16e9f0fc10050bf8859d05bf0addd15ee215207b3215245f920bef42dc83fbd70ee2902109c230f80b1042d6082d05dc1f1122df80bf8b7db057b88f490b2c8c3e4eff0499465f32a890a82054202a1815100e840ec603b201e340fa40fa607db81f740fbc049d03d0afa15143e0628029c8163050960ef765718130495cc0fae42dd0177095f207d846331f4b85ab016f860824aeb0c9526d0d2ece0b0f2213a1eb566f2882e063302bbd84d414f00a7c07c943e032ac488652b0c16fc4ae20fb10b77502f04c12564a2b5c0aca053c029f090f0209687c943e021b791b3c06fc2566a1b190d908cf6067f019e81a8c0d2f959905d667652f7f426d12a907b7417f10bb837dc5bed82bdc41e064aa0bf885b9140b8130416fc4ab602ee064a960821b43461f0b764372c6f3e0a78053e03e4a1f01954e8400436121b0d0d888cf6033e019f80cf406a206971ef68324a319c42da1eb6117cbede189c87e248fa0bf745ff4a9d958b865e958b865d820022fdd951a84c3026201e19143e0628029c8c0bd0d2a8d2f467b033f80d9005d6925b0400424cb28490814044802250399c1d1c075107538100c101c049c039d2ee59143e0628029c8163094bc05d61cf0920bc60b884ba025e012f40ac00735443b927940c9286486533032f9198e86ca467b01b19bc3432f918ee067003a6219750b7c4a52185e8e9682dc016e40b74074c474b328fd097404bc02b002fb80e6ac82f0200a17f115ee05dc21620854c43c0a138473ba30f80b1009ee616b01328082c8e7e5481214f80ad2a476080285fc42eb0efbc931a0af7250c128880e6a84c102ee10b1042a621e0509c239dd187c0588216b0105952048569056b828988710291d039ea1d01384e39fa197c8cc75b8f8e3dc0d9485f8467b01a2071b0847578ed065405eb019753278bc52132e0c6709f10400424cb270911ac08d70236011b81d9c0771077381010101e0eb65dc3a287c0c50053902c60175873c2498d24e181d5993bc84bd043b9279493d22f9e076b2177016fc0af718342df910b7205f403b6217398588058242710d6f435c233d80cf9266217ee86c4433f034b81b1e09d74613065e982e216e00b7205ba03b623b5909820401457b8177060d0c2c416d5216590b100b0f216b0105952048569056b828988710291d03af21d85384e3afe0978247e826048a042ec814e808c249b464d4a3add143e06281df78e668601449298dc339a503d2218a0143e491a5ccd126340cfc06c406cb9248179a416309202305c5df78f1a873c2399a2417816e00b7205ba1791926340c4b265a19ec067c036101b181b2ce6368dc28499449b012a892520f4703d501e99930a1e960d148d174346a33d80cfc0cff036501b1248dc100117eec9424365236591b2e8cf6033e019f80d8406c606a781ab40d70067d06b70e1ad0cba85c0064f8329c195c0654032b01e81790c38f7030683098183e0ac7479fa32390aa00556453b018e872fe079e428a124550a9829020b7a28e59080084015826125340878882e020c01059123e845c023f47648200a10880900041642e7211f0481489a702f4831bc78361492197ca2fa035601ad81ade05c005fba71d50bfaf3ba0800c918054b02798158eb0c0021e21200084c230505cfa32b82ab48c9832ec19e919ec06c292410400648d219f80d880d97248e9248092321b89472b067a467b01b19cc6c1a3519fe06c9731b067d50870867332f46e1454b1032c563c145008aa23c75c3b890f0520428db0825a36f90da00daf0713810050bf88af7059721620161e041663e2860c828681438143e055d1807a3cf91e8e07a803d5123d90c8afc3a0932849a601a0d6450f4a85b802dc82bdc08aa07a6445f0e1dc4878290212580233d0dbc8dbe46cf01b401b9c06ec037e01cb41b5e0e270cc6922940f408aae246203cfd717648ba42b4122e0919004a942590251911ce091f423f0ea2918de05e60b550499424d2251c095522c6080285fc42a612290165c85880587810590c18847c5b5b38bb245bae2cc68fc12650934c8ad44a3812a80a9c0bce04a32fa5d11fce9c20932849a4254b1c410964047e04a32239c48fd006e05ec17f182bc060c426a243482eb100d089f08461244b23add1d5c8a1f17dc817703b5517ed0b184892429ca2e7824cb210490764840582e2bc8c77de399a241782b380ad4056c02b7013040980097e0cc6a16e00b720eef43bf01e140f008eff5205837391b9e86e8521e0a4081b3c06d0036901b781b8c06f0037e81c141bfc05da057b91b85126c4854077b232b80cba86c64364233d819fc0685034c81a741a5e472b03bca22f85f6c08cf62c8a1088c7dd213d113c045503bc22a5a418410050bf888cf445f01170082cb8af2118a28bd08f84234030622c3c60122cba0c508b9e9076305c42dc016e49074e532143e8b9e5e463bef1e350e66845cec6d902ee01df80f0a482d1dff0997355b0d376139869ca3ba31e509008889e022a8229808a8476d03bc2100515ee46e1454b02b1d9026842e240c01de5144c2f9357d809e782aa0265c18ce04fa4e400d378200a12690bf898fb420b212e00d9c8d9f436a236780da006d50386838b81c8f1f660934c7fb422f011700bb409176370a37190954785e093488ce436f236f91b7e86e046cf01b400da40da7036701b881b9c0ddf06f701bf00dfc0704038b01c680e40072d06d7837781c1e0e27038e838780e1447d823baa12e00bf88af723df12648200a1265093485fc429291e54095284b2025c012280910094642e08105915ee47be030631f080ef0adad46370170c2d5413d4152c09e723de8ac7a32b85fc82fe2180c8f668569051301de50aa8420d0210b08d229c432fd8f50847202e1811f00b54877a62ca013280cd28cdf839f05fc465fa10855b720619030c01358165c85c94cbf228bc16cc05e6050b819a5153e04e6056fa19d852f412aa370c1269197e855002b201598159e096f0563abec0209686de46df21b811b3c06d006d381b881b9c072d06eb81be80e1404a9422a11dd50ab02fc10334a1de10bd005496fa30b9609194750422a822980ef0c76d23ac91dac77b4117808b863ee8ec28d9e036f0b8fc0ef2c6e1454b438f9804ae98977cc1c1a080285fc436701b680e40041642c405db42185052c0ef28a260b8f2a4080dbc8d9e06571180832ec100109328af72370a24d80954471b077b232b80cba86c64364233d819fc0685034c81a740d6c0d6f0697817008e4e472b03bca28982e3c88be121e01b791b3c06fc11d52bed80bd209d662c8a10982e6d052c0aa204da02792f9082a8015900acc0ac757d80412d43200a96036f21de11b3c25115f8d049a6389215400acc0aaf0563a12a5152c25110ef14710422e46f6824d217f1119c86de46df236fd1b3c06d00369037380dd80704039001cb447548e27070f012a5751485e605a7216a90b64063505972c02430641269117c045e0254a95091b9c8dcf4374220b81b3c06d0036901b780de0070506ff10588846287784517a11f22a2c1265128c8bd702fc2bc510cfc371f46c7a9d08200a2b5c0ada056502b4017700efc0785077fae1dc5f60243c14810412d0dbc8dbe46dfa36780da006d2036d01b881b9c06ec06ef81bf00dfc0704038b038fc0e5a0daf03808389c1cbe0e0e23360105908b80588234e118080860865e464f91a9108a805fc457b82f38165c85aa5d311534824d217f10952ba8a51d582bdc0c188c3f165d0401424d210b88d1e8455022a01de113ce04a951d9812200ef2c14b1ded0499424d22f980bb40af70597319f5091004a9425502f38128cc67005eb82dbd0bf085f2466fb71f824d217f114fe85180246212e074d40b6f4306319c1185e061602e1852382fe22cb90b54861d2a690401440f822980afa4633631a2149414ec0a56029501de98c980421424d217f10bb40917422f012e08ca8060c458782cb90c3a2dbe0bf88c2f030c0186447560b2e45a7a2d990abc12650934847202ed0170c122e85aa4259011780970094642a502b1d8c70077844f381328476641cf42aa077982fe232fd18de0c6e53e705da091b46206318011f053fc29d8145e049a42fe217140b8608f605a7212a508bc3a8a425ca8eac0b64060c63060b2e824d217f10842c60a453b028bc8c1e0b2e4587818310c3006191232ac01047560bce1d4504a982fe2b6e42de88c3f030f0532877b229fd134e077844f39052c0ef288be5f530401420b2108808b8058822c8a13654f3412697d1639a5077f21fb50f4887e103f901304143e0628029c8c17177de3c6a1ccd016e00b7207ee62ae1173d15ae0568029e014f8124e104b526781f310f868dbe43680375c8ba004a94259042f5195c054a032ea2b1d0d8c8aa63901045442c10401424ca12698b1429020825a933c082c86de46df236fd0dc0845c06cf01b400da40da70376037b80df8072d06eb8389c0dca070a22d481251090c048303e6212a50954045405e70927c4aa209465ce187b0824d224980b88047a02e1823bc0f8684a942590ea29217a854a0563a15408b2836551232a1ee908aa055122b507b0865fa19b80cd42b7e080086c64364233d819fc067a0697976c82b3015a4144c0514228581ee90f6087cc424ca12698ad44572422a0b88009288dc746cf03738425c84a942f4812c80bf0c390217b040162b2012515c40848605e7010594ab412c608e4047a03e1a1524099429ba839f040146e3a1b951b3c06d20367036fc5b52105a0802849a440f820b8114c450705db0160008f245294513014508a1607ba43d821f318a5e84aa22a2812a508bc0484169708ce86e7236781b5c042142648b70430929f4c434aa34bd19ec0cfe036539d982fe232f932688a2f03018139814bc8ca7158b065d824ca251917ae0aa7178327dd980f412690bf88cbf4320811a90dbc8dbe46dfa36780da006d206e701c681b5e0dd7038e81ca40dca05c1228001085092887cc4242012a5493e0bce1233217250c30b8f6144c051403dd3052c3d842b5c0a78046a43e6236f90da00daf0657019750d8c86c8467b033f80cf40d2f5b9544ed182e21434143e300f475b81e956b228624062788f1c3d2410050bf885b802dc82dd816ee44a507a381ea00f540eb703d223bbd0f4a87a6426091309103e057d04531130d15ae056516eca90f0209690a34587818310dbc8dbe4617818541b3c06d00cbf236bc16ce05b20210a124808ec8eaa5c88b8260802c19f625ba29980a6a0a6f03d023cfd5c40848604771e0c8200a2bdc85882152109c2c03c0f3c85881e350105952048569056b8d92d87102fea03d02b9a479fc1005093485fc450f818a00a723bef1e350e6685e464178213a911f50ae805750577018180c1007e447e321f850efca55642cb2708d09820e1f5c3ba36781b4e0ad70513037380dcc30a003dca12a5125ec14b02420f978200b10001fcc87ed47f703bfd09824447440f811e415fc4348622d1118515ae37db024c216591b8e86e4458702c3c1b3c06d00b7a21c680e3a05c174cb046a6225811440f9aa40b029e0b8f16fb41b791b7c8dbf46cf01b400da4071a038e81b941c3c0e4e16fca12550b2c8ba70b832e3f023523dd908a510de0802c41c16d63109d0a7807cd621b010590d9c8d9e036f011a55c7e045e07bb2950082961ec60bf88588022e011a50dbc8dbf46cf01b480e220e1e059b816595bf8857e030e96f48200a17f1210a0416422e0422931a68d9e030e81c44166eb7f208028566056b828980a2837db07bb21ec55b54c14b03e6b103d0b11051e080285fc42cb215f82de88c3f030f11008082c86ce53c1a367808f4f5ae08b8048631b505fc61eba15b8098204c004bf066351dfc878503c02902c1b9c8dcf521e0a4081b3c06d00ed421b781c4c0e2e21f0884e10af8057d0306295090c3a045c02db22d18467c10050bf88b0f02c405bd1082c98fb030a8659916ce233e08008401465f30d500fe40efe43f730e0c87708ad7029e0a4080f9884164211032b80cba86c64364233d819fc067a035601ad81ade06ca0697820790b801f56426e40d98200a1269875c104b54810933c1b7e8416436901b950b3410050932849a42b4828980a2807ba43d83052c0f98c388020b21170090c41894497a36780dca8dce037601b481b7e08ce422a0b9a1095285e90259017e1128c84ae0563a155038ea8cf6034a834dc0d84bfa60d9cc18546cf0b8811bad0532093488a6023c8160086e408ce42352117815ae415d024c2371d1b3c0dce038d012a50b82c2820bf88cbf436f236f91b7e8d9e036801b481b9c071a06d78375c0e3a0e5603728108509308495429f10d640b8205c845c72186419ae329a093484851ce6812a542c41ec28584c30403fd02bdc0802c33f440f811e48690c34602cb30b0d6eccae7d15aec0ba0bf88c3e0b7a230bc0c2a2e16456bade285cb0854c0f64c33902cb30b0cdcb41005862a8d9e0367037b80df8071a03900105913ce05c1042f010b410be4322024aa1b910dcc86d006d381c741c3e0e4f5c6f0472023d023bc0f8a84ca02a482b1d0aa023b30de223ddd19be414b839f040142fe21b781b8e070d11e9230f85c3a8ad7029e011a55c8c07ce4216895098296045d1eef0401424ca12690bf88b96057b8854c8588059650f022c3c0b1042d6020b21b390da28da65481236780da40da7056b81b781b8e071c0e11a1ba01c6e04984302818580b820472023d023bc0b8c84a945e3812c808bc094644672227812bc8a9602a50f5782fe2229808f242ca0b7a230bc5b72ae1646d7a2b5c0da00dbe209705fc4320818143f70862c56dd071d9c3ba2b5dbedc1e140f008401424d22bdc839a41412104a15980ad20a26028a01de50ef0c14b077b3093884dc8472214a236780d9c0dce037601c680e5a041642e08162008b821384387238790da006d2037081c741b7e08ce422a011f5095284881d45217980ca2171a08028499424d217f10dbc070d038e0df610b2c8b0f02c40708d082c86160368a36990da40da70374038dc0b8205c645e382f380bf084a945eb81178128c88ce454b309e83492349919ec067c036501b0c1b1ce6360802c26146cf01c340e3837d842cb22c3c0b101c23420b2e99553ce369a080286ce06e701c580e34041642e0816204270870e470f21b400da4071d06df82e395e648bc702f485f88200a17f1103e08a62116a36781bbe06fe038201c680e40422202e0908c5145e847c211a01831161e2138438721b401b5e071d0210a28f82e4413580ca43006084305fc42972297d0c44139a0bf886de038683898119cb7d842cb22d9c161e1966430a96f4824ca1b880e340720048ba17040964045e04a322339152c0dbe46dfa2b1d0da006d202aa01c741c3c0e4e171ba11c808f8077a426541cf8200a1265093485fc5c3b890f05204104b55cfa16590dbc8dbe4587816201b3c06d00306210590dc40dce037e01cb40e600daf037d030bc0c2a08a60210a919532fc84720258011f0178e05e605b382d980b6404a943bd217e15ee023aa425902f58091a8946429281528839e84ca03bc27f2513fe850c456b014b56a3432f94772331e0802849a42fe232fd15ae056d02b2815a070ee243c14810412d573e8596436f236f91b7e8b0f02c4036780da006d20306210590e5a073006d78397c1c1c0c2f030a81858475608a60210a919532fc86694258011f016ce0b6602d9019e114fe8a564755040142fe30614082c8588022e106251b3c06da03901063915ae2f275c3b8e9880b2c8c2e0c19092f43732369c1c3e41810b3106de06e38412d15ae24be0d9ca90246cf02b5cbdb410050bf885964617015f40c188416461f81170c6d4100509348414046f0237c08e20775075721da91dae84c1024aa371d0dc886e646cf01b401b4e0720038e8387c1c9eb8e20a28be7e0b740a1f0314309590b405fc824d215980ad20ad71cd607dc91b8e86e44372a36780da006d206e70375c1b7e2e500254a11510b0c709d7f0c5bd1082c8c2f5c2d04164367236781b8e04985b2b092f8200a12694272870d43872387970ee8d9e036801b480adc056602b481b381b9c0dd706dfaf2682eb40318200a126909d0402b420a0235811bc08df0238011c41cce075903b203b3c1dbe077203ba01dd40820411a1cd2876a82c6101b80eba8a1e02eb100c481f28a66029d014d414de0eae43b121d81806805dc076ba775d15ee0dc74372236780da00704039001c7422c405c8582f0876d0ca40566125b0a5f9df78f1a873344078207003ab9806805dc076ba775d15ee0dc7437221b991b3c06d006d381c800e3a0e1f08b108f850b328bc702dc0bf6828a900d01daec09203b0302f00c4b036279dc331e817a07626067a2a58790cbcc2447f019507996a642158e8550203e03af90aa80bf7465f2331d0d948d974633833d80cfc0d3703610e1ad191c8c2672ff0cae77c5062408b1295850e4087214391216e41b3c06d0036901db50dbc0700037e81c141bde072e04f390284158e8550204d03af95cc0af4f42b5013b451fc12650a900a960290a251979848654718f055002a881d8914be852e4653813b4718e148a0a3205491c5d82b1d0aa0408148b1231580e408d9e037701bc809b009de603e81d8909bd01fa80fa0762603e0e3e075f501c024cc77b909bc06f24ea4852e824ca29f80a7a0a77075721d810ec4b8bb17d28a30c4a3413d4144e40604533029f80a7a0a77075721d810ec484bc02ec8e2ec8068fdce80b605d62018900d080aa3b5e0a740a6f075721d810bb8054c438f0625201aa16e00b72076d422a900fd22c4872046cf01b780e0017204467a15a8098208be10f803ab91d7c876042874037a0178b60855e48760475f217700a1c0eae5c7c21529c5acd645b20416e80c4a359145cb056205633bd084cf01530147e9def09e33e71428681438143c05100563015847e2685b802dc816e816ec06451f9540079eb38df590f04e2ee00a417f1133e08af04efa27fd137e857a08008cae02408e14d3cae865d423a01b1919ec067a06a302079084a14a6800207b043da01ed40f62bdf60f6505fc5fe281e480e9207f003f901da40fc007ba43f6a1fb9399c04551c940a684520424b00467a1b791b7c8dbf46cf01b400da406da06e7037b80e2c0daf06eb83938331a3fd0077f2fa447faa3fd642b2815a07e62ad3e4277031fd08b4ff48ee1420b8133e0580777304015d4104168200a126914fc29615cd78927c082c91031d37812a574d4a73e0bf88cbf5f9c0fe841efc0f7647bbafc287326b001022a8e1dc725029a1148105c815f60056d02b2815a014fc1da8436f236f909e80d9e036801cb40e6006fa04fba13f952c484d006378b6d8306417f1197ebf3e1fb9219280c98064d064f03a9c1dce07de03fe817581fdc87fa422a8e1dc520408be0467a1b791b7c8dbf46cf01b400da40dce038201c040dca3f8003c2a29f8fb34fde046f407c85c5d8fdcc0fa284de05570a5e829e829dc0f9087d15c5d8e2d8f2bcfc247e14399358008b7800aca053d053b8ac110ba83f53445f05c790dbc8dbe46dfa36780da006d2036701c801b5e0de71f98aa5884c1a8eff43e6a1f1108e438bb3caf049943c021f390f8a874c03b603fbc1fcc87d81c5d8795d195c0af7047381975165c86c642c1033d80d1c0d6f5a9d3f3a47f721fe970eee5d67e1430017e1f05fc465fa317818be063003faa66303fcc10050bf88416569f226f818fe1e1313bf040142fe232fd0ae8057607afa1ee50fc88fc643f0a22f808aa3bfd4467a1b791b7c8d9e0368037381c4e198d05a7a19b5b32c91f47e1a857003c83f0e82ed2b0482eb3e829f49216300bacfb8e0ad8c41214fc04c11f4dac39c7dfa91625383216501c8e84ed036a840fd8fbc8bc43c2086f246f3236780da006ce036d01bf01b5e2d8b4593816487ddc899f21f90401420b226f8116e04304a03a11993b7c12b4424181420ede4100117eebe8342b8815c815cc0ae7030101d180ecc07d203f281fa01fac0406020483d790f70bd261f670fa783bec12387d64856c053b83e597d7007e2521b02df82e408af711fa2e4a00dbc85da06cf01c80195c0481148007d950bd43f1e7cf0065d59f4219540d94aee676d13104185a0c7c00fc48fc74ed5aa8f40d7886bd433e019f80d080d6703408345c087829d34248a190c52947e7614fc04c102ee04d4423d61e10490d9dea824d211542e4086de4fc20dbe9dce3e8d85d78176477f41f81175efa260bac3e897d07079a1cd287f083e901f81517c3e81538f078d1cd287d594c781895ac8c1ab91abe86b0467b019f819fc06ca03640d09832ec1b191b1e8cf6033f01af417ec9cd70bf53bd942c6091f40800be2a1f160f9607cb43e60440b83a9c7cac85b802dc816e80e98bd1b1d2d04005dcc8f7c5081a0ee71f1a39a4873703abdef8c3a381d9cf7c60932be38425003a9c7c748a7e02eb0f9110974055e028a817707c7a074c5f2283a5918cc79c216fcf5d60a2a04c102ee0f8f40e989e244312abad96d6216f86f30bfbe0e6a84bc6fff3b991ef8a3b9c70448a66053f014f40eac8ebf425e017647176cc9a0ea207717be30499465f22ef8177e0fce07fb01ff47c3c0fe742dd017583c4a2fbe7bf23dfa07f7af8480f0284bc02ec8189421b886bd433f0d76dc35c29f80bac0bef435ea1af90cfc0cfe06c781b140c4a064943242de190c7a0535053781ef10bb80c6707cf21f190a240f6655e31f5382de3d1b82dc016e47a363fbe7250243214d08a40870eef45677323a5e7bdd06252219040045fbaf4947b36bda8420701310098a079003cd03cdc080a04081ed4af7780b7c1e56197c8b560fa5a77cd0c680d77435ea1af91e1e8cf6033f033f8144e068e034e81b280d9a068103628331d18ee05ec14ef819210f1286241ee081dd90bb2a78e0932849a453f0a51c3c209e270379236780dd80704071f843cd176e0654033aa2a980aaa0f1744a321378095404a9424201174c41c2df8793cf6887b4605d61ea181895cebc16f87e3cf65d16fc07e242eb0a8f40c4a254439713d6854c78f6590ae005d67ad50400465f21758547a3d6a43f403f58080c04091e9b019210c928c770e5c01f897aea077d429d077a4198e86ca467b01a001a1c068a035c835dc17ec85fa52aea87a40b58046208790a7e02ee02bdc6fb6059948b12918d6f30072044bf9a9186e384989ea181895bf44a63deabcdf58165c8b0f02c4052cc395084f146370379970c286d00457836bc1c4e05aa42e18421824ca2fdd7a8837fd43000f5090bb2053a1e9b0ee4d7a560bf642fd2810d09580cf6034501b1843e4247e0bac062545cb057003f403f581f8e877d453f017706fb62a8c5231ade6012febfbe08008bf742b8015c40ae40ae6057381fa01fac04060204bd26835f2a7bc19fc3b940362864883122efd82dc016e40b740b771e88a15c00fd00fd603f123f1d486405151c3b8a684520439281c8e276a114fc29be52c52f231e718f3ac0a2a0b961e810f3e514fc0780477fa1e145342392812190a589724c10050bf8857402ba81df91f8c87e442ee0e1dc2cb417f1197eb9854326019380f0a8fee43fd2b4a4098229025c29040045eb019511a4c1e401e6e07764793a1e5548640a7e028ab91c8247017640a743cd243c803cdc1e4e87955219014547238b8771c940a68452041da842ed2962824caefbc78d4399a1e5ea24d87982f30a08008d8e4364a19f019fe068903468247d520e124277e8f23a0bdc3ca1578a21955ba1c126517ee89465e542f285154c06550563a1528152c38d85c6d233d80d0a0694034c81a7471ba84f2047f8e64998c432f979428cc74365233d80d8c0cae53210625024caf19c158ebc86449b0f2390bdc05f8578a2bc196f46867e067b01ae91b1e06ca033e01b0dcc6c1265197c8cc75b8f81b290bf08cf604b3af12824ca32f978ea0cc7436521b3119ec0cff034501ae471b086911bd1825190bf0895702e6091f865f2f1b919ec06b91c6c2de8c0ce217e20932868e04a3212b9df2c1aa10d54bbec1aad0bf7465f21540156e3bf41e27219d00ce405f852cd21b191b1e86c9467b019f819fe06ac035b035bc5e28868d02e008e250b9a85fd60990499465f2331d0d948d9646cba1b3119ec067c033f033fc0d140d37035401b080d8c0d4f1c35a1a440cba8556464f82519194e04aa032802fdd77c80c1f0613032390c74397f028a8f02c0bf085e902e60247d08e43c1a43f603f190fc88f5f43e12eff50a98099e0292217986994bdae0bf88cbf5cc2a32781fdc87fa43e421f450f6aa37a57cc0e4a0520407004fa8b97d824ca17f1197e8bc702560247d08fc3bfd1cc2a32780f9087d143daa877d1bd410050bf8857402bb03f191ebe84551718a6df45a741265126c0555025a0dc7c2fc435dd0d7a86be467b019f819fc06ca06c781b15cc6c369c6dbc2f582fc414f414ee3dfe4b3486c64364a33d819fe0d3f06a301a340a2ce5f248fa3b961dcc0ee70773205d603128ef3d0ac4399a32b13ba603c901fc00fe407e103f00c0280fdab9d742dc016e40fdc851514d08912852043bb84533029f80a7a0a771d780efe9d7f0421865f2eeb0775c23c01dd221f310d50b744467b01954e3a4ede9091ce9820a74053505378e9800f98b8520f87298f1020b9a58f2188ba84780290403dd21ec10f98ae690f870f2e03f28e6947ef43e99bcbc10010818ee1e0800881677133b6d197d0cbe55df0a7ec0c908bf6435eaa7bc0cfc3b6946c7a433840b8e6943a4c1001081a39a50ed329c743572357d19ec067e036501af40d880cc755dc05fa9db7a1f480fca07e043bea2ebc16ec29c7429d01ab94794357e17ee8bff76cd3b694673019c0327c17ea39de32fa197c9c876cb539a507ef01d240faa07f003f901f840ed20efe56c6217640a7405b802dc816e816ee07ee43f6a14545204244a1da7214f414eeebc20802bae4440f820b80b0008a61d7f0ec7976788ace04bf066351b9c8dcf46cf01b401b5c0dc675dd049a42fe21904226886de46df236fd1b3c06d0036901b881b9c071606d78375c0e3a0e5607270b6e408428c574268830f80c3a3a0d424d2251c73aaba0a42e8891782fe21904760e1134436f236f91b7e8d9e036801b480dfc070406d7839385b720421462ba13b409a2061e03e1a28bc0a60ebbe159c198d46e72373d1b3c06d006d701c940e0aebda08008472023e0eba1718287c342120e2ec248c19045b720421462ba1344601207c35cb987cc823f0245975d00421427681345380411c808f8091f5c5d87c38200a17f10c820416422e0eaa9159c056a0cc6a37391b9e86e846cf01b400da406de038001c701c7c072506db01bf41c5c0dfe071b0233d08aa07b05d598315d187e0c3e030e8e9890a180b6f42db211f80f748b4605a38eae108e438a8123f3ab542e902e985c742f980bba64ee0bf88c2f030b0277909c0051803e62148072e61f0e093485fc4320844d1499e06de46df236fd1b3c06d0036901b681bdc071606eb837780df40e2707270ea080f6089e71d43812a573b03a6a03dd2315d185e09de42700e4843e6432fd0cd2af703eb305fc45e7011504aa218fd73cd049a42fe2190408aa3a6f062ba30fc74c4ba6a04ef211f80952899e05e7015380f8684b15c5d811c848fc17f1185e1d8644ef254a027a412690bf88c3e030e8e82dd31417f10c2c0c2e0b9105fc461fb9b0877f2e9510ac41958434721a4519ec0cff036101b180d9805d6731b0401424d232fd73ac85d405db0c0280fdab9d742dc016e40fdc9c8e028a8130448942902089a21b791b7c8dbf46cf01b400da40dce0376037b80e2c071a0396836bc1bae0dde038e839580dca0e4e02e08e874082cba1f422a8927c095284831693812510b8624654637819a55ee005f03ec907b044f3ba038200a12690bf88641040f811e40b0008a6024a210855b7204d1062ba30f80c3a3a0a0254a25b809702dbe09348cbf44a382f380b92a466466b0ca68200a12690bf884165cfa81251085c048304ef212a5185e0bce022a064fc26c417f108f408ef03e1a29bc73b007ba5cf3230bc13bc84e003e621544195c37443c3505fc43208315d09b00c3f13bd06804340a1a0919ec067e067f01b280d8806c8731b09be5f1d379b6c8139c26fcd0cbf445702f38327e2db90258a17290cd8329a0934890f024281f31095284aa045702f38217a993f17d287c38200a12690b7005b902dd01fb90fda9c8e028a81304210a1134436f236fd1b3c06d206e701b94fb5430f82184267c115e0580297506ce4368a36780da40dc703740789cfb942dd9ba041630704485b802dc816e87080398542b10656117dc068e4348a33d819fe06c2036301b31cc6cc005c4d410010c781d1354efa213c22d42fdd197ca990431281979198e8670060f8c8e9cb1245894e6a0722436901ba1cb242b1d0a0427be6f441006080084811c29a795d3ee605284212b858857b8176909cc32f972e0865571cb0cbe5ba2019750d8c8d8f467b019f80d940cc7455302b1d0a94e28a0a2a198d6003051502230e26971d2391a5c498e4701eeeb9201c94013c109b2394342a48e52c0f9ca3d1027081380715a05995c7c017703c0432f90aa21e1a4354233d80d940cc74657b8b0824ca32f90f8ab85203e72154471b486550663a1b291b2c8d974366233d80cf8067e067f81aa01a8e06a0034882b1d0a2c0a9602932251912cebc1a0de48de746cf01b480d9c0dce06dfb7d9865738d4853781f1570a405350f9d04015c4405fc87f32e441722c0a6f0f893914029a87cd8200a97884bb0998d720d04015c7b01f354bc4198d14dd83dd971f807c452ec21bc91bceb86946cf01b480d9c0dbf0235211a5107c931e0a922b0442ee03bfd716238e5197d0cbe5582217701dfe848106570e32c3caeb8b61c6c233d80d942e7171bb05d411fa03f995b1a92f2198eb8b31b2f05fc4587816200c18b8ad0c980720869f835180a2c293e71ae8cf603632990869f835180a2c293a53208cbe43632363d19ec067e036501b100c4abf920d1a8cff031281b2432ec32f9197e8c9f032881971715619a60800881e433d233d80d00068a3cb5068d467f81b240c4a06504b2f08e70e828bc510cfc065070d7065405eb2f54824d212d848bc1005715417f219beac5a0afa057c295f068a468bae28519ec067e054b06e1978a432f90d148d17467b019f80d9406aa33cf040142fe211187128b8491c4407b19c4507b2917b266351b9c86e846cf01b480de406d103911e438ecb07644e85ca6845204244a1c40a13c10afa057c2cf1040142fe2a6845204244a0278ae1dc165c8b0f02c41c92870f2902d0da404c006dfae468386a1c411b3c06d5036701c800deaa4121b1e06254b2f0de75c30a1b481b7e046a4234a114408bc7446080286f2437aa36780daa06ce0388010590b102cba08008499433d01a385e88207a0c4a8dd24bc425d84cc681bc91bce8d9e036901b381b7eb9b63b2c1d910e62ac411c21415484a3429bc0a6a3dfe08d4845e3a210400424ca235c08d8046d076b21db1486c051502230a408489422ea14d0813c509e0a3c00f218a4100eb884c9026c81d850ebc8ebf42a48154414ce0a36498405269bdb0df3c703285d60312887e0612ab00a42ee07568200212656ffa88d702360e000700e062502eb087e00eaca5614537814d46ff80ebf43b0a14554a142fdd0ba805dc03ab214e83cc0860e4ac31e04429d01765529c1895bf3c10050bf8856e0f13a37391b9e86e852f10b6791b3c06d0036901bc80de006d103910790c09e0885f031189cf96f1b6409bf237e596ffb06f82eb3640983c90c28386a1c411b3c06d5036701c800dea790e43c0870d50aa2baf8cc6ae6d877fa87803c041c350e208d9e036a81b396c4412c511ee1dea0974097604bb812f00ac404460312b7c68f3c21908e5a410010932b7ba4236011b80eac85151bdd83b590bac23053bc505dc5ce1049944a321a3919ecae8e0c481162539a81c810e448d9e03690371c0dd0374e1bd3a12f00eac301f121b0eff9bd2ab6303ab4b6300bacde763f0a1266133c054c04ef2137809c0b10645ca363c4ab9233d80d948d1611de918e09328cbe42a0015040a84054302a201d101d8c078d078f01f481f6e07dd03ef012740cc0de1626122fde172c3765028a8dda50b7005b902dd02dd84e2a07d847d721f555342044612250a408520c07c042eb029bc6edc8a7e14b12af29823013c10f9284d90312976a940c83bdd09820625617904bd05bb8dd686eb8a81902eb03bdd111c373f0fab37411bac07d5853f0a06477bcdd2d22c4872043912a0641b3c06d2077ba371c0dd01e2702ee07761231c17580a2a304603e4a14d4195c0ac74355219f81b1ea6420b1805d50313010010932b6374533015840ac4055c055f0dc6d089008960250012840806080e024e014e80a7236581b91a1af50d7ca48c433f033f80d020d0f6e410bf642fd22f59b8fcc12843b432f90bca8cc74fbb06b98200212656e06846c0237024f8127e0937172f0dc240c92a58005fb217e90bca8bd6035ca33d9b1fc1b0d0d8a867c067f01ae80d7c82066de4248c086e02fd90bf4849945fba8b21093a36f40324a73d40c200b1f549c0d5e836129ef4362432f9086236e742a003ed8464036404e7aa650039c69cf639f10499465f2db2d18ce0649436121b1519ec0cfe033d01af8528610dc1b6608b710a86054403a201d901e3c07da07db81f78093a066003d0a14552e943e9916e4db1d1f4c0fce172fb6409b55a1b090d8a8cf6067f019e80d7c2943086e02fd90bf4b6b743a201d901e3c07da6d6d1cd76c810499465f2150c0a880fb703ef012740cc007ad43d0a289d2e94192539ea06321b4f0da886c8085de076f81e61b4fc1d901e3c07da029cb69c83a203a7db2041265197cb68b1b202150c0a880fb703ef012740cc007a1428a897490cf48cf6035c835dd040c3fd80ffa10dc47b323f9d1e9c8d774513833d80cf4244103c0a115409822d23053787c68200a17f1098c098e04c781ce40eb4079903c421e290888cbc6080285fc426302638131e079903c421e510f148796445f2f3e865fa3f3c0fd207ec07e321ee50fc8b649573021900425e1b7a198ea98e17ed0c6602bc21898477ae20824d216a90b4c8455022a0279c095285590fb2216d050bc1454144c3cfa080285fc42ba815d81f8c8f5f43dca1f910a22c2765b18d8f21ade06c003652bb796a48b6050efc0eee07572d80824ca2fdd6b22360f4250012840938361a032ea1b191b1c8d8f467b019f00cfc06c0036501ae80d7a06c40324a192138f625570633017f40c7c85e50ff48bef865f2d8550d848cf6036522f7865f219210ce00cbe4663a811036542fdd6ba4065e5aed8d81c4ac29df85aea0d5682002126517ee84ba04bb812f0097a055e02b00d7d908d8046e049f080050d848cf603652307824ca32f96bba854002a1815100e880764078f03e980fb40fb703ef019801deeb5de03d0ad77d0d8486c4467b019f80cf4a47e40022fde0a2ad68232b0a0440d1d049945fba32f9177c0bbf05f7a1af919fc06c540030499465f21b191b1e86c8467b019f819fc067a034701b000d9406aa035e81b101a5e06b003242d64d09740977025e012f40abc05601adb22ef8177e2fbe09328cbe5acea15000a86054403a203b180ec80f1e07d301f681f6e07de033003bdd6b4207a151bf829f8609658ca40a091ea09d0237f053f163282002126517ee995852ab871ec08d8046e02fe88c1431f477e021b895860a1a050e050f0287c0a200ac602ae82afc0ac2337e1a760d5a86ace88d6073381d901dbe076a475bad0d16a4c0cf6032ea19e80d1c0d8f4364a19f819fe06bd034682fd90bf4a9200ecb8d03839ae0eae42222d3983a203a7c68701d2a6a48b55743a701db80f300fce07b323d3921b88fde5a74a35dd08880cf603c0a19e9aa3cd4e10e840ec6078f03e980faa87a143d6acf5146fe84311a9ea33d80cf435471aa105fa835ea19f81abe0d8f1a08065e9a9f21a3119fc06b053fd05cc09210bf7435701b18163e86120cbd352603d221d241e4c07e103b481ec16998b4e9436521b3108621c8e467b033fc0d140d770348a9219a6627dd9a1a410050bf8865d4363236391b1e86c84364a33d80cf8067e067f033fc0cf4068e035d01af40d60068d086e02fd90bf4b4fa1a7ca1318131c098f073781d601e3c0799079321e210f149d970e6b8a4800f2c87944777222f80982bcfa1f4c8b5e0932a2d743a103b18093a07d543d0a1eb567a8a37f42f2a10c44880b5360a800fb61a1c07d699ea0d3686954868a468ba1a3519ec067e067f81b280d7a06c9086e01975698c197a09328cbe4250812700e92b4cd032ea1b191b1e8cf6033f01b280d7a8c56697c34c61a2c865e865fa2b78159c2313331b3425435f233f80d8a0bf7465f2331d0ce0467217ee8cbe43652365919ec067c035701ae41aee06c2036301b0417ec85fa432f219c40bca85fd1859018f8e6cc100109328bf75a382235c08d8046d049f83b780808080f03b4a1d79664c891f053f0130468fcb483032f2d23d0d948cf6034001ab810ec0612163f0cbe5a45233d81aee33320bf50d46032803afd133c14a4426c81378f0ac1b191b1e8cf6033f01b29a13419750d8c8d8e467b019f01a8c06a2052781d8509bc14a4426482678146c3afe17ee8cbe5a1d03f781fbe07ba5a2bad18d19ec06ca1a2c81979183ec3c217ee8d77036101b180bf4865e58a68307c0c8c85ea39e90d8f433f3426832ea1b191b1c8d8f467b019f00cfc0d3f06a301a880d7406bd036202fd90bf49d970e6b81fb90fdaa44a19f5814580f86853d04cf0277909b204de052707cc9a070d09068688cf603650d09da14c1ab81aee06c20363017e90cbc8bf758a68c2c8183e1cf40c8d065d54600d8f917b8cbe835e8cccc2fd417780f7890dc46bba1af519ec067e033d0357c1b1e065d432f2d0400f0284c1065703e7909bc14a444cf30c692208b9b858fc100114fc053d053b8cf9519ec067a034701b2867f6a4410248a124167fa8f9e43e3223fd9db4a5d4531aa70e0f021c8c43bd2cfa11b1c8d8f433e019f80d4406ba035e81b1017ec85fa4ecb8735c17ee85fd0328332d865f219750caa331e197c8d770363043700bf4865d432f219c4198e8d974366219f819fe067d03488a4800ca01dea09328cbe42510150c0a880742076301f681f6e07de024e819800faa8f6e59d8a29f80a7a0a77077ba1f010f92b3b519dda33d80d8cceca0800867a06a30910466fabe8e08e8207a0d1a8cff03648c4d832f458c90ad404c10cc6a3bdd1b9c86e846cf01b480de4070006ff0ce050a4a051819c8a1a291a2c8d174346233d80cf8067e067f019e80d7406bd03580974817ec8b1f42bc05e599c5a33d80d8c065e464f88de989b410010cf40d4612e90cdf40922881e4239011d043e01f020f9284de1859a8bb82c633788200223fc092084250a4d2de00b2d30e1198921b191b1e86c9467b019f819fe069406a301b280d7a068d02fd2cd9c66c08f1e45af043111c6211143f2e044603d081ce94cd4cd780f428b5e09328cbe59988cc4c45ae854302a201d100ec80fa603ed03edc0fbc07ad47b72c4182ddc27060ecb05c788ca41269197e8bc603fc21fd10b7c0af75c630cbf59a02333d881c1269197ea9471882274453a200bc603fc22df815ee0b4e445f082ec467c32f90ce2331e14fc0a77198b8cc8516bc126517ee85e54e7a012b00c8c86110a3b0400424ca235c08d8091f0ead049945fba32f90a8607c9477ba2939149e88ff02fe84dd865f219c451848cae0f93054045af049a465fa19750cbc8ca7064f8cbfd151c0f1f03ea01f701f7e07a243d7211186602853d660132d9032807c18200a17f165ce84c604c70263c0e72075a03cc81e211e1c878a42230cba413bc86f246f3236780da02f8e437d0153925c414f40ca03c5a0802849a59682105008e0077203ba83add0eba9c90196da14f596d4cb640ca01d8246f4899e038021c051b3c06d003900379822c464c609328cbe593301e840e740eb607a381ea00f540e7607a781e791e7cb2b6421888e31538686700663a1b290d988cf6067f81a281aee246f43cd05fc465701e81155c3268032803cfd0c1a329003d2ac2b40f4c85be045f0ca78331a171e436f236780df8072003062271c18fe14320bf88dcf437421ba50da006d206d3838b80e440712030622cdc161e0c7f0b6d0401457b82df808aa32814cc6a37390dd08d9e0369036b80dbc06d10467a22dd938410050bf8972056f001b791b7c8d9e036801b380df807040390036bc0c1889c70298ac9b8082c847c60bb040142fe222dc10bc050c430e8b2e8328029d879fcc9110ea007da07e783fdc1ffc0f6743dea111864b6853d64b5325903280f8e84cf0153063b88aae026f027790de48de646cf01b400e0807010298a149108fc0472023d01e09123e868a54608d1782fe232fd64508c9e075381d541dce07de03daa3df9088c065003e4214f4133c054c029021c010e028d9e0368037381b7c198d0b8f05c800ff4b0ad1fdd3201474701d201d9c0fa607afa1ee53928321e032807c2829e826780a9832111902a66351b9c86e846cf01b480de4070006ff3208836f236f91b7e8d9e036801b480dfc070106f38148113bc84de0a31171e0b9001f91615a3f1a62323130189c0c530088c30e718f38c4d863ec06500f6d06d45c8f31f403280f57985a0c4c8626a31ea4b8f28bc5207e8c560315013b4acbc19400f8ab0ad0f8931ce43a101eb51edc899e02a60c2d0207e31dc58aea3159823410050bf8a3a104ef27841187e09be08b1240480e40841646cf011f00e00406a0800849945fbac6e908900449044b01cf51cee899e185a040fc1d2c971e03a62307c0c241e4c42d0233d86b342fdd629a060d060f8c5bc6318b198455701378633831a54268841751b3c06de037905c784bb087b2521b0c2b43d8c40fc13bc971e037921ec91b3c2a3d118fa18e8323426780a9830b4081fb15d824d23d59133c30b4081f83dd9615a0f7742df011a908d288a7481905fc58be03d59133c054c185a08e84207e0f7644ef264c5615a0c3f07bba40480b7cb62e62e807ac44cf0c2d0207e07cd4b8f0c2b43e7432f90caa0cc74365233d9875c100109328cbe4236011b40eb8875e44cf015306168103f18ae88e840ec289de432a813643be4331e155c04de04ef21bc91bcc8de746cf01b400da406ce037e01c800df4072903848992456fc17f45fbc10050bf88cbf462f018c40f6887be42230c4e5133c054c1205013f10df286fa46cf01b400d9c0de6232b06501f1f053d053bb134832807c083280e7e8328032b87bfc194075fc464836f41005093488970226011340ea4073c439f2111808cc86de46df236780da006fc039001be822c41dc242b2815a00a1284ec13ef0401424d22b380ad4056c1883a225c089a0752039e211180ca02369473fa4589133c07204fd309f79881b0f283d6a1118528e66360bf88cbf462f818c40f6887be4223066351b9c8dcf4ec1236780da006f9037e840bd09da142a088c30e7331b0cc74338019c40c8c99390bf50d770361019193c4873d21b9c86e854a3836780da4293d1ead0499465f21778177c05e0074f83b7c0f300fb607e703fd80ffa0f6647a724371088c06bc435ea19f00cfc0d6706c781979618e29470cc6b0c5829e819403e342fdd61680fe7460f8184859f410010832082f13dd17071b1f04e811bf829f80a2a163242ee0631426a2978e486c76a6133c277a17ee8c1f0309091a03234857c32f42fdd197c9dab551e835dd0d7a8cf6033f01b281b1e1d3b4663a31dc8ce423bc179cb1e6113c257a117c05bd179b2f9f8324ab6c10d86889f433e0684983aa123860e030904fc32dc296c7223580eb00ec7076703b780ee20ee703b4a130460f4075c5838a14500b7c251115a6a29980a721085075b247ad723c41dd0d848cf60365017591a2cb631837c10c4088c23931d6d1e260ed907345bff0efe439b01d581d5c0eee03bf0b70972ec23580e680758076383b381dbc0ed643b4a1d59494c1d720ca290d6134e10860c4a305212b0a14e80a72073a075b03bbd601423205a930bf7486e23d390d7a86be429ca0059221040092e306498200212650890044908c50499465f2150c0a880ec66065051403d6a319cbb34100509309bb546e3a1b990afa0d9e06d381b381c3e041642c40598824e819804dda1e860a728ffa0bb82baf024c26ed50b308dc746cf01b380e40040142fe22bf80afc041642c5060c98069958820021265197c8ac7454b07414198e8654032ea1b1919ec067a03470349c1ade8b7a143c0a1f0f3d068e467b01b097cf416e9172c17f1187e061e0a63052451d606d982be8659916ce2cba0802849a5219045891fcc872043912391d1b3c06d2036a81b780dd006d40234a11a908b8045e2c6f05dc15d781261551891921b8f291d0f4b09970633813a9191c850113df0cc7431e0319c64741265197c8551026d0be6434b08cf6033d01a741a7e0d4603650be050a2c2f7f4697219f80d540ac7454b02519198e8966031e0a0e86bba1af15ef21af6093484a957b82156418de7dd2197e854e056fa2ab80ab004f40334a31bcc9942dd80baaafce3dde85fc426c8143118fe49920ddc06f9526f0dee46f7a36780da406de036887958825c8ecd142e8c7f139d0588374b05523c3509675e4b081e423a0491845385354235416f4b8fc16e88864be617aac16e45bfe9de932b104da5f19049a437ca92c11b3c045e3c750a2617c725650b8f427595c90141209348dce2c2b068e468f2347d19ec067c033f01a541a8e067d0350014597bfc34fc1a8ca4e6080089d64fab0149940a004245b9b0cf6033e019f80cf40699069f81a700d440d2e5ec9049a465fa37380e5a21630953049a438028634380c12691b9c0704171f04a982002132809d49f4c04eba20790830082f1737a27b9145c84da13cd043102228a4b0793411544fbc18f00aa80ac7433aa7778354422f91d9c1e29117c23b3437e236780dbc2e604234210c4113cbd0e11cc251a0994054904eba1a55328c1a5a0934845511bda1b7929aa8d9e04a392b4828aada8971605b6832229c38dc4a387949687ba8200a1269179c04a9422f02339475488a605a38105910bc16d65bb2b8ae5ca0bc125e0ca8465e2905fc465fa1828182c0c5e062f818c00c62075103a901dc80f340fb7060786c054fac35d80d7a8e1608008688034501aa00d8c0490448fa2b1d08300475428d0189432f41ae41aee8e160952845405e7023390962845c047b0416975ea12f05dc68a66176f012650c500f46453b83e59195c048105cfa35bd0d708cf6033e01a281aee0d1e048fa2fd90958251a19ec0680021e246f8314014e81e8caec7576e28e353c38bafa5d9685ea05eb03f1d38ea9c87067b01f890d000461021e014545204243c11b70912847803e5a0bf48d77467b035bd193c2fd91aee8cf606b781b28197ca314065f28bdc2e6c2f5d73bc1df53c1c2eb9428a9e0d9750212e812ec0977025e82b1832b09005468f233d80cf8068306b301ad40bb82467173803f1d0fc49f4b431a01908113e05ad45f38b3f831403d1909820b9602ee0b9f05d248bc71749a8ca50d948cf606bbae8b97430f5e85fb235dd19ec06b403650919c5cec3f1e0bf49e2405eb02f5c390e8d1248ce1351158223f1d09e09e100e5c276ad09b21ccb0f71050e050f01ee13c223d7a0b18a2fa11fc173a197c9e1d4663a19080bd816b6154c331e16fc6d0e099428da0c242fde484810060802a3d245bf2e2282a89e1a8200a126908a808a60254a1059155e08b6097305bd2e3b05d5116e1cf582c60b9645cb0adff0f052dff0ef92dff03c281e0c5b1c0eff45bf0b92456ca3bbe0802849a44a38117817be23aa51fe88ce92192b0494fa0400828a2d8b822a1d06822a023bc179c1f9c424c215a4ea3c2898b8f412102974335831cc2c385baa165a0b6c8c2e256b0b7e057b88f490b90916242bb05a6430a8639828a05c8108aa0dbe4ecc0b4e8aca07168200a86fc374c1662080291eb08b1211a51c8e845c3f5d10b1084e1ba68243012112a1416756ff41005125e9b5c442f0367d162e86d01c2f08a6023c90558200a2bdc575e059642c406d71082c86e4423c81b400e3a17220bf8abaf023c887810b2c8498523182c3c20a88c2f2de92d8e02eb08c8167bc10050d9c071634c70479057f085742e4410050bf8934508428105908f20afe024c216591b8e86e44587836780da0060c438d01c740c2c05c10b912a3d218508a61211046a8386a38791b3c06d20367037381b7eb62e16fc057d04530ae9c235412690e1a8e1f46cf0369c1b9c06e60e3e84a982002207926dc21de0800882e023c822980b00081e4210a1324fa64b6c95dd410010d8486c4467b019f80cf40d2e432306d00e4d05fc4617830b8210c19a517bc0658063f06788218895711924192543129c9a0d8504524a87040142df2b4882df2a8c822e08ce8c98a1bc91bce86f446cf01b481b4e0dce06df81b9883f437390dd09d9106cf01b480ddc06f2038681b440e4404f1427822cbd48d4057e057f04d882eb22e5828aaa8485d721f8824d211a9483c72c20e4006f50200a17f109e0a40009e31dc246d52d490ef12d7c439c087e05a921cda0a282d4c14c78183443f005fc43be01e080f0a0783077fab53d09d02d5d42188971045a20efe4f1929cd40d9c86d446cf01b540e1a0e4703062b5780f008b0f47d12bad372f05fc52b0aaf2058280535053301de90f008ef644cf0a6844894060c427089de95d28eef94e1094692208b1e85fba123817fe2cf7567c210c5696c1269197e856402a702a780952866942f806788200a1b380df8041644df050c8200a126911bc08df076ba1d750eda8ebe42608145046f69f9809292d2a42ee0b4403b54ae95694417703f94b441686c10050b88058015ef849482fe21530133c047a14ee227fd0df286fa46fb236780da006d2036701b901bcc070204ef2973c187e406a17ee8cbe516e2d05916e0af200c92863212c002fd90bf48bc74aeb06494324296000bf4a2d74673033d80c200c1f0fd501b18196c8b970b1b255c4b2d0401424d2b330597088970226811381d2e873c55e38b3a50862255c02220e76966a2289c4ac2abc8029a839fd0e82854c023d0267813ee86fa46fb21b400da406e406f301c08125c89de42960a3f873b2afcc0e948af702608145016fcb20a098240aa0802849a446f0237c08e0075d55e38b2ec125c86e4436801c04597c2ba51d6f2bc803b0215310f8410c44ab804441d6f2ca6164ca3d9d0fe8abc71657a10c44ab804441e9f04c1028a0115457902c1407c721fe108f405bd3f352c9c15e38b288574a1e8a09822bc803e0a11e809309e065409043112ae011103d1410050bf8ac7442ba015d815dc0fc647afaaf1c58ee8a2702220130408aa2c8242de81f91575a2bde05fb21f09178e047a58f3046a46df21b401c4e0b4f45a7218c8178e1cea0c930498524b0b8e87a3aafcc4aac1f86080285fc5624a1318131c098f03ce81e510f10ac4c15e38126909820514022a8b14d13bc86f246f32379d0de88d9e036801b481b4e0dce037d036fc0dcc1d8344fba24bd12dc844a1e1cabf310e423c990a6c1f9c423d0f1682188957008883c3a57902c4442188957057488c9257fe8a7e028aac3e820b213d0115e27de09821351161a01ec51eae847a024c2b0500dcaa8c40f650401560f01fd40f88847a02a602678093089de52b0a14d41b8e86e443e6a36780da01063026f01b381bdc06fa027a1635822a8b04d08f42561429a83dfd582807c542de8afc92a7ca8f4eb9c10050934849846e3a1b910dca8d9e036801b480d9c0dce06d78375c1b7e249f0233212a5116c041644cfa4bb95d28af1c0f3c87a555f8aafe1575a786209820514022a8aec4424a849e539ca50e08bc7e4a0802849a43cf21e950f4c85bd0260814502096a5110842836f91b7e86d003690375c0dca249f48ab0483082d049945fbaaeb4547a0bf642fd219250c90a9f64ecba12b0095c239a467b0365d0c220c1f0350819f80a38851d43502bbf8537a56185332561837921bd11b3c0da70367037380dcc926e14ce28ba0d8486c5467b033f90f1c10c44ab88e2e19cc192217ee86484e3d8955c460018fa4aae192256ca24a60f3d0e1f4dd92ba086bba1af919ec0cfe036501b14e3dc36fd2116165a0a7295860baa8b460bac806217ee861113af232b09310401424d217f155f42a1515a00addd0ae80575074703b381f4c0fce07a3a3f19165e8a1f05bf08f1c0e1a8e1e47afa36780da40dce06df8663408d48469422a0902c095287e4422e816e40f729b0a031e87891189c732247e80e9603fb01e951f5c0ed607f38287c56bc2b6742dc016e45698aa1042600902d5464ad900c500539569b04ba025e065611dfea4670ea10fe68533015b056982b4e4cac21a4519fe1dac0366075083990995515082955c0f62a9691eed1dac02eb25618200a16e00b722a105546286fc0e1a8e1e5205a36780da4a6520cfaa8460802849a465fa235811bc08df02388399c0eb20764076783b7c0ee80eb7476ba287c15ee23d24386a1c391c3e8d9e03680369c0e5a071d037308f850b9085e6064f819a519be2b154533015b0092a0eae558b818a00bb2197a197c9c880d8d04004eeba12f00a70062802ec819790d8c86c84364a33d819fc0cff033d034bc0d1a1b8948e904e8028a8abe855e4840142fe21318131c0794550789df8200a1269112e044c074ba2df847a4908c119f0401424d2a85455368414046b0237808e20e6703b203b7c0ee80412076ba2bdc47a4870d4387238791c3e871046cf01b400da40da7036a8377c0e40071d072b036fc0dcc06f511f0a1721178e05e6064f8aae00eda85b91560a15b014fc1720075721d750bb20a1e54a505fc4278a775d0c3205d906532a949133c0a1e0ebb2ab50eeba1765556417f10ad80a77029e85c78194c8603030c8273c4efc17f109e284f04eeba186409b2053a0306226fc09c20ebe43b1232b80aa2048114f824c08294c100554620e9603fb03f181f5c0ed607f38aa081fcc85be154621c351c3ca9984817040142fe216650b308afe02bf02c3c0b1052be14fc04c148cf05b9152ca1438143c0ac602b083dd90f628625065f2a9a8528e1e104cc6843cc49781e2446bba1af519ec067e03650363c45eea64214fc053d125e01f11547a2a6002fd2765d19ec06c625af0d77435ea33d80cfc06ca06c781940e9dc750832b02a514533029f8497806254ac306253f73062502eb0a8fd0c7a0f765522a1bc91b3c0dce0cc684d4443f03bfe3bdc1e1003e6a1ec50a6a1b48408b0625032421b15327075d60802870d470fa36781b4e06ce0373024bd0930842e2faf0b7e11fa28f49478e0e8e076703e981f9c0f5f4386a3879143c0d9e0369037381b7e198d0234a8d6508bc045d03f221ee50b72063d0da4078910c4a73220bf88c1703ba88fd07f7431394fe48fd07f3478091e942fdd197c8d77435f233d819fc06ca03628331d0c7871f209348cbf42a282a380f5ca1f00f8324414b8f045c29671b894ab929f602f2a17e90d74867c0d791fb2370d24bd197f042308b5060c4334a31f90abc14e832e432f91aee86be467b033f80d9406c514ef0cc792ad85c18200a1b380db47d360a7404610627810f14dec1550282c14380c78192246ea86f9437d236780da006ce03900379846f89012538686484288043c832a065d8acb89de865f219e90cfa8cf6033f035dc1b2e8c5608008bf742b8815c82c6c14e94e0423f817ae17425254299a533b05da47a70bf745ffa9b39178971e82aa0ac7820022fdd098604c403c32287c274c87bd11fc048014d2a100109328d77435ea33d80cfc067a03470345c3526207a45ae8cf60345071e124bc391d487886d5036a237c85fba18942612191a0d8c9f2752df04c006cf01b48437e06ce06df8105908a211aa0c4a197617fe2fde3eec35de0c4c0b1f458f2a62116aea5f217ee8cbe458fa2c790c38297c4673018f90d808cf60345035dd2aec10010bf49f9f46bba10a819ec057a31cb0d5f4358219f819fc06bd0346292186c7a1b250cfc0cff035e81a35490c10050b7c171e50bd286fc0dbc8afe374b0af7520104015178876443c2086f246f32379d1b3c06d0036901b381b5e0dd7038c8a52c082c88b704df011993b7c14a444fb12b484cf9fab824ca179012ac16860dd09d91436901c888b14814149648c344bb0a5e20379243f51afc1bc80da2072208b11e43828b0526902785e58fd6a115446f6045e027a095093264854e125c231b84d7c289925cc2dd80c5295720d8486c44362a33d80cfc0cfe03470345c0d7c255d0bf524414abb06291028247c82fe22bdc0bb8047a024c2371d0dc886e646cf01b401b4e06ce039001c041c3e0e4f0ed42165942ba0c3e0b7a230bc2924106023ac90d80a7a04f0523504f18367290e8368c1005093485fc42b60159414ee1134436f236f91b7e8d9e036801b480d9c06e206e701bb01bbe0daf071383878165c8588058781059091a060c445302698084289df42e1823d8139e8b4e4254a22f90b5410050bf8998d4260037390dd086e95205836780da40da7036f01be40da206f80467a117039ac8416426a815f40c188b0f165d1e05226908e73caf0cc7197d0cf6033f01af516bc313c3f041fc5088c1ea609328cbe4251015040a84054302a201d080e880ec603c681f480fba049d033001f0114de28901451a313c0c5007d543d0a1119376ca268514085d6505707a15376aa26d16ec04460fab281946ff050e050f83db90f428aae026f09bb50862237f42eca74282fe2189050a6283a426c830fc510a850e050f83db909bc1e864f922819077baa1c40f42a87448b121c810e448e4746cf01b480daa0dc7037401b503c4e97920faaa6db425d282a8200a12690bf88641027405bd1185e0c2e026085ed40c5a87254393239391b3c06d0036901b381b9c0ddf0390036bc1b7e176e020b213992ca41fca422e84360210c2dd84e2a07d543d0a287c50960ef74222a842825e017643bf086a84355233d80cfc067a0dc4a4778260844450dbc8dbf46cf01b480d9c0dce500727b142b202b38155c0558055783db90a1c27c9140c83bdd504e07d545d78a0a9099a4e620f429632425ea6db82c60a0680f429162439021c891c8e8d9e036901b541b8e06e8036a25e4940ba818825e260b82472813825e877e14ab89fa90d51281142eb27e593ff236780db80dce037f01c101cae0a2f1401014c1090c27eb46dfa1b480dca97920bf8861e0c9522edc32d417f10dbc0dc712f225cb01b9e86e8436801b480dba07050396037f8145e27eb4211063900a60861e0cb50401420b2594808cc846a42df0460824d232fd0d9c86d146d3278b81b3c06d206d381be40e3806e806f781cb81c6e04a9427a019a50b8227cc1235a327c0bb808ef05e78b8f82648132849701eb6086227c2539a81e854ab884bc02228ef783eaa2ebc4ea00ef751bfa7b9867b019f80cf40d5f4b8f05fc432088db10d9c8d9e0392818b50c0618ba0bf8864113a781e85143e27a042188957109780ef7422288db14eb486ce4301836780e4a18b60bf8a77e53c9077e14ab886a8467b019e837120ef7426089e390bb8061e322704ba025e03bdd4f021e3546cf0371c4f0625e446e7a1ba10da006d20382837f8f19c367d3c72369a0bf8861e030696f48200a12690bf8864103eaa2ebc4ea00ef753aa212e84eb486030617830b80c5a872543932393d1b3c06d006d381b381b9c06fe0382036bc0dcc0a2f0b7c214b9090804860493012a5082c8451084305fc4320818b92de88725430f1e868efc295710d509f5840a104bc4c1504e813a389c404e002733425d0789c4c163bde0862273503eaa2ebc46fe84bc11be2367d1b4c86d006d381c141bfe0a2f052f214b9194e047e46e511624a569e32938809c004e4009de426489c8922c487204723a36780daa0dc7036a097901dee84bc02eca60983eaa2ebc9cc417f10c8206f2437b236780dac07200f1aa1ca022c4061e25d105b802dd02dd81f5ca4320fab050e050f014401edc87ad4557013784e00198d0b192315822c4862a03902565c1b3c464e0bf8864106e72373d0dd08d9e036801b480de407250382837f80e4409de451784588185e0a5e430f0c5792f1099c80faa8b761368a138409bc0f6e428709b801dee84bc02ec260a8f13858c9097a26d403e022ebc189e0a6f0efc21aa90cfc0d8f25af05fc52ec24998379413c10de48de6437a236780da00da7036701c100e5a0dd7038081b98331a1632425e814404d2e849a45d78313c4c140ef75228a9a884d64854d0254a12100a5c851e092926b0023d04948200a1269124c04840243012a5082c84d10292217080962889e022b022b8b9541269197e856402ac02abc0cd284a944770125114ae06510a4307c0533f83bdd48a285d405378313c3bf086a84354a35591aae8cf6033e033f819fe067a035d0343c0d8a0d7e12280192545982fda0bb0043a0537077e10d5086aa46ab233d80cfc0cfe033d0345c1a1e91124be40ef7425e066344be226044379237991bce8d9e036801b480d9c06ec037e01bf80e0807200396836bc0df40701039201ca41b7e07091305a1438143c056107b721eb5155c04de0ed4817644c46854c04cf02b7d4c7605fc465fa19040c18a62b4200a17f108a408a7131481059474c88b7031014078200a1269197e857e0329030d90a48866a023e023dc0cd284164254a33b8116e0488097309ff433506388200a126908a408a7020b21220254c100108028a2f0f1aa14b9194e047e0312819750d8c86c9467b033fc0cf4068d02482247d08e40418040f21088082c899f0229193a82ec8189417ee853a0efc21aa9400a355a09e29dee02782976009920f6e4270013840f80850e0a59829b83bf087ad4354a19f00d380c6713df1e274bd905b902dd01f611f5ca44a4bc725e84367236780de4978e4bc686f446d381b980bb89146397e13c2080285fc46e721ba11b3c06d2037901b440e4423bc09e305fc4278a13c1365c84d2027094ae9220891403c283bde0802899e04ef21380082c84780fe6a14b024a48b282004289c18ce1eb64b2c25a3116e08b444b7a192609328957152f22e512c0078904782078052b0a8e2c0f060eae03c281df80ef807360777a3bb80f040efe477fa16f814cc053505378145448640ef65227877a886e21e050d7a86be433f033f81b1e06c512cc8649829d065d85fba307c0a74197a091c258e486e21af50cfc0d5f02ee08b2c7ef48b4445b80649431908b944ac28a661162029bc4b000bf642fd22f1c464895d617ee8cbe46bba1af519ec067e03650363c183e0cc7432a0cb682f50741509540c671255017700fac0fdf03f6a1e910f8687ee43d8214540b7a04c102a60267808aa219013ff0cbe5022a806147ba722246f012660bac92921b4e38de21fa375a46f6a4a5142f19cf197d040142fe215d00aea25501ebf08f7327f25461f8d05bd1288844d1210a0dbf4fb081b481efe86e548a305140222a418863b8648826a84218200a410c24d410050bf8a50c42c402c3c4a4a84c00cc6a902c1b9c86e84374a36780da40da7036f01be40da206f8020b2114815fc08cf42cca708d0c080c2f39ad0401424d21904498c25110254a229c08d486de46df236780da006ce06d78105915fc08f610bd2108509aa18b21b9ca4cf46cf011480dbc11aa080285fc4320893bd0980198d5205837391b9e86e84374a16590b308d9e036801b481b4e057e057f01c941c5c06d10389018b1082c8c0f030e81170166e16da498c24e802cb23879481686d2045393c88200a12690bf8864102bf02bf8499e04a94453811a90dbc8dbf46cf01b480d9c0711038b03878082c8598422e018b10c3a05b646078b378200a37390dd08d9e036901b780da20469422e0416824d21c951c9c8d9e0369037381b7e04a94453846a833423e782ec8eff82c0042190e421bd845f0468828a0229c4fbc17f1197e87200396818310cb219a60df286fa46cf01b401b9c0dbe47d3074a474ba1cf1088a830a15ee854e24c61b7a197ca49e124e219800a72926a08b0858a21b8853936930539490b1e2748a31df84354233d8fc0474142fd41b910da01c760d2a8d2e467b019f80d9406bd036208e6832442fdd0d7a86be433f033f81abe06c545290cbe4da482fd90bf4a04e51d9233d819cc444e0bfc2fde1a5c0d5f04eba275940b4100208008d17069701245092089d744eb21070fa7c12650d140d77366105e909730a6f272d04014b3d05fc85ab858d82df1b438c7d844d10b7a82f20802849a48b1217700e4087224723a36780da406d506e381ba00da81e270254a24bd093084832faf1f89080321dd080105fc521e091283262a1e209e106f246f3a36780da40dce06df9d008463a8e451c5410982c34586c2004100109208b1f42151e87839021c891b3c06d2036f01ba0e8042df9219417982e5418544ffc19c032ec10050a2a044608b121c810e448e4746cf01b480daa06de037401b50331a046a4850a410836f265b91b3c07110b390401428a011a908d28452045b041685bf016590e1a8e1e46cf01b481b9c0dbf3a0f08a6082d04550b90215a84fbc1178254c8ff024d42bf808f809a702290108529ae27fe080285fc4c98a13c109a0099f2cf1062809d508a63e9d070d470f236780da40dce06df812a5331a85be47a48b7e0386a38791b3c06d206e7036fc331a046a44531b968cc69fad82de23948333017f10c140c1603a901dc91a341005093488de0238a1eb865f21af50d7c867e067f0363c0d8a0625032ea19c0324416f91b5c2df8dfc41c350e208d9e036a81b380e4006f547810cf6033f01af5021c2df815ee045502cca428d36f81c360a748e62080285fc428a864c509e084e102701c9283652365d19ec067e035081a80e75c2898284c32f9198e86ca467b01b08189c7ebe1b4e1c0e0c6a75da09348dce0376012e4254c12691b9c07040254a2abc298c1bc91bcc8d9e036801bf80e02051846f50cbe4daa05fa82ec81895022c665c3c88124615ee16560eac85383f2f0400424821245109c879217ae771e088a1c8e1ddf0b77118d049942fa9c768248a8e10248417942fc41001332e08fe040f2239885ec111077bc18987ef478483c247964200c22f8fd6c1530133c148209209c7804b38946822a89ff8657012040cba84904364a33fc346c2eb8090287be3cc81006161c1662117c233e0802849a444b811341cec8e7f439e2289c133c054c3b890401424d224bd0930847804771b7e8200a12690bf8857402ba81d200ed007e147e323d1d165e851505bf0428d0e1a8454303505cd45cf210a82c3484dc3fac1895191415c01d1e0ecf03c883e9c0fcc0fd603f023d191f8e87e2453f0177015ee21e04386a1c391b3c06d006e701c680e3a1e2702e082e3908f208ef379d0cbe4da4231582e6a1950e3ac11183f047238088a1e92463a22fe116e10c286f701bf0fa84100109328cbe4236011b83690230742b1017e917ac331e1b9e86ea436801b540e620e5e3b8d0dc74373236781b4e06ce037a1b2e865f2331d17ac0654032ea2e793c361b1a186e061c173f0cbe42b1065610d1c8cf60363019750ca8331e45e20469423521174116e63ee0dbc8dbf46cf01b480d9c072006f39e438ec887658331a412e0bb83bbe0bb81cda221886c24362a73a919ec0cfe02f221e3840f28b544a341b090d8a8cf6067f01af80bf48bd638eb04004241012d508501742459005fa435ea19f81abe8b2e43d2231e32b4457222be1f62163d0bf745eb07ea839f08a520802849a44138105011bc08df0238011c4094c094e03b901dd4449c0bf645e3889d9453805fc429d014e414de0535075723add0ec08762428a888f1088804c102b2012511b8e86e646cf0369c0e080720037a08970297414e80a720a6f029a83ab91d6e876051498762888e0b1f82fe219040a2a04440260812511b8e86e44373236780da00da7038201c800e0206f407278458844f8053044ef2187809a4315e0bf886410270813b418ae86160a45053a02fe23ab90982049646e3a1b910dcc8d9e03680369c0e080720039681c740de8225b053781d810a720535075ba1d890a2a0444027828788278c17f1197e8a6f029a81d810ec48b8f4328819480cd2860c42ac030fc297435dd0d7a86be467b019f819fc06ca06c781b140c92864845fba32f9198e8670060f8cb6822a81304fce417504438075d4da1088d82ae6810e4468053a1d5d05fc4260814e414de0535075ba1d810ec48444028a812511b8e86e44373236780da00da7039001c040de80521451fa13c10c32878609ea051410fc03ab90982220e429c829bc1d6e8760422202678147e9e06092905fc50f883add0888049446e3a1b991b3c0da7039001bd009e09931426c813400c189dd2027083af90ec485510e65204585fba14e843e68cf61003a04386bba04582e6065d8da4a04584cf0a3f824827e7d0d148bd639010b8e457b8ed7824ca12b40b3c17960d221c78128d041a103d06be375d04d20270860c857b9fa7852fa7524380421b8e3fc13d04fbc17f1111c1dd746e3a1b910dcc8d9e03680369c0e40071d037a0387c0b9084f1427822cbd0c3206230c1904e842db0539053783add0ec0888e04cf0775d3c0c28fe0b10045c211d040142fe21318131e0f1e03c881e510f300f36060701304189c21ae4cac25d383474860d16ac21a50793244310d848cf6033d0814108ec861d113c040045fba31980c9286c24361a1b1119ec067c033f019e80d640d67069702cd80b408c27057b07d3040f412690df286fa46cf01b401b9c0dbe42e106494eff85a0832081450088a05be4305194042dd046a46df21b400df4072904fba6579153c18e2093485994851a1c351c3c88a706cf01b481b9c0dbf0254a1178234c77cc3cb416744080062842d305b2097305d64219061d061f850c824c224bd11de4836156c19a60a9c08ef05e704b189ca051d8637060c82fe219040b2c8599461f01858316432fd0e5a07303b8d124b3c4f044502fe219040a2804c1022a82df82e4086de46df236fd1b3c06d0036901b381b9c06fa0372838781c9c1b6242cb216650ad00c3e1034062c8587016f02cb417f1197e8c5e062f818c00c62060406079c8286cf1df48200a12690d9c0dce0376010593ec812a60f86847a09310dc74372a36780da40dce06df8119908b275aa0d8486c4467b019f80cf40d2e06afa1148306231b84ffc77754222275a0a9c12a608008bf742670309c32a4207a093285fc465f283bd177c0bbf03cc01f941fec0bef4da4a809808620fde43068145009820b7e0b9022bdc0dbc8dbf46cf01b480e400e1e030621665187c165a17eea06605ff032f9412620dc44bb8732132b0868e4348a33d819fe06b906bb81b300bca0cc746730bef824ca2fdd197ca0ba467b01a540d5006b906bb81b0817ec85fa4324a19210bca8ce60257017f40c220cc74563a13a91b2c8503033e01b04fd042bdc0a2804c1022a82df82e4085aa4ecc0dbe824ca32f90d5806b606b781b280b800cc75051a81340bf486bc435f235f90cf80cfe067f81ae80d8a0d5702f2a1921095c6d6217ee8cbe45fb273a80d7a86494324271ec0cfc0ce60338031d81a5c06110fa6016182e6c1265197c854102a101d901e3c0fb7024e81f5515ee20800563a1aa51aae867c067f81ae81afc05e517ed05fc425d0145008aa044505bf05c810dbc8dbe46dfa36780da006d20367037380df406e5070f06d890b32859642b4030f82de88c6e061789ff9020881100800867a1028081590d88867e06970357c3bba89d6458fa2c7910ac041d103d0bf74324a18440c201ddd4caa0b1f8fab8400833e06ba836501265197c8cc74dc3233980ce804ae0b0c06489021a33d900c417e93fd271d617fc2fde08008bf742ea017700c50202d42b8815c80fa407e503f0216350d5c8d5f467b019f80d1c06bd0cac1fd9824ca32f940488bbe05df83f7917de9b49421c9fd182002802d12ec0977100aa806119ec067a08ac0656c103c843922bf0bf7436101b18985432f90faa10bd4e6421a390d228cf6067f81b180d986d3617eea00003ea87f650d7a86be433f033f81b1e06c526150c1f0c931fe30ffda10e436921fe40bf50bf7465f27f440bf49fed467b01a540d8406494324233980c220cc74dd81ddd8200219e8103c84353fc90cbe4673019c40c90994b0cbb0bd63f610bf74f17a77e10d5086aa467b019f80c22067a06971ddd85fba17e917ac1cf80e3aa192519ec0c1f3f6d040046bba6d2519ec7ece0a98053e04d38a3f822004668200a17f10dbc8dbe46cf01b400d9c0dee039001be8082c84f40306222bc09aa0c6e32bd1cea3ae705fc4fda8cbf8363065e8326019382e4410d4c72c179519ec1ae639f01fa50c93167c082d05bd022a8468822014348e4006ae867b019e8dc0c16f02ccc367837cc2fdd0c2209d74fc0233d834ac17a831f412413cc217ea113e168216fc0445024c211a93c0a1b9608008499446b811b0123c1d5a080290850234a1b791b7e8d9e0369037380dca092f4bdd8121820b411143b4c12b82f2c36780da00dce06eb995085fba32f90d940cc74efc279190d548611033f034b84ebc33d8365411143f0413d027f41548527c1005093484984497a11e411de048504871043824c224bd08f208ef36fd0af736c51e3c0bf50483045f84b982c2881e824d21b791b7e8d9e0369037380dca1b33095305f009730cf60cf504353bb3040044eb2106427542678ea441528563c36786f74279c285410a440f4122420b410c020b464d8200478990974097604bb812f0097a055e02b0015880c4a06494361233d80d1c1f3b47531df9820027cd9102c081703a89f268f9923abc0f1a0f2e32b104004f9621d980fa40406020490058f9523edcf9347c990ee20ff63cf10cf60d1d1f21475383b9c0fbc07fd3cf10400424ca32f93d0a84a202a00150c0a88074203a203b180ec80f1e07d301f680cc00ef7431281925321a06c24361a1b1119ec067c033f01a380d3a0684034e01a881ace0d7f06970357c1b1e1eee453f014f00a7c07a143e4a1f013de484cc04eba106051b41001103c89b7026684ea820022fdd3db0858c0222817703da8992a4c6281e852ece101d4f5f019793bd805f6040f2227c3d0885a242128309c27541f553da607a142221e928f479ec68200277753d98081e421a816100af041ce0800843902bc820d8163e85f60b451e9742c6064a93d3a07a14bb3840753ad684004200a2fdd193e061206130194013ae84ea43e021364084a054c023d020793c14049844178371d0dc885a246cf01b40178e06ce038d01c74171e841642e0a16282224090e31b5051508f584d4424c499314417135983eaa2ebc0cbc9e9103d0a1454b1942fdd184c777608008431022281f55175e0b1e458fa16100af2207a1b3c78d60bac7a0217ee89d744cb8309cf27479c109328bf7465f22ef8177e05e00f298bef824ca25190d1c8691467b033fc0d8406cc39471e6645f3818940c929de24361231dc19ec06cd032a0675831286500f3141100087a105a0bd42fbe326e345e0bb2053a048fa345d0cfc06c43c9b043c09230441021f04168240891f8200a110810fc105a328086bc433e030781ace2cfa113e168a0c4a1926197c86b403650331d18ee05ec16bf1df84627165a8473081e8200a17f10a2404f14278226fc137c724a1aee9e1b173d0dce095306d006d381c141bfe78ce0dfc070405178a5e8200a110c10fe105a3c441e860d9c86d146cf01b481b8e06e80b9626d7824d478910c4a65020bd405d60bf50628029c819253bf096160d8b1e0f197d0d77467b0d6f853381524563c1754dcbc12a50da0373e0a4c1d86098258ca09a0183208881ea626a21104392f1dfe1aef0a7e03140f468f00049882651dc8823c0269c0a4884984da7070183690dbf83ab2223875b41c410daa1bd6374a371e32821b0e19ec06be4365033f80d8a728a1dcc430609328cbe42a081508563c1cb4334c1758ed5c36590a4c867c1a8f1ded1bcd05123b9306d00e030af60267061489a29162865f21a390d228cf6067f81b080d9871ea197c8cc7488625d40365433d8366c100113ae84ea4212810e440f423bc24c41005093488de046f824b8757417f11b8e86e646cf0369c0e4006f40306226fc27841378278415244f7c2eb82fd419e0334c1118793413c5369627de1b7e9d7e4369026fcda246634114e119a0802849a4453812a51b9c8dcf4374236780da006d2037901bf40da2041644df072604efc18a03d2c17e90bd872e23b2c5c82080285fc483a816650b30860c42be8162820b431b809a004f14da584fc82fe2183139509d800e4106d01c4f05ec38eb0dbf4ebf272bd0da404e2368905fc46e721ba139fe8d9e036901bc80e4404f14278213408b2417f118dc0c2f09fb0455391f0dce4e7fa3678137c4c9e0bf886de46dfa36780da4072006f3875903064179866f417e90bd873e238f686ca4366233d819fe0d77034886560dcbc175832f4740c331a1d0b4233275100bac758e09a013c63abe85ed02fd27494e9c475480bf485ec0e7c071d50c4a0cf6036302fdd3a4a0648432321584984c12691aee9d38467b018f40d1c07ba485ea1174cb143678382413784ef412c50dc886d01baf0ac60cac21a390d228cf6067f81b080d98062538f70625032f21584e3dc12691aee86be467b033f80d1c06b2035a01b140b340b5f42f6842f5095404a9422e81ee90a1c1c7e0c910499424d232f90c7a0c7703dd2331d08ba06ca4366212a519ec0cff0255035dc0d22094642f685fa831e015502834743424d4126908aa08a703fa03ebc254c1fe00fb20fe643f726634b9042df823541265376e32fa0fda8fdf03eb0663489a410051b9c86e846cf01b480de406d139270cbe4e4406c2867305fa86331ccc865f21438158c05fa4673018f9198e86c1433e0d9685170a36836121b1519ec0cfe034701af832b02fda39be05fa45fb21790e6e41af919fc06c539b31b86467b01b080c4c0c660c8d05e4370d049a465fa22f80b7c046a42b5027dd151e13d20fdc88be0f7506260c93055406bba33d8e50c2b1832b09cb90c9105b802dd0233d08d2845507d7998d824ca32f90a82054302a201894b5d45d40347472280bf48bf642f69c8785fba2b18191e860e0c9108a709530401436f236fd1b3c06d203670379ce49c17f12966060c4278a4c94390432f938f2323e197c8699034e81b2809e40cc7431e0505859b233d8359427d8284c13c509e089bf296704460fc3195c082d041644d3060c8223076a8cc6846682230111077f429f814ee3bda197c8d77467b1c74824ca32f90bc86e3609fc8564142f07f045bf1c73867b1c758433081e8e3e0bf78242892f83070c8f865f2192118ee331e09328bf642560491865f21b28663c6ca43710889e0e0ea299815ae056c02b2871140f0684bc0e2a0229833181b960c7da65b808d287f9422c811740f7c863d057b871440b2c859942c1018900c90994a0d850401440f871310ba804550cc601ed137301fe608a81b960de7a1005085a1bc44aca04698200a29f80a78053e03d421f411f1e86280e1002bdc0bb81c2346cf01b381bbe06fc0e172207c38621b960b2d0401421681150de241005082c89ce0457814280f6887be42a48154409b41951158f0641038681c94daac65610d1c845536c71bb103c1a705132b0868e422a833d80f6886c2368b05dc0dd621005093484c1045301150379c1c0008428105921148d9e06e7012a52142848306dfa24bd0da41b960acc05150513011940f5087be4dfba189015ee1666218486c24361a1b110d8a8cf6033e019f819fc0d3f06a301a701a5c0d560de8236781b8e04984497a11f837b884ca02a4814d809d489ee42800ac7828b06f58325c8551026d014d029341088090c07d042a8813680a6861c237880af70b2d0401424d21c351c3e8d9e06d381b381b9c06e6090704168200a126917cc06ce06e701bb01c7e04164254a21780b12058802f884b985eb82f58dc6c166509308e1f46d386e6825e1baf8cac867d8dd21bad8dc305fa8dd5811543da46e9c37501b9c0f510538361d1b9c32c7070d487e8416822a81ed1373807a84dc4a19e919ec06c2360f05150cc601fe50bb21b4802f505fa8200a1c351c3c8d9e036901b381b9c0dbf0850841684a32331d0d228cff0d99171208011b4f4dab9b7b824ca32f90d1c06ca0d8f89468200210c8086c207a241a105a1c4c924b331b0af705a7a38991c4e8d9e036801b381b9c0dbe037201c3836c407834cc6811a90800851503d4218a010de0867040f214500cf495730f69049a42ee0165936b884be04bf84a98200a24bd0930885e2faf0ce7158f0ad702b61b538316059986730cc78235236f90da00e2733391b3f333906d00dc9065d43380cc7837d21b406f343138d9441af919fc06c5031290c286f384f0884e1961835f233f80d8a430a1c4c8e2746cf01b401b9c0dbe0cc6811a90a28051503da26cc83d4423b824c418a00a726c3a092089670bf504014278a13c109a204e0082d0431363d0bf7435ea1af90cfc0cfe069701b1413ae86110c9305ee198f040142228111810fc044203c1a1ea1082c85380367236780ddc06f90d8301ed1189c10c24362219f81a5c610a0d7c8cfe036283138861411540a2804fd427f215304d7c1005093485b802dc816e816ec07f943faa1fc134dc198d0d7381ed108aa05140cc6221f80884196e020b211a10d9c845e06cf012a50df264ca08029ac1421881114088c087e022101e0d0f508416425e014e00d9c8d9f46cf01b401c4c0e2e0ccd81269337a899604eba34b90cfc06bd0d642117808c804a945e705a885b7216d90bd2059102d322eb8178e17e20800998c456b828980a2a07be43d426ab10ac005620cac21a3919ec0695069b8313834c0899604eba20bc18ce13ea08028499424d26a4032dc05390ccd86959105c0996020b21b391b3e8d9e03680371c1c4c0e2e0cdf0233916dc98fb4259012e0337e69ee128c88e60923126d0931049a422e016200b6c871646cf01b781b8e070d046721150095284b2029c869fd0c480af7165d04994d002265834de078344378275d0d2a8d2f467b033f80d1c068c04a322398175c1246090666fe08028dce46e7a1ba11b3c06d00369038981c5c06d10cb30105908b805880b6d097604bb8158832b090344347226d819ec069504cb84ea820021269197c85390cf2a680032dc1a1c422c8119408bc04a94255068d8103c9034433d233dd0cfa8aa7067b019f00cfc06a8036101a781b2e0ac74663a18f0191c84f60a0d0cbe44db0219c0f069a2b027521a5519ec068e034e81b28ce841005099204ca07c7a23b8343c8d9e0367010590afa0b4f4210a535838a4371c0bb812620802849a44672229831f68416425901b391b3e8d9e03680371c1c5c0b6e425c0682d10ce670208008cbe440f240d10cf4867d454b033d80cfc06a806cb99e782002126509348cbe4211011700b10081e42db219e90cfa8716467b019f81b3c06a8068f8365c0dbc08ce422a012a509640946454b02b1d0aa8331e08008401465f26690103c842204db065b813ac86954697a33d819fc068e034e81b280d1819ce020b22298119c9995431e0cc7824d21b391b3e8d9e03680371c1c4c0e2e0cdf02db9119c98fb425c0665c0f0685dc125f046533390401421881114088c087e022101e0d0f508416425e014e01b3e86d0037801bf4334e07be4513022f8142c8a17455709ce820026684103c867a467b01a54c21426d813ac8d2f467f01a30ccbc2bdc5a7c659033188446062707a8824002eb82484126509348459022f0283909528aa7025509468cc0049a824d265f908b8058802db21c591c5c8d9e036801b781b9e104b44bf01300254c10050934996e0825a25f8098018fb0254a37390dd08d9e0369038980da20b4f42be84168200a1b791b7c8d9e036801b381c4e041642be822985a7c14540c501ea2095412a6080290850858841684ff215a427ec267c278c10d40b0a2c7a0cfc365e0932897604bb89468ab9868e834c233fc358c2158839c265cca7c12c4254c1aa90cfc0d2e062704ea8c9e06c4867b01ac80d68059a16bd0cf6033e01a640d3809e613dd067c1acf169d0d7d054d096306bd432ea19f86c7c17045c742bf8210c1b1519fc1afa0cfc1af609d4842513af0514028a89ae82a704fe828a84f182cca3678386c100509348f8f4c0e87d0824ca32f90a82054202a1815100e840744076301d900f1a0f1e03e903e981f6e07de024f06030315c86240c6281e85143e18f70200a17f132180498423c956f8ba7067a8200a17f11b8e86e446cf01b400d9c072006d7810590c1896520617830b831f210860c2a0c2e0b5504014822849a8200a1b38bebc10880a7218eb42dc016e40fb0845c02c40634d31b48a260c720f6e888d817f131c08a2607b726390934419e840f411f8090c07c9426d18708c69a2df8164c0fae4ba786358125e843046e3a367836d411f8090c18640f93040142fe2422908d28d9e06dfa1c800da4060c437283878185c092f442f05968200a12690a2a11eb08ed845890e40872249a2a36780da4081f06e3842290dd0122c0497a2df82236048307d721199310a12a630ce84220c5481e850a2a4d4a093485fc450f861f40f9284860497a371d0dca86e646cf01b481b4e06da06e701bb00e080e3f0390036fc1c3e060c483a83eb90b740628088d810c10b1005890c41812a5310a0466428a05d9c3d6c2278114e5ca6197e8be60557812e50a628cef0be305340c34024bd08fc06280c38213681edc8a26084e216e016fc18651f5d04004293235191a8e8cf6033e01a5419ee5db224ce17f20bf89863268d174f06570a4f8286828980a28051507b721eb50f42984144db031380a72040142fe26125105c0416436721b511b3c06d503868391c0c18907507d7216e8bb3c1001103c867a467b01a000d2a087704cb89d78200a17f130648dc74373236781b4e06ce03900387c082c860c457f841d42f9216660802849a4497a126108fc18230c0c814980f9284840477812a50dd086d2036897d78200a12690a68053603e4a1f01090808ee023c1043892584a98200235190d488cf6033f01a540d0c0d3e08f68141108b48423062709d68200a12690bf884d90beb05fa02f80850d0513014500a2a04e647b721eb51bbe86f04378a36780da006d506e381c341b3e0dcf039081c30125e8498420b2183115fe04760be5a1665095285be2ef306240bf105bb80f428a1f029c97b58200a28980a2a04e646efa1bc11b3c06d006e38367c09308479082d04014217024bd1b8e8d9e06ef81c802f808a26028a85db8272c41d40b308fae42dc016f80c6807d848f6a18f40d3a9750191f16ee03d0a287c0a7206282f6b049a4497a12610908047609530dc7125f171c077ba5d950dbc8dbe46dfa36780da006d20367037380dd80ddf037f01c101c2c0720072b836bc0dca0e1e0200a17f12f108c3f0b7a230bc185c17950497a5be0085c273a0802849a42ea02edc2ed407c94bb70105909cc965205570108521f05de20bb80401424d217f1125e849842170105921628420023b016f8165e84a943118121458bc1269197e8926023c011d8145e04a9452fa12e519de196a0bf884e424c909d64b8204ea865702939260419760c680997264911110b8805ca013ac84ea426485d312cfc840045bf016f81f5c87d84b82a10902e9e052603e4a271c1edc911623db0cf60d850d46467b01b08886417f1132e07ad42ee04d140c1884014b9b8105908a40aff0a9983db92e7a047909310dc74372236780da00dce06d790fc83672367d0da28d9e036801b481b8e06f00374027390bb85be2121e0bb7125f0fae4b7d07ad8697219f80d88064946330319c1f5c87ad45bf01154235416f8117c11a6080084bc0563a1aa10d548cf6033f019e81a5c09d64433821bc40f410050844042c0234a2df81f5c97050275234b90cfc06c42219170322190419103d0400436121b1119ec067e033d034b8103c841913ad06340ab81077824d224bd0930848421b105fc4320818310c58872046cf07258200a17f10c4a16ba4276830fc22c4903f03902391d22220d9e036a81b502d8416d44287028781edc87ad44df0105908a40466422e8283caf14595d16fc05be02ca03eb90fb08c660324a1b090d8a8cf6067f01a741aac12430563a4d1409783bde0ac2053a029a8595d1dee87c942ca013809a2c59402d3696a6053781f012d6204f14b19814e877bc13242d5684d206cf01b7822225a420bf886ce039005a900c1884e1029a87c98200a269809a4041643e02138014ce1f2619fc06c5221916684264859d81dee967b088885a4c26501eb6133c07c042eb139882fe218311c8e86d5036a0595d16fc05be07d721f6118cc0649499201b090f5a8cf60a59a1a74921c595d0bb842160daa1b520bb847ae09a404d103062138820b412f00bb20ac74354a1aa90cf8067e034e0363c0cbc8bf749cc0307c2c721f02207e04f1488881bc91b3c06ce0b2ba2df81f5c9633077ba12f0158e8c6606ab2192519fc1b16080284694235210b0082c84520abb87ad8200a12690a1c0a1e07b721eb5137c09bf0a59840fc09e286f246f3236780da006ce06e701be8082c8452023321174141e533a13de099e0f5b0416422884a9820b211484fbc17709a8c1f5516ec1585077ba12f00bb0161303130586508008bf7435421aa91aac8cf6033f033f80cf40d5f0362819250c200b1f421a010e040f414e8563c1b15158e8cfe1aad04a9422e92b482fe21438143c056107b721eb50c4c15d444df026fc296615d64229055e0093485fc432082f9808cc846a445f01174141e15e246cf037380e2207200254a16700c18854e04fba1be91bec8df7436801b480daa0de6038c01b600e2a04f145bfa1854185c0421425805a9824d217f10de406f90278a13f513ee861502a701831095290400e4504014ab785fc8ad9057442804277a0802849a432082f980de48de746cf01b480d9c06da06e701bf01b7e0719020b222dc08cc84694a03a1154114e0b7f4254a16c40860847e024401f25195c065d49810a4f824d2190417cc099f0229027790de48de646f3a36780da006d206e7036bc0df40dbf038c8119908d488be022e82dfd0952854e04ffa169411ec10860bf8860c4a2b159386cf06de824d217f10c1894b34390a1c89116e06d00369011990dfa06e80453827d8958c123826a685d40a55a1364189e156b03d6a2878265215604ab3220b8aba4499836f42278114c1471241913c7467b0319c0d841926264413e6082c86d4436a8391c9324545c2804155e422905581080285fc461f8138809e29326082d06410a5b92e78aa4a555808cc953307b7226fc141e045d29f905fc436f236f91b7e8d9e036801b480e400daf06f3813c5187e14bb0c19040142fe254a01edc9533436f236f91b7e8d9e036801b480d9c0dee039001be81bce0416427a013c509c404fd430a860c8233211a908b20504434ea33d80d8406484324a45040c7a1f62080285fc4320826f8137e04164367236780dbc06f2037c81c9408cc84f1462ba283c0c2a13f60802849a42fe219040a1c0f6e44df026fc296614cc422e8283c29f80416436721b451b3c06d2037901be40e4a06e80278a315d095286150453940882290535429dc04f14379237991bce8d9e036801b481b9c0daf06eb81c64a1a417f129c28d9e06d7037580df20e2f027ea50d10c2a06e8430621b48391412690bf88dce0390012a50c18854e0617027dd21f88df6436906d8824d21b791b7c8d9e0368037380df404a942a709f78200a17f1297204164229011990dbc8dbe46dfa36780da006d20390036bc1bce060c4278a30b808f210860c8206ce46cf01bc80e4a12e809e3040142fe2267c09a00416430621b510daa391e189e148e4287028781edc87ad4a01010050934864105f3027790de48de646f3a36780da006d2036701b681b9c06fc06d78375c1b7e07190a1a01059116e50f627ba9425467b019e80d6406b40a2a01eb5265209de43792379d1b3c06d20367037381bdc06fc06df81c6413ce146c0233228592568889e031d011500c908fae4361a18d00cf8069c09f304004200a12690c820be6022c8446c117c045d020b21f610952882e02288207908d4858405bfa167427ee859a031d0b5e836f23678390450080802849a432082f9813bc86f246f32379d1b3c06d0036901b380db40dce037e036bc1bae0dbf038c850d0082c911b0233211a5280e88a7022a812a516fe848302d884308200a12690c820be60229043f108cc846a4210022f808ba0b7f4254a16900a9c12c60802849a4341834dc0d8406484324a18e80c6414014a01027790de48de646f3a36780da006d20367037380df806fa06df8501d2236045d020b212a52418054e13ff049a423321431114e0559095304c92735040043d6a41dc1f5c93f704ef2132413dc9392420104508200a1269197e86f246f3236780da006ce06e7037b80df8072d06eb8279c0a148a1642ac815900ab4111b0254a19a5082c8451023b017a0258c3db9273c882e09dd01eb5278e8cf60341834dc0d8413590324241dc241809de431e83eb91bce87d84369016f41b7e11aa08008bf7433d0207918ce0649499221b11184e067e06af81635084c2c7e0934845204cf827790de48de646f3a36780da006d206e7037b80df40dbf027a013f508cc89f74319011640a9c06494254a1b0908bc0cf603ec21a74882c4e3d0992132803d6a26780f808a6f032801979146e8d8e433e06a282002473d105e4dc60800840144ef21bc91bcc8de746cf01b400da406ce036d037380dd80dee039001cb40df40dbf038c8105909e80422088d8473d08cc846949b601eb526e2841926510400440f221d90cf48cf60d01049a42fe232fd0c820be604538115409528b7f4241810c1162c05b00306212e5156c05640334a18d827e41324133e07ad44f7227bd0c6811420c4c4d4209e0924d267305fc496b04c800f5a8a1e099484ce409e289de461f849910802849a439021c891c8e8d9e036901b540dbc0dc7037401b50996c1005093486f246f3a1bd11b3c06d206d381b381b9c0dbf037301059125e8498420f12f482648319c99241bc827841b391b3c1bca13de8649434e219f0361c100517ee90f3097984c00260c899f04cf010590f8086ce46cf0371c0930847205d7829bc21be86a2433e01b0c1b1c0649460f865e86a3233d8350c17f109e289de461f926486a3233d8363410050934872043912391d1b3c06d2036a81b781b8e06e8036a10e6823b10e18320814380ac20f6e4973013c513bc89bf0973a36780e4a060d18af12650bf9040144cf82678082c87c04367236781b8e049842390437d0d44867c06c702ebc0ca0197a0802849a42fe21088103e124d095704abd0a1c0a1e07b721eb5137c08b704ef213c108cc84d00453827d825688d9e06e3824bd090604a946e7a1ba10da006d2037e81c88142c861d0c19049a46e701bf0095285590a13111b251b0401424d217f10dbc8dbe46dfa36780da006d206e7037780dca092f424c211f8085c04860241811c813bc84f043e4a12a5185e08ee03e02136114ce10df465701a85149e8cf61a8d0466444f049b013bc84c9094101eb513dc869c433e01b0c8614100108aa0fae488621b090d8686c4467b019f00cfc067a03590359c1abe081e42bc831980b408b3642ea8160c2c6c36786e3c10050bf8842e0271024bd1b8e8d9e0390018343064367837e4100524680416488d811a508cc8b7e02df022781f5c87d8488621b090d868cf6033e01a740d3806a20921849290de4907146cf0dce84ef21324248089ee03d6a29bc133c1f0209b209be08f68f6e8264827b80f5a921b086fa3db908e411ed424c213641b8e919209e1108545bf03eb9221886c2467b01a741a8c481e080285fc4287028781edc87ad48798486c082c86d4436a8391c22c404f1427821340137e1832093489be045b813c108cc9162445381c810e448d9e03690371c0dd0092f424184a98229022980f5a8fae450f107782fe21b390da8908546cf01b540b7c0dc703790391c0fb0892f48b1011f809e284f0426c847b41edc89bf026f043d90c1887c94533813483e0414380c7a1416080286de46dfa40fd1b3c06d2036701c800dca0de708b1024bd093084f0441f810b820b410050b700b760888a42140faa86de46cf01c8022c410b1084e041682ea0442c2320850e050f02b180ac20f6e43d6a46cd0b7205ba05bb044450fb08fae43eaa1b791b7e8455081fa36780da4099f03900379c2206116209e1040045fba17700faa919b467b019e80d80081e48afa357d0d60867e067f01af40d8806c802fd219790cba85ea032b018f8183e191a0d5c0d77036302c790bf48b970cbb115d082d05ea0fb106f213bd0d9e039011628200245f1105c081e433d233d80d060d3703570461422b8442a0b740b760888a11400faa903f42648267c13dc1eb6080285fc48aba1b791b7e8d9e036901b380e400de7070f0105922c685b802dc82dd80fb087d542c4040fd22c40b2e42782186809c4183222bc442a0bf88c560315060c82bd0b1f88ac115c84df09de820022c7d2240057a103d115117ef0bf74888817700faa913f058fa35791abe86b0433e019f819fc06ba035e81b100d900649460f831980cbc85e502b10bf682de831987d7410012240081e420e815e4106e0fae4895a1164226607d842de904b82c1817a8163c86ae467b01ac80d68059a0b5d04664234a11540b7a07ad43ec227b90b06069c458f219f06af42fdd0cf48cf6036101840324c22dc08b8111247b721f610d3a863d067b01b0832441164884c16e00b7205ba03ec2412c7d743198324c313c0bb81f56116e045c07b721f610c7a141a137c13c2080288be04df01199082c86de46cf06ce824d2114808428466423b01174254c136409bc05260f930401424d21bc91bce86f446cf01b481b4e06ce06e7036fc0dcc10710497a1261082c84760229012a512dc119a0992099e051b07c0824ca32f9177c0bbf0bf308ef0953040045fba1110088a1026450f842e8103c867a433ea33d80cfc06ae03610347c217a8b760314819250c2005d5163f0c670c930499465f219840cc4251a09328fde03ea8946820022fdd0ae2057203e901f81200a9073467b06ae8200a4298093086e5437321b481b4e0dbf070f811a9107c16660802841e0210011a9211816660934846a4234a1150116c12a6080290910497a1b950dcc86d206d3836fc1c3e0469421685988200a215c10bc046942cc236fd0da4387a080286de06e3811a510ae24be0d9c86d146cf01b480dbc0dc70374024bd0930849a4235211a512be096e095305ba031a064985bf015f02ccc2dd80c52163a0802849a46f3a1bd10da40da706df81b98125e8498442b8120c08cc895f095304860270024bd13bc86e646d386f48200a1b381bdc06fc020b2279c138c08b70a13049842fe2371d0dc88d9e036801c801b5e060c42c084218200a126908d2846a422e01178114c0454020b212a50da286d20dd105fc436f236fd1b3c06d203900379c09e289de461f831583064100109328fb703f403fd8810c17f1197e8c5e0318813f03da4100509348897022604668200212650f420f4607a702079128c867d433f0d1f824ca1eb41ecc251a0bf88524451fa18580a30860c46ffa369c723417f10d9c8da6436a236781b4e06d50380037fc1c8e0518030621858290410010932867a0347020790fca251a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17808 21903 == neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17808 21903 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 101, 106, 113, 121, 124, 128, 145, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 101/2=50 by decide, show 101%2=1 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b124
