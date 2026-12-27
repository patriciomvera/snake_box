import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (.fork (leaf 469803011) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 10939850883)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))) (.fork (leaf 1105927) (.fork (leaf 21442020302851) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 1138699))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 43433863667727) (leaf 120899075936032527735685256))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 1253401))) (.fork (leaf 48929945346069) (.fork (leaf 48930482233367) (leaf 48930482233365)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))) (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987297813))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258007))) (.fork (.fork (leaf 65424633159703) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953542185) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 8657575999)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362477601))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412128261) (leaf 136617030286625992707948676))) (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1646665))) (.fork (.fork (leaf 128106595147913) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403998419151503498))) (.fork (.fork (leaf 1679437) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (leaf 61028331806795)))) (.fork (.fork (leaf 44535523139599) (.fork (leaf 139639713815582235803861190) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 123709622509721) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699579551) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 1876069) (leaf 57731139264549)) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 65427989127267) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 1925227) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 64328208916533) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 2039929) (leaf 66528440295513)) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (.fork (leaf 70927023825015) (leaf 140204578889967)) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4227337))) (.fork (.fork (leaf 4227341) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4342043) (leaf 4243741)) (.fork (leaf 4292893) (leaf 4210975)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4211027) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4309353) (.fork (leaf 4260215) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4407723)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4424121)) (.fork (leaf 4473273) (leaf 4440509)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4407755) (.fork (leaf 4407759) (leaf 4407763)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4424185)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 10201686040) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11275427880) (leaf 1531915)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 1990675) (leaf 1204339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 12550602776) (.fork (leaf 13087473688) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (.fork (leaf 16308699160) (leaf 11275624488)) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 12550733864) (leaf 13087604776))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 12550766636) (leaf 123156845821996))) (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 12550783022) (leaf 123156980039726)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 12550832180))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 15772057652) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12550848566) (leaf 123157516910646))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13825957966))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1925339))) (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (leaf 97)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x83ad0aae02ac0459a45c1419682600e99859f90ffc20eb42ab80ab0116691705065a09803a66205c1e0d2053502c01ff80ffe20dd107001d6d0ebca0d5106da167902fc83780af87ed23d6087ff105587f683ff0832d055803321029a15f03af4155c093c075d03ff083354156049e024ea0a883ff81fd906341ffc418a07f303fb045c03d607ed240b420621055882ec417085551029a15f00ffc057b0ebd07fe03f1281703abc1ff84160074d03aa81d680eba075e5053a05f83ff081700f4607d401fe208783ff01ff540b80ec240be1d7a0af6209710518822903cc822c411209fd410020db10db686bc01b000e000e2c09cb420d040d811e0824d41160a8640d3208d435e01aec164a04734b5306d7836a81c3c7bc415ec2fd82c960d768a3e0d7f07fe102e01fb440cca067413c015f040fc97ec10a7207602ba03bdc09048f0a06d90473436aa722c36bc81bd0dae8360036681c480b74848a087904744467212180e2686c30367043c836a81c3c467415f1029c1ff80f169dc742799e8483ff01df540b81d2a0e969e44427a1eb0827a815f9029c45982022814e0ffc07ff01fe21fcd0afc1d760b7887fe03ff880f105c405c602e380e800ef603fc43f9a1d750664049e042e21c750d7806bb09de81eb93a66078a4429883b83ff880910ab41d08101581fd80eee079d03e701f7007e8075b4fda2519d1da88497024d1e6a83ff012783b20875703af20ec0277a79123e601f820fda27e3c3f4c9fb101990803c4030879503e5078303d548050402487731006075783b3080303a6c78303bf087674019079b03ed078303d6408010b789fb84fdda1030093e04a2025181ccc0ec6079403cb81e680f3e07a603c6a168c085a1ff74f0a20aa0f5cc7ec10a2a02a8028e80a400f2483c844e622d4d0e1e8388438921c4d0d7806be01b001b0c0dd60394038501c680dae0703036700e40087e84370245012180f1c82384276814b8094e04550fe6a17a80c289b19415c23d5c0b1c162e1ea80f6f4261a12d0096e025c03c7a139d0c1a064a432587514080c820802070188c1d9489650501020042de27e107b9c7ecc3b989d3303d5904d8f219fa383c6a74cc3c147ea41004080108c61fa34fc787e9906641fa54102010283c181cda0ffc7e7a3efc84fa3f4307ff03ce9d5c83ff07e3c3f3a07a33dab020042de27e610aba055e11531f9602d18f9c8fc8a1af006d8048242d19dc281ba00de0fc6416f105c805ca3c1b1f8a0f0610e08100216f104a004a301290168cf5a415740abc770e3ee8873b03b981f98f4247dd40904836c435e00da00daa070f02cf052bc74841678ee1408010ffc07ff0fb3a081008fe02400397a1cf90e86874708bca0cc8f47c1ff83e801f434fb107be83af416f10ffc1f4442e500c300c340647019200f000b7e07fd42ce810b805f808410523816e93e9e16b9090505740245016b4087e86cc4366a1af806c006ff03818158c2b944ef4f1ec1ffc0fec07773d0907ff0408a79080728872a435e00d800d9606bf0f9981ddc0f3a10120eb707fe019901df4f42408010ffc05960f7027bb53e4c840c039a81e8d0f4e79b20ffc1f1703fe81d0c0efa07e20f1ea20450728872a435e00d80070006bf038b1e588100216f106641f0c42ae815780e76077303e501f680fcc79d23df6847f012001cbd0e8e11794365a1b390d9e86bc036181b180e2a0394038981c8811382dce3df203b0277b13bd432380c9007801ef302cb878c8291810b03b8a0afe0420875a424141ffc0fec073e03bb81e740f9c07dc01fa01d6d207003c44c2200b30f24c7b203dba1e433ab91ed5419907b610e761ed20eaf1e0c03a721cd8f6541ff80ffa07e23b97020042de27b290aba055e03d5a74cc3b861e1a3c1803d83d7107fe03ff81cd40ecc079503cd81e750f4687a703a6a1e3506641d3303c1210b4f19408f0f17c78300f5807aa03b3904d82990136d0a04844e33bf05bc43ff01ffc3d4e85c601d000ff10fe69e6d0ebb020043ff01ffc3d3c1e84420581ddd0efa9e6d0e95020043ff01ffc0408040a010c011fc0480072f439f21d0d3a1010110199010f50d9686ce4367a1af00d8606c6038a80e500e260722044e14d38100216f10ffc07ff0f39a15740abc07ca03ed01f710fc4875742bf012780664059d017e1c9183ff01ffc3cd6879d43d1a1d350afc0332277b056b3cd10482474e071683ff879410ab4081141ca21ca90d780360036580e000d7e07160f2c20cc80eb6857d202507fe03ff81fd10ebc857c0217016743c60496e0ffc1e494f2501d79093c057c3c7b057b277b07fe03ff81fd10eb6857d25e71d330e9d07ff3c7d07fe03ff81ff506641fda3a661eb60ffc074303be81e8c0fa807ed03af2772d0b3a17ec063902104148e410a0bec3b5e3c3287a703c6a74cc0f0482900216827c0087c86cb436621b350d9c86bc035f00d800d8606d2036b81c4c047091a108a905b4016e21c3d0d780f3b203705bc4f0520b900b94030c030d05ae41d840f613a661db53b2b07fe0efb01d340eae075e4efc23b3d0e1e87124389a1af006c006c3035d81c540dcc0390044e121f83a7274ccee4416d005b8870f438921c4d0d780360036181aec0e160715037301b383bae1ddf0ef1a771d3a66078d39731de043c1210b4ee242bf8ee6408010b78855e02af81ead3a660786422e05938100216f13ba0855e02af810b813e0164e0ffc101243d1a0bf0807476543c1c1ff80f5e9dc70ed81d9583ff074cc3d7c10b013e02326085a22a63b7686d5436ba1af006c0039403890ff58467211d10e268486036181b3821fc76c10c8e032403a380f00ec741ff83b54847f012001cbd39ec1d0e0ffc1da34408a0cc80efa075e47a488cc83ff076783b3687d447b9875583ba81d6915fc3b5a3b32074a3b1d07fe02cf0763918c21df60f0e03c203c301cc80ec4763a093a049e0e9707fe0ec381e2d0f18074b4199015ecbac41ff83ae0075e41d800cc80af605a30aed85eed0e2a8716435e00d800daa070f036d816e905b89d7249cf208f059642338147211ce0ffc057c0eb381ff4085a05a3046a9d68860385ba857f17ed81990167c3ac68b15273d0afe02dd210b41192884104f80301c24141ff80ffe07f443fb01cf80eee07ce03ee00fd00eb683c4424e0751910228394439521af006c006cb035f8214c0afa10fa0afa74d606408666419a219ad0cdc86670335019b00cde06b3034e80d700d5a0642486e814f06334519d085a26960ffc07ff02318145c3a0a855a02ab874203a3207f303fa21fd80eee079d03e701f7007e8075b424b81268090486db41b001c580afa082c28cf07fe024f009300936074a03a681d540eae075a03ae81d7907600482436da0d800e2c057b2f7707ff0397a127839f408010ffc07ff0e78a08100814047f012001cbd0e7c83a003a1a1d1c2022116608bca0cc80d9686bc038a97bb83ff01ffc39b88403010101cb907300733039b80e700e78073d439f81d09074404f50199015f82d2e882c4be1975383ff01ffc399607f303fa21fd80eee079d03e701f7007e8075b48b8015f4308608110bab946783ff072dd0eea079b03ed01fac0fda83f803ad20cc80afc04f5076b21c3d0d7806bb038a8167418f0082c2bb1020042de21ff83910855c02ae815780770077303cb01f1c0f9403ec03ef01f7c0fc483f203f301d5d0664057e0e4801674392285ea02cb8620c2cae164f0ad6a10080898056208a5811b50cea86670d8a110c8e46856d820e816740adc83804381a1af006c00712297907fe0d9a2149c0528052a0295814b00eda076f03c981e5407c807cc01f401f480fa887d603eb811ec08f80322032301d5522d8033202bf0167438d61b3934531b5f430307199083a09a5271b175702de26f61381a117c41aa21aa90d5686ad4333819a80cd8066f09c6a0d400d26068d0337031e1042806bb435ea0d890d7806be036300da00dbe0374037a80df007000384038780e300e3a06d4037181bb00de8070c038e01c5c174a85ba416e218510b4e05fd0dee01f2d382484fa074da08a0382c05cb47fea12c80bcc05e7030583fe004d004da42b6a1ed90a2884cd021900ac009d8045502baa15d9296c82bc022581389096a101a0b7885d7017604e3c2b6c1eed36d2851b0305812fc273416f137f407b6430584e3518f086bb41b125b340d7806c6016e20e000e3a0727038b818510b9685d72c8b04de02de24e3518f08214035da1af506c486bc035f01b1806f8070f038e81c9c0da8070c038e01c5c174a85ba430a2147808c41bdc0307a3b980bce063f42c3859582de218280b9686022757138d463c208500d7686bd41b121af00d7c06c6036580dd006f006f501be00e000e1e071d036a01bd00e18071c038b82e950b7482dc430a2169c05b005fd0dd4a14780a4407c243dda6ea909d80e8f429d012d00d0e8667034601a4804e084cd413413ab856f87b682de26e240f6c8adf03070182c0f768fab42e5a18080bae05da03d92141909da0ea747e003dbd2ccc04460343a0d1108d4866703350116808ae067a034601adc0cfa068f293105bc426f013b01ebc0f68081806da509f418834afa83a6d230c07cb4307a3b980bce0ff8021ea15b50a28843201580115408d482240417a10e80a7a1b5b4247238ad115419fe0b7887bb428d81188230c060f47730179c0b2a85860adb17570309a4e3520c41c760a7a1b3e0da8a0d510d5a8667033780ce00cdc14e1080d0475423b014f4367c1b4a42558268ca70c10190ccc83344335a199c0cd4066c087aa31c10d26068d02bb910d8225808c8080c848e4a738334835e01aec0e2a0c780416138d8100216f10ffc1899424f80940094404a3012901d8c0ecc079403cb81e680f3e03d003d1a1e980f4e040701700170c0e9a91690199015f829486c561336083b0309a474c30a41674d89c0b5089fc6734346c1a3a03c7213b4353e1af20d8321af029789b014389a3c04788c1c3c0e3a05ba4309219387b8c1bac297883884389a1af80d8606f201c80184d0c2485ea02fe83d5c1f80184b32e50574030306a750bfa0edd07ab80c090c86064e02dd21c3d07108713435e01af80d8606d3037581c1c0e16071b039301b280da406dd037901b3805800f9f411e0120c356884de0307a16c8357203c84229814b8089a04a70246210c8197e868e4347a0d210cce066a0336019e80d28067601a201a68206016a209850503428d8148808c406330b29078f4d58a6a88281c0f2108a6044d0246210c8197e84e6434721a3d0a7e0667033501e490cf406762909051b03c92165cc5740e3134681c6a351c1a7d42a786a510d78070f02dd2122c065068a60dd6071b01ca019290a6e0fa8123b05b303068183005b8878f4387a0e210e2686bc035f01b0c0de6071b036501b3807200ae1328b1a6b032520e510d780378038781c740e461a2942dd21851090e05ea02fb8189c0b2e05060c4183c88d2aa1af006d00378038781c740b74861442d7019340bd40452028303f000790984b029705399089a0f80021a85388a98c15d0297883884389a1af80d8606ca037900e480e5806ce01c8018510bd40e4242d701949347e043d4243017dc0a040c520c7c031442cb8146c1ede1e4a341686060d0a868c426dc0dd10dd486bc035f00e20a5e4154c0a9e0536029a868a50d7803940d12864a82ba01c340e1e05af0b7505b3032a80b711e828713435e01b0c0e0e070b01c8044d105800594430a216490ad827c20c0619ee0cefa1af00de603940325253410c1a18f00f1f19fc4301867c00f1e9a010cefa1af00dd60394074604e782a7814d409ce94ac44d206eb82ba018490e3c8390435f01b0c0dd4070e03898136d2d740f310b7506030cf4a14d429588713436181b38cca4677d0d7803940325216cc33b682dc42f501c4d1e02184e06e8070f026d210dca56416cc05b8870f41c421af00d7c06ea026d210dc1d340e95431901e490b2e3d560ae814ce4387a0e210e248713438a21af00d7c0360036181b180dd606f301c101c180e360394036501ba80de4071a039601bd80d9c0390037e815cc322c85ea0cbf209a0330c078f42760664c0c24860303252665009b48437074d0156d1d2a862a031e818c80f2485264747a13e80d0e8667034a01a7009ec616604d810f60c0c0308026da154c0a9e05360325219540a1e0792429d012d029743a3e3302830803068136d0a6c192a0c2484e743018e8c83c7213b432ba0f72430923c440c9605fd07ab8657c0798996d03c7a2b5c09ce83c841540503819023c681ecc10300cb101e491d4e993b4343a181c0cce440e2bea03c8428d850382d900ac82bd4181806101932426f03c681ecc10300ca2a18301f50864a42d6814dc0ca4862601e4237d50d0e868a4333819b00d6e069f086e985781e62183d1dcc06530196064ec0f24850f428d8321c1e443a9d0a7404b40343a199c0d240272421d0423421ec0c810f1e860d03252192c32308ea74343a1a290d1686670336019b40cf406b7034f81ad420600642429e018b421ba063742a7218700a5a614e0f24853f09cd06144309a17f40c0c18e24c7d01e3d0c1a064a4327819300c06078e4276863f00790852e025382b5d22f883544355a199c0cd8068e03468acd8281a0aa0273415d009bc04ec0c7803b741eae030243c72190c2ccc63160c06064a419601954226898cf03c92635422f80e8f4343a199c0d180692313f16570c672180c0c94832c032a818340f1e91344c6781e491eaa917c435521aad0cd4066c034981a34c4fc08c028a415d01dba0f57018121e390c8604ed0c60a13782bea060f41e424be87d441e3d315c0792429f8156d0a3603c84c41a129c22f885ec01aa21aa921d40667033501a1c0d0c04bb09850f6f48be217b006a886ab4834a199c0cd8045a022b81a380d1a12fd08400133826a409a00c0604cd03252183430b81e3e040087fe0c35a08800884022201d901db80ee4077403bd01dec0efa877f01e001d290664057e027a85a7d0bd414a430ef16570aa005e3808d890224bc1a199c082c06870263209890a985ce60b2e16a40b2b861c82ebc1dae09f415ad4201011302aee046d4b77026283ff0611c0748074c03aa01d580758075c03ae81d790ebe03b00199052902b78615609d8053a025a0270829d012d0286c0c810a5c61260b3a057b30a505ac0ca516b00bdda13bc09e403a843a7a3d781e340f662b6515f54719854e82be060fd05580811439520d800d7e0c781199183d02cb983883ff01e780f4483d2027a97588c01a1074305e861503bf01f540fc607ee03fd14c683ff060ad0778180c0ef907fe0c07860180ffc18210c0201ff007e007ec03fb94c683ff06075107084f5303707fe041600fc00fd8103a4333219ad0cdc86670336019bc0d66035c0356980b83ff01f3c0fa684f52f7907fe0c0381ff00fee526609ea5f1207f884f525ef04f52fb507fe0be9a17a82fea8278027a81ed10ff8077c03e980fc00fd807f70a37117c83ff05f5c20c017ea03e980fc00fd807f72fcb0841208506bb4b5706bf8bed21f540fc607ee03fd045f12cae03544355a1ab50cce066c0337819d40cf6066e2b13169f497ba5f0c63c41ff80778077c43bf169f8ba9213d42f9c83bc03bf17588be5a1f740fc65d622f90861503fd97588bb905ee82f860c78097b97bc835da0d890d7806c6038e81c5c10b85eee1070082c2d3f05bc41860186c0faa07ee03fd017082f4282140bc1a55a82f1c03e04bc781f190a3617a847af0fce83dd25d950a7e0455021f20a211eee1b2e0400956a0bc1a10350d7a86be037181bd02f1807ba4bc700f812f1e07c64bb2a14fc0a36045505110f231f9d044b0aa0046d826f03d781eaa04be023621f1908aa0512415405148203219990668866e4333819a80cde06b3034301ab40b768eeb04db25c9d05e004bb427611028105010082ece176c43ea81fe8bb045da90f9e5d620400976042fd175d83f501fb8bac455a808d895400bae213b47e0455a82b5a954020470aa62d3f07ba43daa1f192de20f822d3e882c438ba1b1806c40c78107107fe03fe01df00fa603f003f601fdc2ad4170a0b9a2100822c603e24b520131904c48e2b0275013b40a9803dc43da214fc2e5007bf4aa00408908da8667027d897c83ff05c5c07c497274b5201ff82d8604c64131213b409d804ab2de905322ddf05bb4203219990668915a04db244910cce066a02de81a1c0d6606b2018c2098905d02d560b768f5407918131904c4846d42a601048080c86664502a199c05d025f22dc416ee0236211b52e06850c04db0f698b5205bed09d804c74209010190cdc8869220505bb422601019066889b6433500bc0b53c1ed107b887bf4299014fc0a365b1a0b768675419e23c8c1ebc0667033780d080d6e06b6025da0bc07db416ed0ffc04b5025d0105822c603dc4834811b107c484ee029f816f90cee9540033681efd0d16051b075985b1c3da41c3d0e2686bc036181aec0d9c328a0a64055b4836241881be41ff809d4027802770131d098c87b441ee212d897ec14d4761408f00b6802dc4387a1af00e16059444f82123c79b41c550e2c86bc01b001c3c0db6072a016e23fd456641a1825dc0d800e2445ce0d0e90312b2104fc42352142827bc5a682d2e873401d905a3c3a641ce80ee4168f0ead1693421781cb907305a3e2d1c874603bf81d7d093c41362b9803a403a501d500758075c039780a302cda074f49db053302cfe824c024d848282ce967d82cf074b82dd20b710b7885b402d9845cd09048851435e00d800e3a0716030a218080b9685661fe502680276859410928165b42cb059652060823402330119c0cf494b60333845f00d0e04c7412a0fe982ce8595c0e9695db2c651030433da19b00cd606ab081d045f0ab541674b24c53812074866e48ad219bc0d5a45f22c4216330b2025908b1940bb00c7e858f0adb15db02cb874b8a3801d2d2bb6163b0aec11b3828e80a400ea6875247b7a129c0a5c163022f9041d08f0a4950ae7c0d510d5686ad4333819b00cde0687034701a340cdc04c2425a012dc099c106e080d020042a9015500aac024c024d8120906d886da436da1b710d7806be01b001b180dbe037801c000e300e3a06f4038e01afc0ddc07160395818510c2689750657817f41eae0cad41d423b98083a11760afa81d490a06827c4206a105c04184e42094e052e0af3845f0098e94804343a1a290a7a0667033601adc0d3e10dd0a9d03544355a199c0cd80687034701a7806b804c24269a437409be153a15968b25411e0b238387a1c490e2686bc01b001b0c0e2a070301c811d5838920d800e06496e0400849e0a6e8413504400442011101db80ee8077a0a6fa145c2948155a03b5a56c122f883544355a1ab50cce066c0337819d40cf6066e08180165cac4c165c2ad415870ac80567d0cce06750359811b12b46841602032452c8a0c4585098c831002a6063c8333019e806a806b7086e856250cec833c4335019bc0d0606b607db218f10620457a0d0e868b4333819b40ccc067a033b811b508945296080415770ac0a1a2d0cda06771f9d04c74131215301f9c85bb419e23c8c0cde1157435b0d32825300950082403b44236a14c81e460f5e03b621da90a36053f077d050282dda15340a96103048e4219e90cf68667033601a1c0d6606ab0263a13190c7682e81f0315100a96011340b2e1182083c013dc2a80046d42a5040c1239084fc433d219ed0cf8862202558199c0cd8066f034101a1c201486ab035d115e82dda0c810cea833c4333819bc06a806b7035b043741d0c0fb6431e219090c5622ae1bea84a7029701a1d1a4a0d1208ea917c41aa21aad0d5886ad4333819b00cda066f033a81a5c0cf606960337040c009ee15114a89011b50c6c04ff427f212ac0a5e1184080d023228e3044d296d04754a76a45f10bdc0354435521aad0d5a86670335019b00cde0675034b81a740cf6066e081ba18d80c6a14f50a5b2112c044809fc023ba14ec287411d508ae045a0119011dd080c852f025582808226853a00b2e046d431191c882cb8f23833503408276837d5094e052e13ed0fe9290904ab08271192298f076247d68c6188bca1b2d0d9c86cf435e01b0c0d8c0394038981c880c28861342ce816e910960b7205b885b4295f070f4389a1af00d86039027e9117c2345103a4333219ad0cdc86670336019bc0d66035c03569499816e216d08b9c1a1d0cce068c03490eab81aa21aad0cce066c033a819ec206011aa0b74914f42d68e9182ba016e905b8864e02d7a20fd0d781c361edc11d6207486664335a19b90cce066c033781acc06b806ad02cb845f07da411d506409080023ba0a6009aa84d741212133925fa85a702d5813780bba05ba432121c3d0ca606bc038d860f823aa40c008ee845708d504754253814b81bea8ad74343a0d111e340f660333819a808ee868c0347810d475b443a88e2c51b822f845d20d5690694336019ec08ea917708c2114b83ff01ffc0fe407f303fa21fd40e7a073e03bb01ddc0f3807cd03ed81f9c0eb69404424a015480aa80556024e0125c093403c4424120db10db486db436e24ed80d7806be01b001b180f66837201bc00e000718071d037a01c700d7e06ee038b01cac0a3406144309a25d4195e0f5703dba3b9809d6140503d6a31e0195a85960a0aa45f106a886ad4333819bc0cea06870337040e808d8846d475701154088c07bd4283a0a09094c027c4261212cc289c5045083c02100803840682de21ffc1d628f6f07e0011b108da87c3422a811180a2691b50a0f0c72237107ff09dc2120c27f693fe028d03c483ff840e005181eb60ffe13f601e2240e0085a4e1a2796056b27e5071501ca13ad83ff84bcc0f5a9386463c21aed0d7e86c241b121af006c006c3036301b2c0dbe037801c601c740e5406ef038b81851275a05fd07ab845d80f6684ed021ea10c80488048609d001ef519908cbf43472199c06a845f2083a13c80979938683ff8108c196287ad4333219b90cce066f035981ab405984ef20ad64bce20340eeb03e1a147047144e9d04284eaa06d886db436e21af006c006c6038e81c580e56061448e2061382ba0feb898284d1826a61852040093a407718613810023b8c0c28939d1dd5050649c7050781540f4082ba031e10d7686bf41b121af006c006c601b201b2c0e54071708e20e42828d851382c6858c828d827c810021ffc270c87ce477124c7905a0495e0ffe104d039e81dd80f3807cd03ed81f9c0f5a930503d9a4ddd0a2e03c442cf925c8100216f10ffe057409a7a154c26a60614438ea1c790e3e8722435e01af806c006c6035d81bb40d9406f2037f81c0c0d9e040d421fa159c043882b842b7a12180b36130c02b1a1ef50bb605dc25f30eea42b3849350b364d1e0ffe130e03dea49710b36134009a304c7830a44c6021f41c790e4486be036301b280d9e3ae2040085bc42ba008f00a66131e030a21c750e3c871f41c821c8910d006bc035f00d800d8606c6035d81bb4072806f2037f81cb00e0606fc0367810350ab6843f42b3812180ade91831d9d0200421f21b2d263086bc02b3896082de215d00d9886cd435f00d800dfe070302b7a0bb02b1c080124ae87ff02cb0167c0788844d031184c089824421421f4129c0a5c0a020d2e918243338107804203b6e0b7684aa012a086c82278506828d809f028341ffc0fe6885c424f083b82de21ffc04c002fc0974a171c0ef607f343aea1278871c1ffc25bc12d743b781e540f9c8755424f010b80400859d24af07ff03cd80fd10eb4849e02170470c76b41ffc249607f203fa81cf40eec077703ce01e740f9a07db03f381d6d085c12c242ab0125c0934048241b6248e036dc1ffc207003c4428d023890550051c028f81f0d0f7a9259092e24a540ffe12a24241811340c4612ac03d9a4214086e10fe0a5c11d04865a115c08b411e74904a199c0a160697211f0574024120db10db686dc435e00d800d8c0364036581c740e2c072b24c1023c0797015d00b36127e41c021c090e0686bc035f00d800dce071501ca01b280dd406f7036681c7c099e043f4309a390410e415d024dc8567022f810f90ade89a04366242140b6c083b035f046bd0c2886ff018005638100215d0081a86bb435fa0d890d780360036300d900d96071d039501c5c087e86144309a471010e4495092b40ae1139c080204008596092a1255810024934206c1aed06c486bc036300e000e3a071723ab05670552843e8100216f124848250025101d35093c042e076c04ca891621d29093c042e08e1816742466914f41ca2476839541af006c00372038e81c5890541674133605ba416e216cc10be864e1dc5121d41260126c0aac048241b621b6d0d78036001b901c740d7e0716030a246908dc415d0241691a4435da1afd0d780360038681c3c0e3a06db03950185123d8059d07fa816e90c9c16be238647862370185208ea91f8023ba47fd0cf88667033781acc0d7410dd063904754333019e8080c847742b1016a8161411d50d4686a64333819b00ccc067a033f0101908ee90300219908e816803e3905a005ba45cc82dc8333019e8080c903002b1012b886e416740b7482dc42d9816d022e68851435e00d800700071d038b01851195a184e0b7482dc4327106a87918472008da846b422d04241081e020821b9054d081823c9031e4112c203426a42de41c3d0e248713435e00d800d860715038180e400c288fb70c2705bc4265a13311ff005da0b9705a305bd011cd119c28e20b788574032520e510d78038001c601c740ade8614417603028100210ac206c45688cec0b400b7482dc42d689a184c1840c02330046c48ad8efb833aa0cf10cce066f035b81ad84bec0d510d5686ad4834a199c0cd8066f022d819d40cf6066e08ad840682d90167416e4115823bc176c2b1c1a5d069886670335019e80cec41be0b7685ec02f705be81002086021ec0a60844416f10bb409621f803f7e06d8039407fa848283ff01ffc0fe884f50eb707fe03ea213d43aac1ff80f4684f50e9b07fe0397a13d43a1c11681e4611b20d0e0f1d427684c682dda0c81222616fa1eec11d60ccc8f3c4798096e833aa19dd1ebc0667033680d080d1604bb04c5059a02dd20b710b582d7606a886ab4356a199c0cd8066f033a819ec0cdc10301ffd066b47680fb482dda0c810ccc067a035101adc080c903002bf81909089844b20e1e8713435e01b0c06d806ce0241210dc21ec11b5205e833c4188019bc0b7c86b603158fb682dda0c810ccc866b4337226d90cce066c033781a080d0e06b301ae01ab421ba05be431e218ac05e006424263209890c3e3bbe099a138e0ccc067a0351010192060057f0226011b5209e160a0d6e190a0b7686664335a199c0cd80687035980d7019d004c7486e816f905d018f20ce8068701a8016ed19d004ec02df2131d0ba405ce02568e9d81aa21aad0cce066c033a819ec2060407e0b7885fb080c87ae83c1a0f510b462ff213220c8205008697434d21a6d0cce066c0337819e80d44067e0353843390b06822c0aff0475423ba4200847416ed0ffc10b80311842c50cce067a034a040c008d68676433500d30211e8280427ba1734214a85df0bdf06af41ac2199c0cda067a033b840c0235c16ed0ffc0675034b81abc0d66046b4140215340b9a031c42ef05ef82dda1ff80cea8676433ba0cf10cce066a0336819bc0d38034c01ac01ad80c46028042e6817bd0bbc050e42a3831c84fc8212831184fe82d50242823aa15d00cf404774241821c821a81258089441f60b7886cb4367a1af00d8c41ca08ea8434021a881982d5011b5048486764335067d834a21a550cce066c033a819ec837c1c54072807221357103008db0254021a04d2840e014fc2adc195c42fc0d510d5686670336019d40cf6103008d906bc035d8c7883ff01ffc0c2a074603bf81e980fac03f203f781fec0ff887f543afa0cc8093c04f502bf104d833b219a81a94167420800200441c021042084870f438921af006c006bb141302dc442485ba863c21aed164686bc02da01c3c16e40840083c101a085825e608ea90300236a11b10448045708ef097607cf047582260160d06a4866a033b03dd008ea844c0236a160d092a0ec10d47044d08db0666033d0101908ea8c740236a089023bc27c04d0422342ddc18510e3a8722435e01b180d7606cf0639043e83ff01cbd0afc1d0e040085bc412801288132419d40d66098708db06664335a19b90cce066c033781acc06b806ad1f690f6908db05bc42ba03dc50bc403020c2905bc417900bd0309c0b710b7485b3109f0574037f00e000e1e056d42dd216b42b1c0d900d96390a0b76867a433da199c0cd80687033581aac098c8eb31f71047547eb83f350d0e86670333019e81f58101a04a804c74343a199c0cf40f74023aa11dd092a044c08db047542dda13191d660f8b0203212e8082c0c7402df211b10d56849612f105bb433aa19dd0cce066d033300d500d163df610ba16fa0b3a32b6064089910c7705bb4190226d912f60642432a018ac7c6416783b1431d077741eed174a851b0f85074d42d900b7107108713435f01b0c0d9406ce02ba0e42824a8125823bc3e550d78036c02412228d109208a20b75057401b201b2c0daa070f021fa233810e416e90b5a120a1de416fa0b7686664337226d90cce066f034381ab41d6604c6417805be821a0095013ec131e1d6604c64263a16f904a82176119a11ca0d781bce1ec00477424b08c282cf0c61842e016f10ae821be1ea83a9e08ee84950236211b508ac044c080d067b4749019e90cf68667033601a1c0d563c02092a022c08d90675433ba199c0cda066601aa01a2c780416f10ae8222e1d1e83204343a1a2d0cce066d01aa01adc0d6a0ea20321218b44d641ff810228332039521d790f168360035f885382ba0f0d828e80a480520052315ef0f050b770200435d81b78081a841709270200416e22ba10e1e841712c305360b5f0667030e8ede821f21b2d0d9e86bc036301c5407280722044e032bc309c259c33d40cf11d80866f032e818b40d6c18ee0d0406870257826282dda19990cdc8667033781a1c0d5a0ce8075985be82de2184d0c2485d41dbb037c038681c3c770c1af006c806cb010e043c82cf078b8337226d90cde062e121b06c3072105bb4715833a009d80ef1080d045b080d055b437921af837d416d00b3c045c0239a230c16e40c4031e4131d095a16fa09da12be08ee84960225046d87510ee9841b8a7f8190219ad1d8a26da0b78865502f3060f84b0871d841d861482ada16dd1db40b720cbc25f20ae8064f06050666080d032802cd05af843c86e6876305bc8169016982dbc1ff80ffe07f3044e07f48336035c82da02dc81412194804f885420c95063c432f00c8111822d5a0be6172e0c5a066c01ae0642821b84dc8333899c8190219d506788667033780d500d6e06b61d510574010e043b826ba135909d6133a09da04aa098f07ff03dea145875543661092c022408db04cd04e107ff074587bd8751064282768131d098c84aa012a09fc82dda19780c76863c43178899821b057581b006db874b052682a30196809048ae205b9029015ef036c039683a34241419b0335c235c395c115023a413b00968131a0b6c196e0544192a0ffe0e2a01e2212700afa3a120cbc061f0c790e3c071aa39f11022872a41b001afc10a6233218da8e700735839c50e3a8722435e01b180d7606cf0429896884160613838aa37d90d780426036589688216820ec0b7887ff0724810fd0d9686cc435e01af8072806ea072b81ecd135485bc42f100c200b9685d6196b052e02768129c1bea868741a22199c0cd40666034781019086804d742fe8e2c83ff832f9086e07b346faa17fc0c462d96043810f60b78895d030a22a0c0c06269e04140a7e435fa0d800e54081102cf8c6d8216820dc718c17fc0a7c190a06d8039405d1a20440550294e1058185209d824320b7687ff06ab037cd0a5e0224024b011b50cea8676433ba199c0cd4066d033301a5006a8067201a601a2c1bea07b342be838111c1604064105037d819e005be42ee8d7482dda12ac1a5e04330140216f90b9e104e0b768dff06d8810191a5e16fa0b76820a06fb037540b7c84ac0131213f1096e13de1206080209da04a7098f020042dda1ffc19a4057d069001ecd1b300da306e5208281bca05be44818dd582560131d04c4854b0152012dc082c046c433aa19d90cce066a034a00d3009ee031209fb020042de217740b96860204b0808010e3a06124408a22e0395416ed0b788db102df217741a5e04064335a19b00cf6081542468120906d886db436e21af006c006c6038e81c580e5605cb440881808309412b0098e854c0152018880c7886b3435a2199c0cd4066601a60101908960a020b768d8806ca816f919e08715438b21af006c006cb036d8d77823aa1aad1a0a346a08ea85bb435fa0d8906c006c6036d81c5c09048cf00246816f9148c11de0ffe05dd0674034bc0f6e8d674105035d10e2a8716438ba1af006c006c6036581b6c06c40482463c0125c21f408010b7885cb441601808081a86bb435fa1af006c0071d03950204430a410190cd6866c033d82055091a048241b621b6d0db886bc01b001b180e3a07160395820b0678c16ed0b7887ff02418126819a407b3421b815f419cc8ce00416034341a340d200678016f90bba05cb4301034bc080c86664335a199c0cd806750359819ec102a84950236a34c50cb80d30013120bc031dc32a030a413ec31e412ac089604c741312152c0548025c0236a19d50cec8667033501a50069804f709f906874345a32390cce066d02258cac81aa21aad0d5a86670336019bc0cea067b033702055080c84950225846d823aa16ed08040c8e0678034080b7c86ab466d219b0092a25de0b7887ff02ee812e819d005cb413121edd0c0404a6065aa0dd10dd486bc035f00e500e3c0811195f05bc43ff81730095805cb4263a182c09d81ede09d804b6098d0ce34408a337c1ca4338010580cdd0c270715435e01b2c21ec1c890d8c06cf087b03544355a199c0cd80675033d811b108ac205609da04a7065a2131d0d0e868b4333819b40cf4067718eb020043ff810dc197c87b342fe832d10c28820a154d052e196d07ff0219010dc0f66852e02768129c12e0131e094e135e0a6a13760a5c04ed02538ca1820f81088203427bc0c1a192a10fc16f20cf40677040aa1254236c1c750e4486bc036301aec0d9e0c78087d04c74343a0d110d1686670335019b40ccc067a034a00d300cee0406440aa112c092a04fc42352115c27bc1a1d0d1686670336819980cf4067718ed03204297013b4094e04c74343a0d110cce066a034a01adc069804f703212187c27ec080104281036080c8815422b0125423640801084e10360ce80350021b0576863421af00d760853041d88848365810b421f416ed0c5a050e431ba0970455c08010ae80c0406172110808860222023e811f80ef6047a03b622ef90a3a04fa023922e2d0daa86d6436ba09800d7806be01b001b9c0de60394036500dc00dd406cd037d81c480e3e02dc42dd230c90a9e065a029f81929099e043d43270087109b68a830965028842ada19580650192a04008bfc0604830710528052a03e1214740ab6837c437da1af006c006bb036b8214c08e6845d081b0c0842160214d0d7686bf435e00d800e1e071d036d80b710b74885c05fe8120917a48492028e80a4857bc0b485b242d50603412285e9c2f490550296205080ba605df02ff00f7807be03dd8b9d811e0b0f82ba00a4015fc02dc42dd2169817cc847b019102e9506f886fa437da1af00d7c0360035d81c380dae085302d7a113823a42f4915fc0533016e216e9091405ae05e9a214d0d7686bf435e00d8006f8071d03950156d10b8065a0c9508b6119d0afe016e216e91798085304208ba3835da1afd0d78036001be01c740db6072a042e012090b6a0492032520ca02adc0801088404430111011f408fc077b03b5a0a4008e486d5436b21b5d0d7806be01b000e500de40712016e216e916ba832803268282827d0ba1814a014a82adc25e412be120a0c680b98416901dd45b2410b416a80afe05b182dc82d6083c85c282e2c172487d203d5210b04c842e41085a2d5215fc02dc4216825e40f5c2d8e0400844203b3a148c085808c808e90200413002d8016e484420221811f40ef6042d04d2808e10daa86d7435e00d8007280712038f8213816e42db81596083b042e0a3f810020a500a5407d2057b82b2c1540055b44b0837c85ae0320857f05ba84e620920092427360478047a023d8b4f82d9864a8343a1a2d0cce066d035b81ad40c84865d0c790afe016e216e90b5c05ad161d05bc458a81d7407600b23059282cec05b8870f438921c4d0d780360036181c540e06039004160184d10fc1852165805ba4387a1c4d0d7806c3038a81c6c0728039004160184d12ea06570518064a8243816cc10a28360036b81c0c0e2c2a8e0400842a081b06bb435fa0d890d780360036301c3c0e3a0717016e216e910580851432b8613857f016e9090e048a02d7016b4584c16cc428c20ec10b2885c035e00db0424c0801085a0859421fa1af00d9a86bb01b001b5c0470845e081b070f4389a1af00d8606bb03670214c21f41ff80ffe0ab2423702b2c0fa807f443af2214d0d7686bf435e00d800e1e06db15c102dc4387a1af006d806de02498482842a070f82f50614856602dc82de2184d0c28860b02fe8172d150607b24297013b4094e04c74343a0d110cce066a034601a3c099c134e0b68120a040087ff0216810a80eaa075b43ae80ec0081a86bb435fa0d890d780360036301c3c0e3a06db039501c5c05b885ba4241220b00b6a28460ffc07ff052c214b00f9c87d203ea21f5c0644064603aaa1678544c240c41640ae110e21b360470882c016402b8821f208010d9686cc4366a1b390d9e86bc035f00d800d8606c6038a81c380dae0703038981c88105805ba415c22898083408e214fa843e4365a1af00d76045e14fd05bc4301018510bac136e0d76040d0401020042ba010f90d9686cc4366a1b390d9e86bc035f00d800d8606c6035d81b1c0dc406eb038581c540e360726038701b5c0e260722011c216e9106605af41620103513d684e6413a2182c083606330b2b07fe0529a0ff10eba883b10b907fe03ff8292c0ffa07f443af21678140c27860ffe0a4243fb229141d84206c389c2058355c1678140c084113bf07ff050381d6d0b4628860d780360038781b6c05b882480905045c024120db10d780380038780ae105900b720b788613430a227bc0c9c060f42dd2179c0e24887105710574030a215c90c9c058a0b5f0a10016e216e90b6805b30428a120906c0036c436e21c580d7806c6041601c740e5608400c2902004387a1c490d780360035d81c540e06082c139f0a00139b09f0139905bb4337226d90cde062f121b0200422e0117843ac1170241416ed096e025c10d904064339a199c33341a1d06888667033501a300d1e21820490229e0b788613430a2182c44bc16f113ca06134307a0bd00bce10720b78890f020e215a8488c167813ba048242da09a081b621b710d7806c601b401b540e1e072b011c20b710b7485b3022a216b032540ae10ace1036139408410905082c0571059f041b21af00dbc071501ca020b00b78843e4249a1b350b6c083b01b0019290c288703018000ae10acc172e0ccc89860190219990cd68667033601acc06b80642432e863b8309a18510c060602032520c102e5c20e041641af0387c131d12c819ca0b5820fe087c84934365a1af036f419e823bc0e210e248713435f00d800d8606ff038180e40111215ca0cba232a0528052a03eb81d550f54852302ada0df111a41bee0a9a18ee0cce065e0359863b833d219f10cce066f035981ae812f6225a0d6618f20cbc061e0c7905231217066c033d84778333867a82de218510c26860a03060898826ba25981a2419990cd68667033601acc06b8225a0b3c258e0cce1ace0cd41a3e11580d320cd40d120ffe043e0eb706bc035d840d811e011704ad416f10c2889370c2707fe03ff8255811d41fd211d407ff03f9820dc0d7606c7036f01b880e2a071b01ca02044087c86cc4366a1b390d9e86be01b001b0c0d8c06d2036b81bf00e44046f4239a24900c2886134494093283278192905388304030105cb8100216f109268546032520c000b9682f402f381070206c12480cae055b4327864a82ce024710b6c049203252156d0a68115209cc183e0400840d42de2124d0540054602a18243c083882b402f18172d0c1e231e0b7882f2097b06ad0b7d04b5098d07fe03ff823a5047808fe03f981fd1120010fa0e2e840d436303628365a232c46a415d011d4848f0124010f90d9686cc436721af00d7c06c301ca01c380df807130408816dd05b8855b4194087082cf08c983ff01ffc11980811047081fcc0fe888d4087d08410241210f90d9a86ce41b001b0c0dae071302cf08ce836301b7024142330408c1b2d0d9a86bc01b001c540dcc231a08e884870b7508370729085e1023065e0c850473443c86d782ea0612844e0132d10521332111c1c4a088e11b60b7686b741ae2199c0cd806ae0355816f90bfc174e06c006bf081b043f436ba0d80366c1ff8115e84f3027a87af83ff01d7909e81d3a0cd41ad20c4416fa0cce1a1e0b46087a0add043e416e21b390d861c4e05b887124389a0d800d8606d70367087782de217c80bea172e0c3a16fa0c9483000b9705bb4190222400c848616030b863a832e818b031dc0d8036bc17ac0bda16fa0c9805d7060505bc42ba0158d05d805d50c2905bc438a820b00c288613443d015c9057082ec02f385cb8381a0d800d9a10fa08e88486087f04824206a1b6d06c01afe06c01c0e0b4416be0c24861342ea03028203216f90cdc866f0d5b071d439121af00d8c036c036781209091410fe099c134a106a21660d780e520974101a0b7885fb02fe061282ba01b2c0e1a043f424505af835e036c810021098206c1b6c0e5420c60b5c192a0b7486144309a19380cae192a0b6805b30241216b80914064a421fa20741ca420dc1b64193832540db00728048242da864a839121b180d9e10fa0e2a86bc0365843e835e00e50325416780b640b720c9485ae09050475429381f3023bc16f10be802f80b970200435d81c54081a85bc425e010f90b9686cf42ed01b180e4418520d781b2e0df886c30367043e8203211dd0cd6866c0cf7047543ff81f340fce11de0ffc07ff040381fcc0fe887f603e700fd00cbe06620c9507fe01980198c066407fd03ea01fb407f8192a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2048 code 6399 8446 == neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 2048 code 6399 8446 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩, ⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.sepC 32 (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 34, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 0 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩, ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 65, 77, 85, 121, 132, 142, 155, 193, 201, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125
