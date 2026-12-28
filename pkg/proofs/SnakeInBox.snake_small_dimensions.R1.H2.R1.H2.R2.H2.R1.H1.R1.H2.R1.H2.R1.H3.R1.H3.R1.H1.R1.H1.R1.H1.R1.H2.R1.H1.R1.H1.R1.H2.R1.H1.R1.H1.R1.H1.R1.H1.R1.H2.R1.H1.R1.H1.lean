import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 9329238147)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198697607) (.fork (leaf 79724190736521) (leaf 97316511015049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239)))) (.fork (.fork (leaf 118208171532423) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 18143619751945) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 18143888236557) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 1351717)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 33538124898341) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 100344827939109294114947140))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 121509793849541) (leaf 121509793849485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232238784583) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 114912858267791) (leaf 122609573945487)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122610110881943)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142662397308512430458568856))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 141302345490649) (.fork (leaf 141302345474265) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732019261))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926621089857) (leaf 141304358772929)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4276503))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))))) (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4276551) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4555261) (leaf 4407807))) (.fork (leaf 4522497) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 123157382692916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9130f898753450521e4b0f1d8e0a612160cb29414c2d243b66092b058d877243be2090b059a832cc14ea21d10e9d4f72610021fdb041d830ec3c96154b05a5829ac12d60a2b0e9c82e242d8215b89564c2004169216bd05be82b6c3db615db0f2582d2c1196082b059587d2c4f6225310ec482e2466931db11238877227a932b7114388c4c410020b491b248c52619220a911f24c599413c628889b24c2004169216bd1bf882cc42e621e010b8087d241592158904c48338419ca1ee51cc48792c15b60b7d04f18962418760b4b0a9d8e8241565258985318244a731316bd0fed878ec7fe20cb305598e22416fa16db0aa585f2c3b560b6b1644c234469133c810ee98236271133c310b5e4a2262d7a0b790eb582dac3c96154b0fed878ec2db6091305598f4262c060b7c9684c76342c19350984bd854c24a131e5106944e42613c629098ae98222a6213166504f18244c16f21fdb1304c792c3ad53a098b5e82b6c16fa160305818278c1226083b0aa58772c12d61f9105dc4ffc62bc61d4d0b894dfc610020b490b5e89ec44a621d8905c48b1c43c960b1b056d82df455e2153b0e9d82d2c2e961e1b054d8a5c255e308010b5e832cc1566160306818278c2ba60913061d82d2c19361e75053a875343d420b3495b8c5af412560b2b0f2582d2c3fb61e3b0f6d8c8c252e326b10ee4877c413e21d8104e0899c63cea0a750ea682cd264e31e4b056d8f1c618a60b7c9638c20046562247184f885ec43b0128719fd88d6c260e31d8104e0829d27f631e2b046582cec5b6127b185a487ba42dd21dc899d8c24ac47631e4b0f1d8b6c613a60cb29ad8c5af410562a510b5e878ac586208cb0b0182cec156526b185a487ca455631665040a4cac6100216bd041587c6c3c760cb305598ccc41696171b0f6d82df41a061e75053a8753467a1333185a482cac3b921ee91a98c76c4171125318400875843ec21d809898c5af42c961f4b0f258232c3fb61e3b0aed8c8c615660b7d1e18c580c70612c31851582d2c1876383184f18244a50630b4b0f6d4c0c6102a0a2b05a58786a5fa31ebd13108778c68a13bd185a5830ec668133d18f5085eb416693dd18f5e826d43cc216c30b264e7463d7a09831b684c7462c5621d18ba582a6a7da30b7d1768c314c156536d18ec18582a4da31ebd04ca8b34417c6164d0ae185be259a30c010f5e82ecc18062b5104f98b9442b4a1dd5059c82d0418c21f7895a8c30042fc6164d0ac5829842eda15b492a8c558c18b20c7894a8c7af42a7208c3061c4f9463b621dc89728c2ecc2aba0c0b06864e946198a0c4e9528c2df43c960ada9128c244c78a32ce10a9d4b14617a60b7c9a28c7b0c2b1524518aaa82df270a316530fd885cb260a3154b0b0d48146189e1fd305a74be462e96086a9bc8cce44127527918f25878ea77231e3b15c8c792c2fd533918aa58556a47231d630b054f64619aa1f350aba4d64616f625610edd8557463231de7055e48646180227110eae88e84157a09bb04f38779c3d7615fb0b5d876ec3c0e0b7b05d4829c416821ee105188dc462f4215489388c300472221ee10ff082d043d762de104dd8201c1a5139119e0889304197a15490f738779c19761dbb0bfd82dec1a5222118eb4828c278230bb313f0834a42ff60a07065d85eec3dce165717f0c2af42aba24e093f0c7da42ed20a310aa4875ec7bc309bb0afd4b786176608bb0f5d832ec13761ee7062b8ee8447412ee18ad0824c26dc316751370c30ec16960c9a9570c7f7419d132e185be88b8618c61f129e70c574412612ce185a5830ea69c339410694493862fba09f29c70c2ecc100e17c70af38315c47420d29065e823a4107a099511b0c282c13e53d6184dd8b5862f8e09949ab0c89841329256185d9825ec16f60cbb0edd85fec3f2e1de70694827cc107a0cbc9930c26ec3af522618ab2827ca78c30c010f5e8215414aa17df0eae82af44a42160c9fd0c5aec3d4d2fa184c5827ca6f4309bb0be349e86137615e69dd0c32f42aba33a1841e827ca474315e7062b8b68658020abc9ad0c7af4102e1d9706018c6863d6617430ad94fa86197615469750c7da41a5136a18ebd8201c46021e309550c30043d7a1f1904eb82ddc145e0caf0bc78201412223781061c8bc86137617869b90c200413421ea10f224ac8611b215789990c7e94118a15449e90c278410220b409a90c255417e9252193e087a9a7243154b05b5855e262430bb30bfd85c1c3f2e2c209b10c32ec3dcd26218bee8778c2c992a218f5e8220c3d0615b29e10c59942af12c218694827cc484316091c10c759419d1282184008d004169120219ba0826ca7f831ef5047a4bf063f4a0cc50f2249f062d7609e69de0c5aec198d2bc1845d82d02678316bd0ed987a8c53812dc192e08592a6b83092b12e0c792c3fb6334094e0c5b8c16f931c185a487d7c3b913ec185a487ffc3abe1dc89360c7f741a513ac18fee875741a5132c185f4820641a513cc18bfd834a259830b4915a0876ca49831efb0afd832ec13761f970af38bd0658020cbc9ba0c7af42e46092306014ad0618e61dc899a0c2e2c13c617129ea0c55c416812d418f258756a6a831d7b18c0854c272830cbb0bfd4a5063b0215db046587d2a7c831e4b0f1d832ca6c830c010f5e87b6411860b411120c28842a713c4184d482af258830d23049c4d106197609bb045d857ec60830b410f04855227f031ecd1dc04be0613763781862b8b00477031d7b04038579c470315310498832f4157a1f691cc0c56a41a512981865d822ea63031e511d80486063d8a16230fec4ba0612e20b409b40c27e412f126818afc87c943d721d391140c5994790309e30bbc4b2063d7a17870fa382b1c102e0c390a9c8230c18060c831380c58143b093b018ebd8ac06100e3301849888c062ba20d289e80c30043d7a17990fcc8300c2fce0817060b832ec137617bb04bd8201c177609311100c34a415a20b409600c90041765340194008760248031f8b0425827ca50031d4b05a582cac3b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb58eb582b6c67820b789ddac792c3fb52bb58f1d82cec3c9608cb0495878ac656925b5840082d243d020b310b988223c3d1e3fd89b5ac792c125627b09d5accec47f6232b593d882e22456b16bd06818780c696b0ab31e2887c4a716b1e4b0f1d878b4156520b59c1a8c0d27e6b0cb30ea1878ec3c9617da9d9ac3004474209bb0f5d82d0414a2153104bd82dec19761dbb0fcb8779c5b412e35855d8d8d62d760afa931ac26ec6a813a358498854c42ba22508911ac26ec3acd3c358f6882d02586b1ebb05a04d0d63aaa1d80921ac314c3e0538358439876ca506b2f210ebd4c0d6100216bd0fff8de143b2a0b950fca875f42c6e09370efb85fdc2f3e0c3f0b1f824fc167e0d01044082ef418fa166f0b0c8c854572a2f95112a8598c56aa1e4b050d87c6c12b61f5b053a85994102a1ee90b448dd9256ab0bcb0495856ac3ad627b10b32820543c36091b05a585d2c1936153b051d829d419663ff106708b22244ab166504f18244c3fb60a3b0f2585d2c1256091b13d8820525f2b0b49055c8fb14772b0aa50ee44ae562f5216e905328fc54157209e3048987f6c18761e4b05a5856ac3ad60c9b0a9d829d419660ce10ae98d2243fbe175104028577473f1289585d4855ec2d761e069f8ac205414361e1b048d8792c1696174b0ad5875ac1936153b051d829d419660ce104028e0c410c623a50f288d2245dca0d28990ac2d24544a0863135285ea42e9216e905328c794102a0a1b0f0d8792c169615ab0eb58326c2a760a75043a832cc19c20c130ee98ac8263cb1db30b92877cc55c92ee58ba885fec12623ae5865d825ea55cb1e0b04f189d943d6224e50aa58839249cb0b49061582dac443209889072c7ffc2ab608db1bb2c29742a59276585d987c942bde2265069485fec140e2865065d85eec16ce1ee70b2b8b00413e6155d0469822f4157a32658aee82e7244cb1e510eae82ea41a1a0d070edd8569a50cb0bb30bfd8281c197617bb0f2b8595c580209f319d2c55742c1523a58a98825ec2af60cbb0b5d85fec3d4e0d290eae834327d4b1dd306598ee44664126a585a488c942a960d2b13d887724154a24a49a52cfe842af524a58b328278c102a0a1b048d8792c2e960bcb0eb5828ec16f23ff1046848c962f961dab05b58226c10760a75043a8ffc419c20c130468885e416f21fa5046c4a896584a1ee50f748f9144f612c2585a48d5142eca3ec514e285d24169239c50aa58772c1356096b0fc8856e43e4a099918848338418d22fa89ce2c20ec706129c585a489b143e521dc89f62c24ac3c961fdb1c1849b164e8a154b0be5830ac3b560b6b041d824ec171209891ff8832cc19c208d104bc8591411b1274585a4834ac2ab61dc911a2c32a42a593d4584898b51678a20ab29aa2c5994102a091b0ba5828ec706121458af8877227c8b092b0f258572c3cd61f910edc4a91618022cf9065d825ec2a6209310528857443da20d291022c2d04100e09bb0f5d4de16100216bd0fff899e41a320b19056b87b5c12ee1d770f67820bc115e0aaf0f57876bc175e1f01053e8586466f20cb305598278c410a09130fed8792c3ad63c209042c2d243b661fff0af9859942ba60d0b0abc85cbc3ad60b6b0bb587dac3c96154b05a585d2c10560a1b0f8d8256c3eb61fdb06958596c2e360cab1ff885c4c4f6217cd059a82054100a15dd05528772414ba17a9117c878b414ea0a890ab485d4473f3093104bd82dec19761dbb0bfd87e5c3bce0d29160087574117922f985c487ed42a592cf98bfd85c1c1a521fdd0ae8833a261f30ce50b7489ec41a56154b0be582dac11a2368099bcc78ec2a761e4b05a582f2c3ad60c3b1ff88278c42f30b490ebc855e43cd208d0933cc2004169230991bdc83244152215d70fdb8f52470f316e316d8878ec3c961d6b17dcc599416f137b9840082d242d7a1fff171c875845a723c191e9c894c416621731045882b242eee28710b718262419ca2db10f1d854ec3c960b4b05e5875ac3ab60cdb0b9d830ec7fe21713046885ed42ef20943053688ce613ba088a9e9cc8ec42c952d398b5e876cc19261e8f0559894c43c761e4b0b254b8e62d7a1db31aec8b0e478320c930f478bf6415652c39840082d242d7a087d11ec82cc42eee3fd99438856225fb31e3b059d8792c1196092b0f158b76247b333b11fd88b7664f621d889aecc2004169216bd0b988b564783238d90f25820ac3e361e3b065982acc3c8633b1053a89ec43c5a0b889c6cc592c1256173b13d888e647f620b8905a4876c43b920a690b348f56613a6088a96acc20042d7a1db30649821f419de0ab30f1d854ec3a760b3b0f2582d2c2e9608cb0b25824ac16360c3b054d878ac4f623ff105c4876c459821df104f882cd460e133998534820524733080105a485af414860c430659874ec1676174b046582a6c3c560a7505c48270465331db1114cc760413e21dc8964cc926419c60912924cc30ec1696153b16d84c266169216bd0ed985a8c3d4615a30adb8223c3ede09130fed830ec3c960b4b0b25824ac3ad60a2b129889ec43b120b890ed88772414d22219863482de278333d490aeb85ddc559235690559878ec2a761d3b059d8792c1696174b04658592c12560b1b0f0d830ec15361e2b129889ec43b120b89107482004169216bd048985c4c3c061d4d053a87a84166a38e98ec0877c413621dc89074c200416921db30f7187c2c102a1f290ee4827c43b0209c114144d5a6100216bd0ed98580c1a060b031434894c45f5220690ec087a8414ea0c9b054d82d2c2e960c3b0e9d8aaa250d31db31b548592a40d3080105008c6a25f531db314d48792c125627b10ec4828ac3c560b4b0465830ec16762aa894d4c9aa43b6531a98ed9894a45e5232a91b54c792c4d531fdb0f1d8aaa6705209129954c2d2412560b1b13d88772414d21df1040a8786c16960c9b13384bca63b661ee904d882e2414560b4b0f0d830ec102a1f0b0489494a616921ee51d1487ca411520b890ee0830ac2a960cca9d14c76cc7b92) (ReplayFast.packedGroup 6 0xcbb0f7d8c18c2c921f09057d85aec15761ffb15d14c18e18021fc10b388be8e44460b409bd1c3004117617fb15d1c2d0410a20d2891d1c300415760cc705a0820843f82158494d1c7b44126131a38fa98258c2c153ea384038221c55c20d289351c201412613aa385d982ea4117a1da512704f28e14b22ca38eea8248269470b5d04f94928e3cc60b4d0f2a87c4c461a0c3b0f1a82d2c193608749d91c7c0c3bb6154b1ce248c8e527a16bc9e91c300419620ab10f24820142bf609bb0ebd854c27c471d5d11d04b88e3c6a0a749b11c327c3d3e1fd70acf8e08a64470bc515504888e11761ebb065d826ec12f62b009c11c2c7c2dee08050f8f8ef0c113e0b1d062749f0e12220c4e9de1c30044b860811048882d04169e15dd11fa4970e17663b3515218c70e2aba09f290e1c93042a913ec38b5e876cc2d461ea304894eb0e18a60b2c9561c7c4c18760b4b0a9d8bb4259870b3b0465878aa4987081706014e30e14a6169915ba4c30e3e6a0c029061cdb843e253f438a9c8a5446e871f23060149d0e3e3a16d50aba4ad0e5a821e3a99a1c76ec3bcd23438693855d27a871fff061d858ec169608cb064d8316c748521438eae8d6427c8715dd048e85cd46cea37809d21c29d42e992a43860087e5c18ae0cbb04dd825ec3d7615311421c294416813043840082d242d7a34fd0574833943dca3efd174185a0419220a910adb8a60c137a3e4894c1cbed43c961e3b103a4fa0e1a460c029741c9ec412560d2b05958792c2a960b4b0f8d87e6c3fb61e3b05cd87b6c19660ab31c44820042d7a1db30fff889542d461e0b04e98278c66820d0b0ae982df4129a1fdf0eca82e542f2a179f061f858fc127e0b3f053a8577c123a0bb30fff8798c2e9a0bdf054685d44100a0b110498825ec16f60cbb0edd87e5c3bce2c0104f985574157931fd8bee832f243fb0cbb0fcb4fbf6100216bd068c82c6415ae1f01187c89ec42bc6392106954d3f6100216bd17be824043e0217bd053e885725efb16bd0ed98f6f470fa2a7d18de87a8c2b4615bd0fde8244c53ba1fdb061d8792c16960a2b0ec482e2413622cdc953ec20042c020b011686885742dc6225116d84e1f610020b490b5e876cc2d4631bd064882a442c020b0116868e1e442b93dbd840085af43b2a0d010440831f452d931bd84008a1c43b120b891c5e826c45a1a29dd0b718f4e43b0216a10f508274c7e6938bd93ee8b8f444aa080105a485af42eca3ec5164c8a1a43b923bf5063487604117209c118fa8a4f613c60b7d04898eed415b52e3d853182ae4169216bd1dee8792c12561d6b056d85cec3b920b7d19e08299418d216690bbc8250c111527dd95ee8ab7277bb0a1b15584af762d7a31dd0f25878ec156616030bd88b6c453bb3f5d11564c776169216bd04958b3743b9209bd06348f92255bb0b491f628772418d23108966ec2d2412561d6b056d8772467820a65110c4fd7610021db30f80822043f6608010b5e82df450e216db0ec48552c2d420ca105b588a0242bb08010b5e87ffc753a1d9517ce88ab41a320b190f6b875dc105e08af055787abc175e251d198e8b6725f3b08010b5e82a042b6e0b7d143882b6c716a0b8896cec20042d7a1fff11568346416321d77045782abc175e3b1d128e4ea76100216bd0fff8a5b41a320b19056b87b5c3aee082f045782abc3d5e0baf128e8cc74763b16651a9682052663b0b490bb287ca417123ded04154947616922c1d0559878ec16761e4b0465824ac3ad61e2b0ee48762414ca0c6904bc4b0761692179313f682e2410561e4b0495875ac3b920a651af649fb63d623d6d0b9285d944bda3ded8f258b7b63ad635ed84f1855e24bdb1fdb05a482ecc3c1609e30489855e410c61e6305b5874bc2a96286506958cb043b9217a90694875743ca20ba90b0382c1c197617bb0fcb8555c5802236d8b05827ca7adb166504f1820542af22609050d4a5b610020b491d3685a0419220a910adb8f92274db080105a485af4455a0b951796829d43e360c9b054d85a6c3c960b4b0ba58232c125615ab0eb58786c1876162b0e9d831ac3b120b890659876c43b920a6506348205413c63489048985ae43fb122ad840085af43b661d810b258c4c43c9616a30f5187f6c12252f2d840085af4172a17951bc6884b42cca352d0552820526a5b1e1b05a5828ac6a61292d8ee4829941029212d8b328278c16921db311668792c105617ab050d87e6c3fb61e3b0ec48205412260cb306858774c2ba61e630b5c82ae43fb225cd05a582cac2ed6324d0ee44973616921fff0fe582eac181208d90634855e411d6174d046585e6c151922cd85a4824ac2b561d6b0ee48f53444aa091317d4830ec18d215f105a588a0416f208d90fd58d2327a9b0b491926820543c360b4b051587eac2a761d890659831a469120b79065c87f62649b0b490fff82ae416f20c690fa88762414560b4b042d8fe363cc6174c97c6cef442a75378d9246897041692092b0ad5875ac3b920a6504f18cd0418760a3b05a585d2c14561fab0a9d8246c3b120cb3040a831a469120b791a46c22e43fb1248d85a48599466820c3b051d82d2c2e960a2b048d82e243e5208149986c20ac6a61230d84008b7043b012d0d8b5e826f42b7a1dbd05de85ef44b6a35b118988762417122ff5040082d2416023bf50f94880341566153b05a58786c4d61200d8b5e8580c44a92ff5840082d2462921d809dfac2004160209f1133a48fd611761ebb065d826ec3dce0c5717a04a7d63e4a0c8498face3d46eea0cb304f18244c3fb60c3b0f2582d2c2b561d6b0fd587f64691124f5845a855d271eb080105598add416761ec104658b1d26eeb153b05a5830ec71112b75855987c0c1276154b0eed4b5d63ffe1ecd0b6685afa72eb1fff0e9b82f343d6d217584988f9d675ca1da6973ac9b0411793675911a85bb24ceb0b4915b88772254eb0b4d0631889d63cea26e10f894b1d63c560b889a3ac552c2b3524758f5a85bb270eb09790abc8578c11a1207584f18b6c45111))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1715064a85a543f16153d049e8f0ea5e7716430fac4dcee10020b490b5e824642e3209770fe78573c2d8a16530559878ec12761e4b0aa5824ac2bd61dc9043885a125477165305594c8ee198a1fd306594f0ee18020bb31ead8836c2e8233db04f987e5c1976097b0f7d824c42a621d6916554cf6e3d7a0bb30ed182e8c2f461fa30edb8323c3d5e093f0ebf826fc144615f91c6d831fc494608ef04e88b36e12620af91f50825ea71b70a5104868d2942a6120db8f5e89d6c17fa17fd1a2d49d6e176609f30fcb832ec12f63ce09eadc7af417661ffd04018264c17261f73043b8263c175e16df059f823f43dfa177f0edf8288c4f36345b8ae88916e1802093104bd832ec1176170705a08282419d1279b860082e042e8215f904098f86c45360aef1251859fc14a2153104bd832ec3c4e1da70b8b856d43fc615d10b2648a6e1802081304e8824c412f6157b0ebd832ec2d7609bb0f138329c3b4e1ea7068b85e1c3c2e15b50bb18328c2a72084d0410878841a1a0af49f0dc2d2410263fab0628825ec2af61d7b065d85aec1376170706238791c198e17870f0b8328c45d609d1067485e242b3e0b85066287f4c2c3e0cb30b29878ec12761e4b0aa5824ac2bd61dc90452821c43d0a0c990a9c48bae2e721d990fdc4b3ae2da635a09a75ce384137615fb0aa485da416d20cbd04ca82f9c2f7608269db5ca5442a72216b043c48dae3f8e1dbb05bd4b5ae2c920b6904ca495ae3fa60a6c9cb5c7af43eea2e6b10b5c220c18053e6b8bb4832f25cd71ebd0aba87d0c3ee93a6b8af6832fa54d73d3918984c9ae11761ebb065d826ec3df61ee70403875245e160abc9035c576418713fab8628854c25f571d491ef088e824f571f750aba87d0c6e8533ab860085a743a921549065e858843e121d6d0aba4c6ae176617fb0ffd832ec2d761dc70f738271c132a0cbd04c582d9259571fc10b244d2ae10a20a710a988c14c12f61d7b058e832ec13760cfb0afd8acae3e1216489995c22ec3d760cbb04dd825ec100e15310b28834a262570bb30f5d88fd413761ddd04038315c474234a30694488ae49a608009e15c200411c22e8a9a15c300459160b4104b88cfcc3a921efb04fd832ec2d7617fb0ba38331c112e0d290b0282e1412ba0b5d0ac28296419a521cb85a4876cc184a178b040a49b2e3fe21fd30ec48b30c196522cb8eae8d38279971efb0afd82fec197609bb0bdd85f9c3f2e15e70bcb8abca6e970d270b9387c9c197609bb0edd85f9c3f2e15e705cb8abca729715f1043287912629708010b25876042ab20bf113054992e3b0e17870fc3832ec13761dbb0fcb8579c47420b9713854a12e103a0c749825c5af410861f589fc5c252c2a961daa9bc5c592c3e961e4b046587f6c2bb60b8b19704b62e5f221fd89ac5c7af417763b0b0bdd82c8c3c460c1706014ba2e16c21d809b45c5c843b01268b8400876042dc2164b0f2582b2a7917092b0ee44b22e11761ebb065d826ec3df6080711d0875245e1709a906944dc2e572209449385ce54c19793b0b845d87aec47ea0cbb04dd8265c18ae395311d04e42e10020bf10af8876045042164b0f748ebca4c170ceb0bf5830143c89320b8aac8760244170cb50bba4f02e2ff2166e9605c20042db609db0aed8552c2e9608cb0ff587bac3e961d81060282fc43c8933f391d082af413761ee704f387d1c197616bb0b0285fec3c0e23a3069482dc417513af38f258cc3255e71ebd054e82af4197a39531a79c788c16460c029c79c762417121df11c19483ce14c60b7c9fb9c2d2415b61edb0f2582d2c10560b2b1a3948dce119615db05be4b5ce4b820ada9ab9c5ec43aaa2c329cb9c5af453660b8b0f3a859d43e261e031cd9499ce132a1dc70fe3832ec3b7637a305bd854c268e71dc913d8877c43b1128738435890cc3b1120738f1a876027f6708010f3a859d47b661d550f1a8a50267671e03052182df27b6716bd0f3a859d42aaa39b38b1a82df2536716bd061187f0c16f93eb3860087af43e320899061c4eace17163e329559c57741a1132b39dda824aa456709bb040b4f2ce176608bb0f5d832ec13761e57062b88db241671fcd0fb64fcce2bba1f3c9799c57743ed9373384f8876224e67154b041d8acce17161f129999c26ec18ad23338fcb827ca7a671e9d054e8553a6a6717dd045e494ce18ae09f30af38c7f262671d6b1140484ce3c96173a9f19c2d343cc61e55113a498ce12720cbb0ec34a8ce1976323384bd8761c60653c3384f88760258671e7518e882e224867174b0b154e0ce2fe217b114104c0ce126209390ba88914a5fa70d2904e8824c24fa70ca3049c4ef4e66860b7a95e9c54c4694a160c91e9c76c413113dd38f28858325ba708130b7a8798c3ec62c990b058adc44cea179313d8877c415661e3b0ab48792c3e553cd39bc0855d469a709bb0b934934e2ec2156111568f4e43b0120d38ee8824c27ea71dc70fe38209c19761dbb0bdd85fec16f60be711c04b54e60861e6e9aa9c777413e5255397f0832f272a70bb30ad9826cc3fe60a8b04f94b94e15521dc89b29c2ecc12620ce905bd820f43b7609f30fe382694132924538f2c88a0270a70b4b1429c54ec196530538ea48814e7bc237809fc9c327c4f252f938bdd8305a6f271e4b0f3549e4e18021ebd0acf8247c3d3e16ef0ee28201457c61ed10498825ec2af61d7b05bd832ec2d7609bb0edd831ec2ff6174706538769c2fce1f970f038331c112e15fb0bc38779c2c0a2c011b098318414120a611a09830e412720d290f2887e6415ea0c0305a1831326c2716490b38834a459f21fdd060a8f7447a022c809a09c300418c217890504830e41a521f990f528ea8c170a0b5d06694af8e18020bb31db182f242ba21fdd1111824c41682097b0ebd825c42f320cbb04dd8b2043d0e1e270ed387e5c3aae15fb0bc385c54182a09a50b24830e452a209f313b1cad442bb13b6386008998c2a62097b0ebd832ec137608bb067d85fec2bf60b410f84834a414e216489331c30046f46) (ReplayFast.packedGroup 6 0x286f1c57857e4785d286f858e85cbc7d1e368f0b24857ec137617c704ca87a942b9e15f91a0b82534651d25af952b82444755d29af845d87aec197609bb0ee388e844d5f1da904ca4eabe695e3caf0afc8915a455f1e0705d44f2be129a15f919474d2be6a5e28af1c57c25345fed28af8afc8f8bc132a1ea90ea487bec2bf60cbb04dd833ec3f2e15e71e6787c226a5f1dc70be3832ec137608bb0afd8cfda7c5f1db30bd282f3c659e3a2f8f2587f6c3c7638290b894f0be2a921efb04fd857ec197616bb04dd87e5c12ae17c70af388f3c799e172f19a782f3a479f0bb304ca85e942aca09f305e782d74659e1e4b0fed878ec3e260ab3043185e4c2c1532cf8bf58774c12893ccf85d9876a43b4a35530f9e4e33e6d76364f0ae78e53c2a921efb065d85fec1a5217a91b9d4cd3e3fa6323b0f1d8792c2fd60c6504a24e53e3de2387b069485fec19761efb1e0b4d93e1802204f0f788a95c70f60d290bfd8201c197609bb0f7d87aec5d021d489027c2ecc2a921efb0afd832ec137617fb0b8387e5c2f8e0d2904b282654134a09f3041e8274419d13e8f8bd28deec179d368f8f58859c42b9e16c510334ca3e51ee22f717fb85a746cce092f05a6874bc3ba2093104bd855ec16f60cbb0b5d876ec117617fb0b838311c2a8e1e270ed385f9c3f2e1d570f0387a9c3f8e1de71a07834a46d761e510eae8e19c7545340f8bd4825943fba373b1b298916c14a226d097fbc9fdc5eae25f693fbc2f245916205319fbc30042a921d49152b829c4168125f786008e38413761ebb0afd855243a922a5705a0825c42b9e16c5186b48bde3dda34f717ab8ae5a69ef0bc916458814c72ed28f785d98cb5c17922e770f768b22c72ee1efb0afd832ec13761f970be388e8458022a769cbbc30042a921d4905388845c16812e779b338b6dc2b9e16c51ddb4a9de3b520b5d1ab0489de18020bb3058e8c4ac16820a710ea48beac3df624c105ae832ec3bba23329ddbc594c1566093b0aa5857ac53e92db78b3887a946d7627d7171b87bc4726e09950ee382f1c2f8e0cbb0b5d826ec11760c470aa38781c3c8e0a270f53857ec3a920b1d0b4e832742e5e2abb0b8987c4c11c608630f31874bc3aba3ba69c9bc5e94179e342b0f2282c744dcd2e3785d98b35c2c9209bb0f7d827ec120e17c7062b832ec2d7609950ba38559413e6160505ae88e8c175127d78f5e8855c2c921efb04fd832ec2d760c7b0ba385f9c198e16050ac282e1417060c03136bc26d413b20bd10f304cb5e5eae3956916bc75ec100e2fd2966bc30043d7615fb05a0825c42c9130d79c70826ec2bf63c1697abcb0043f2e1657065d85eec3df60a07069485ea472f61eed1e034e55e552e2b971f2b8d15a42af1e091e2b4f95e48ae38e104dd857ec2a922a5785e787824198a3c578b9787bc460f53457942b8915e163a2bbb0b974a15e180238e104dd87aec2bf60b410ea4825c46e752b97860087af43dda38e104dd87aec2bf61727040b855243a92211705a0858843fda27ab04974aa5e2f520d290bfd87fec100e0c070503832ec2d7609bb0edd85eec3df60d270f738795c15f61d470f5d8205c2c8e16571d0b87bb42a923e17108bc7824680d3e17860082d043fda33ab04974e85e47ce15cf0b628d05c782f1d490f588819a682f1db3058e85cbc2ca62abb055985c4c3c761e4b0bf587c2c1216094505e748f9e6d7632e70600855243a921ef104b882f3c168208650f04879144dcf172f1d73c5fac4f22323a9973c3004163a172f155d85c4c3e2608e30f31874bc7a8e0b3915b382e0412e22b2a9db3c5f742b152b67860082d0417a21ebd05d982be419f20c150ab28276413e60c030aae8c68a6ccf2c011333c7e5c18ae1657065d826ec2f76097b0f5d8281c594d38678f58859c42b9e20678b298fe9e156616851bd3c24ec2a9615ea9dd3c3004634e0ba90b24855443aa20b41059c831842f421f7898d3c30043d7a16a905388343416820bd50bc182f442cf20b39057c4b29e180209310a9885b4413a22ba29853c7b3c768e094d1e138b0043f2e0c57065d826ec12f61efb0f5d8b89c2d3a092f05a6874bc12621ed115214b89e2a921d491313c3004126215310bd087f0416813c2790e385ea414ca31c716458b7b43c9609eb1ee3834a471c217fb04dd832ec2bf6097b13c34f71e60a61eb10b388573c2d8a16530b424c71e7bda218690e3c9b1c430e1e4b0eb588d1a4d8f0b4917a387724165238e104dd857ec2a921ef111a385dac1696081b17e082f3a5e8f0d2b0aa582dac468d3b4790838c21c588e354691a3c278c78413d478b52856645901354785a48851c1a520b291ae087722428f17fb0403832ec1376097b0f7d87aec448d324784a8854c2448f27870fd282f3a588f0a651f43834a42ff60807065d826ec12f61efb0f5d89e1e18021ecd0a98824c42ea21ed104bc82d043ad61fc10f2587524430f1e3b12434fa1e5bda1e4b0f1d87b34490e2c8b18298b41c13522c8785bd8cd0c157924878f7682c746b76172e9843cb0043f2e0c570b2b832ec137617bb04bd87aec140e3d0786948b41e18021ecd0498854c43da2085105a04841e2f520bc917fd87bb4700e2c010fcb832ec3df63c078aa485824680f15ed0b974901e3fda092e9c03c57443fba1ecd04988ef4c19792ffb9cbd8dcec6bf617130fed8792c17961d6b0b328e1d26bf70c0105d98238c2ba21fdd0f66824c44446097b0ebd82dec197609bb0edd8789c194e1da70fcb8755c2bf61de705268593478f608bd057a82c742d3a155d04f9875945fa2245b05c0856d272f72c010fcb8315c197609bb0f7d87aec54f63c7b1b9d4a9ee163a169d0e9e8f2ea78f70c010aa48752414122e809c3dc58242e5e307b85e78c8ec3fa63b910ea24deee64761fd31b85878ea577723bb1b5d8aaea477717131b5d896ec6b77323b05e7496ee3b661e3b0f2585fac179e1fd30f85825126d770cc505e749aee2ca61f2505424aaee187632bb85a58574c50a53cbb8ec58212c122a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60e18ae2857bcb6c21fa50ee9832cc2a760b4b0f0d956828ec309f90efc96d868b822b9eb5b0c5af4a6420ab30f1d824ec2a760b3b0f258552c169608cb0b2582f2c125615ab06758296c15b6173b0af58556c3bb61e1b061d878ac94c215b7044787ef47d8627b104fc877e48b814a61b7d09fe84e0c20a052e3085f5c98c15c6184fc877e4fd814c6184009218483827ec11fd382ec4637a68618f908760290c356212e905c18610020b49059885cc413117fa1857b85f5c4f616fa1ad9091a8416b265a12dd087b94b34227b0add0c200416924da10ec094684118209890622857c4772a0814a6d0d3d04eb430c652ad0c7c94102965a185f285b94d34259a1b68093d02d34308010ec097a84a3430b4915da8762413622144af50c200411820ac104c487fc42f9a0b2ca350c5af416fa52a104fc877e417ca45c0a950c20043bb24f2113d8917042ab222ad0fd28c6f415820815046087c0c13120ab90b22857c47c9209e319a0823443e1a088aa790c200416920c91054882c047c921f58ad90c200416920b310f9895302a64315f9311058c863c5608cb059d8ae7aba430801329087c842d4228730fec59486100241210f2585eac430217611115876047f160cd8a090c20042c9615ab0ec0833642ec22f7cab10c20042d7a09431e9c8256419661d810e9d85d845b1562218b2993d04838244c12a1089ec44f3e092aaa10c774c19661e3b049d854ec16761e4b0aa582d2c1196164b0495833ac2fd60a5b0aad8786c3c560c05063282004169208150aa282fc42be21ff10ec0877242f9a1f29065482e241582152ca2e0c20043c760b3b0f258232c2b561e2b3d6087d62838315c50b775fb0610021e3b059d8792c119615ab0f1585d64f5831f210b5087622d58309eb0af58792c2a960adb049d8ef7af983080105a49e3043e62275f057b553067f4e44c0b260c294c7f4d44c18ae2823daf183080105a4906042d0215b70b0082c04119216c90beb9dd049e8315c505eb5dd06b302798125a08214c194a6300ada0c339419120b44a5a0c5af43ffe1dd313af8319419661e3b049d854ec3a760b3b0f258552c1696174b046585fac14b60cdb056d85cec2bd61e1b061d8272c3c560b450ff885f34e8821ee505f2832243d0a0a5305be8338c7e6a088b0b8985c3413b974418b5e92e04bf026b81040a824141712604106318780c41c9604195ba87c4c3f6a16e0afc0c5af43ffe0b7d06718fcd4111609dd0b8685c4cd70316e5368052e062d7a1fff052985c1416fa0b8906718fcd4111616e1061a82772cb030cbd1b1085feaf3031df905ec5660610d6174b0e9d8ae7ae303090b04e98f424122541818ae289dfcec0266810b77830144f3e0ceab340c2d24e20227b1224083414120a08a50559877243c760b3b0f258232c19d61e2b0502992062be20988a240c2d24ce021dd332808319419661e4b049d85fac2a960b450af5857c43b9215b12c0059c061a3e0a053d80c33ac3dd61e4b0ba5878ec13b63bdeb180c2acc1276154b0af59b4063f621e84a680c2ecc3f2e1d571ef75940610561e3b0559832cc2e0a084504c45c40612560b2b0f2582d2c3c7616eb06598774c140976018b5e876cc2cfa16a30f5185a7c103e6c013e0082f944f6232b304895f006e00208453a005b0062dca0d051ea25d0063f62098906158552c2bd658018b2987a12d003312b05ee88fd2e003080105a4832cc3c76093b0a9d8792c2a960b4b0b25824ac2fd6172b061d8fb0c3c2608e50b7282534168a1ef10af882fc43fe21dc9110f876042afe0b290ad887d044a620aa90f5f83174123a0abd0f738ddfe19762cf893bfcd4fc17ca08e50b728b5fc57de081e96bfc200416921db313af8347c2dde31bf06858274c577e3bdf056d85b6c3db615db0f258552c169608cb0415827ac11560b2b0fa5822142b620bb11fef87722577f16bd0f1d824ec3c96154b056d857ac16fa0a5306424c6fe10020b490b5e832cc3c76093b059d8792c2a9608cb0b25824ac15b617db0af5878ac190a08850529856c417620b7d0ee48760419c609f10ea1822843b11353f85a48cd7c4ebe0d1f0b778b77c3c96092b056d89ec477be093b0a9d8552c169615eb0f0d87c94110a08150ad8879943b913fdf8ec0827c43b120b210ab44ef7e2d7a0ab306598294c7bbf09d305be4b77e2d7a1db304158286c3fb61e3b0559832cc14a61ed304858574c161609d30b898227c16fa094d0f6d8576c169608cb059587d2c4f62225f040a49d7e18ca1dd31f208cb3a66bf3ec30b4f8207c3fb6083b0f258552c7d3e15eb0452856c411092e5f8b5e878bc3b9e17cf052985f4c16f9225f8f828262417121ef104b0894c47c86171e982fc20042d7a0d190b8c8927a6f3f0b5d0b0549e7e3c961e3b15cfc774c1965339f8aee822f2473f1db30fed878ec15660cb30bc98242c2c16086304894fa7e1692092b0bf58e52c3b913a9f8ee38aa7e5302329f9e9083002453f0bb30be38315c49de0994924fcf47c3c96251f063282f3a413f08a50ee44fc7e2b8a15ce978fc27cc3aca0994938fcd3843b8d3b1f8ed98e8bc1255331f8f318244a463f26c1065e4f47e3c760cb30ee982f3a4a3f32cf05e74e47e423e0c00948fc242c2e25311f900f87af2423f09310a9885b445085361f8fcb8987e3c1609f29d0fceed42e252a1f856c87de2643f0c830ec24887e16921e3b15da8792c2b623c8a9c0fc7af42f0e08171fa14807e2b323b6a9ff7c7b4450852fef84b282744132a236b04984afbe2ca61fb11fd348fbe43de092a9ef7c562c13e52def8bfd8281c197617bb0f738595c4ddd21ef8f25878ec5ddf15d306594dbbe2a960c2a9377c954c17653aef9077824445eae15f91c7782534100a3e6e9277c569413e538ef84028c29c48ae38ce9077c2f245cde1695160087e5c18ae0cbb04dd87bec3d76296f1ab7c300414221de105a04a5be67ee1d3d0afc8f9be651e30a69737c201478de1ecf04fc82444614d326f862b889be694623a09e37c96bc1222) (ReplayFast.packedGroup 6 0x1d652764cc70c117976c99829855243d5226273d64c2ecc16f625610edd8282c632152c985d993444e8a209f30bee822f419ba1f670473832ec2d7617fb0abd8cc02d19308bb0bfd88802e1930c010f5e825ec3af60cbb04dd822ec2fce1787049c854e417321d992da4c300c3db20b40a5a4c26e43b720c9905c890d262a7228350a9857526143a0bed05a7535263ae20c9d18295552686621712b2a4cbfbc132a26730fe385b443b767850b8a4c5b4c3d65514984bd8e504dde141498fcb8595c197617bb04bd87b9c140e2380b324c7fc416894649a12485af2f4931dd30af8822cc131217050aa2549262d7a3bdf2124c208c2f860b7cae24dc1842ced6c498b29822ca98930cbb0ec38facaa89358312024591263ba2093104bd832ec3b4e1f970eab8b004981160498ff88262280937b0135609b622bf130b4b059589ec29f130b292d785de2610022bb50ec48887c17623c32adc4c7b9c3bce0cbb0edd85fec16f62ca6a1c4c7d542cba0a0caec4c7b9c15796d8985a482c34fe121f8f0aeb85ddc3cde09cf26889d14458022a3b0f1d824ec2a760b3b0f258552c169608cb04958296c2ab61e1b0f1589ec42ca67089040a822943b927889045e831743f6209890e96877c42f9978898aee875bc3be21fb104c45c226169217650632879948fa17f098ee8824c412f6157b0ebd82dec197616bb04dd876ec2ff61da70fcb8755c12ae17670fe38779c58024c09040085af4dde25809045e82af4160208d7056e87f742bba0d29045b87694132a17a50beb87fc464761fd30f1d8792c2fd60b1b0ead82d142cda15430616874d43b6a0b9ca604c2ecc13e617dd0ab2910262fc62fd13f085602610020b493778822f415ba1fdd0aee834a416521da504ca85e94c7e217310f9882bdc3c1e323b0fe9878ec57221544b1f8d9dc4b3e20a530559878ec3c96173b22f89e3c4111545f18ae98774c113d59f1a19896bc43c961fdb0f1d8244c156608630bc99ebc2dde30bb305ae8282c5fde0d28b378c5f742fc60a4cbd78c76946f3d5af185a485af41766092b056d85cec3b920b7d0f328782c13a6088b04f982b7416ba08bcbc78c76cc86620a530559878ec2a761e4b05a5824ac3c3627b10f8595682eee30b9d0bb88ea8acee31ebd05d987ffc129e178f0fc79cac42a9e7871047190cc414060a530559854ec1696085b061d8782c3dc64d110ee88b00413e609310616825ec2af60cbb0b5d85fec194e1da70bf38225c12ae0c03056987cd4189a164d057a87f742dea155d069485d343b4a1f1304318582af0e31fff27288792ce3a257b10a9d82d2c10b60c3b048985c4c18c677b1858685d32af6316bd0b25824ac14b61d5b056d9c74416fa093b0a9d89264593209d30aa582d2c2e26155b042d82c34936179b18ebd88b5c3ca21530a4d8c200416921fff0ba6827d42bea1653049685cb42f9a0c710438876043b9215350f6e820242cd972b18b5e82eccaa62433127288792c15b6173b05be892643c1609d30b8982d343a9e4d113a2887744580209f304988557412f60b7b045e832ec3b760add0fee85fec3f8e088b069485e943b4a0994a198c5af43b660ce3048582df4e1220cb2aa98c30043d7a0a03052982acc2a760b4b061d8962411c648510ee8824c412f60cbb045d831ec19f60c470aa38769c2fce0c0314a885b6419f216f9049c82ce412ca1f430ecc85934168215dd3c18c2c243cc1583194388a9ac80621e3705fb92f44129d4031840082d24eba20c9105489b944afa31d6b04f18bee28fa30a050ee4856c415096bd185cc8300a97a32a3b0f1d854ec3c960b4b04958786c4f6216652ad05d746161a6ed10eda8278ca3a22a3aace8c2af4197a1e5d12705c74615b63bdea8e8c7ffc2a760b4b042d830ecb0a16ed1840082d2485a20b310b9887cc42cee09890f7294b4295a30ab31bd382a12a5a36ac13168c594c150942d1b66885e3cd722152eb668d34445802745138a88553cbaa209e3372885af43ffe0adb0b9d82df449322c990b328ef7c13a63341049d854ec1116154b05a582b742ab6085b045e85d3418ba09f51c28575463ffe0a530559854ec1696085b061d8cd0413c6174d06318244ae2a36b913f288294c82a35e9105595f94613c676513728c792c9ca31e3b151d5d9462d7a0bb3056d85cec16fa09d3124c8782c2cca088b0b89827cc15ba0b4d045e855743a9d74518ef39be443b761ed13c28c2dec1261585184898fe342e2548518bc39cc44137615d10ebd824c2ff230adb162891a42df231ee70ef3832ec3b760b7b0498854c42ba237a2b5c8c94c460854b9184d48b21c2a6153918b6294242c72308010b5e87654172a0d0104408577c2d8a16530559874ec2e9609cb054d82b8414e951918a9d82d2c2d561e1b200857a462a760b4b2748c30eced2309e312c455a463d7a08132a4851a462d7a1ebd040982b6c2fb60b7d19e087e0c2c6a1d430f2c830e4127216832a48c300c194617e7065d8585ab1230c010528879445f45709193c882b6aa12316bd0ed985a8c3d461ebf0bc58288c2ca63d44ab88c5af413c6177905b58552c2db6083305be5cc463b0e1787065d826ec117617fb0ebd8f41a9a231f97062b8595c197609bb0bdd825ec3d760a073888c24c45a0e2300b088c2c74193a2792bf08c774417664c1104988577412f60b7b065d876ec3b4e1f970eab8779c2c9a2c0104f9832f412da15650ac55304617661dd10498825ec19760a970fcb8755c2a662c0104f98559476cd401185a4876cc3ffe0a25066487b2413d221cab3f0c2d243b661625050256f863f260b2cb5f0cca7c12614be185a487ea4673153e18b5e8c9c43ffe0acb0bd58256c3eb61fdb05ec85c4c2dc21fb505a68dd92d3c316bd0ed9820ac14561e2b0f2582d2c11960adb061d82cece3020cb2b370c5af4142a7cc135b0858dc3bee0c7d3a7089ec412561e4b0f1d9b38619661dd3068f5d386c9c20d1eaa70c779c197964e1a3b087764c1c178e19c8f855ec6b2216bb0eae87944455d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa710694517e61802099705cb85e5c19761dbb0bdd822ec2fce1f8705fd82d0498520a210ea455be611761ebb065d826ec3df608070ea4855243ce21609069450be613763b80be7cc782416815cf98f5e8205c3b2e74f98601826cc19061eb2a27cc7af42e6a15dd0aba85dd4197a0a830f738300cfef30cbb0bf357de6116a0b40b7bcc5774b6f14f798ba287d943a8957798b768552412ce7b79865d87beab6f365810aee8870c3c121609113b834a286f31ebd26148dd04170615b2a6bcc5774f0d17579846287912aaf341493a2889bba8af31f65067297122b2f34979373c97aa292f316bd05be82b6c3c961fdb0b8990cc4dcf30cc5057b539e614c61f13041d8552c2ab615551d61569e6c0f25bb9115a8bb44a4f31db30f1d854ec3a7648a90f2582d2c2e960b1b0ead830ec15361713043a85c2c12160c6d059a581e62d7a09bd2f545fee62d7a73b9046f85e2c977247b904de9aee28f735bb905318ab0ab7736ea90b5e5aee6bd524bb986628247ae773080105a485af4b8720891064882a442d2216d70f1b856dc3b6e08770b0082c042f1668b904de96ae4bd520ae504e287b142d8a0ae10b658552c1356096b3d9c56ae62d7a0ce325d485c4c3cea1675061d879543c860b4b0b9b87b342a764d113a28832cca47226eeb45cc5af496725b3905be82b6c3c961eab0f3587f6c2e264331057287b142d8a7b3984cc87ae2b67377a90aaa889d2967316bd371c87c4c3fb60c3b0f2582d2c16361d9b056d87b2c1936153b05be928e43b6622b50659821d4121615d306858323416696e39853185af416fa0adb0f2582b2c3fb617132198928e6138a1ec50570548e6138a0cc50b629844411ad5c39bf6c854fc2f1647d93fec92f6414c616bd05be82b6c3c961fdb0b8982c7c198a4330bfecdcfa42d7a1f13113a87f6c3c960adb122851f662d7a09bd058f83314bd514bd9b63487c4c3fb6083b061d8792c2a960b4b0f4d8296c19b60adb0bed85cec2b36155b046d8776c1936153b29b450766198a0b1ebf6cc5af43b667799055185a8c3d4609a30ad1826bc17fe1fbd068985e2c3fb6083b061d8792c2a960b4b0b2582f2c2b561d6b067585fac1636096b0fd58326c2a765391040f8301482b21e750b3a9456410021ecd3aac97564e6b20aa104d0875e2e6b308010ec0885e42b822181046c57566198a323b0fd29c562eab31f6f322482694ca9217a50b4f83314647671599b9082cd2a2b30801051a8d0d282b308011e159a9648cb208a10ec087d04198215b8a32cc200410ea0ac139545a9663d9a74513c2c87dbcc8921dd10498825ec1976169f0bfd8c8ecdde2339f0abf5e16610024059043a82b043b020b210f90875e280b30801045082cd442f2323b046c5de662f1654e939f492c64fe326e9904008b7042dc64ba90b8987f6c3c960cdb0bed85cec13a6166504459266410ea1d4305609a18293330b490b5e87ffc2a8616351899825a413b96e99867192ea4d0d217130fed820ec18761e4b0aa582d2c14d617db04b5854ec3a724899040085af411421e430ec0832cc3e820cc1057287ae291330801043a82b043b021f2122b45fc6610020c35057192ea42e2608750fed82b043c9672a90f4d8ff02963308010b5e9d864975268690b8987f6c10760c3b0f258552c16960a5b056d8556c2a760b7d0f018580c10ea17330450971a43b0208c105965d86614c66618ab0cdd14415796619840085af416fa0adb0b6d87b6c2bb61e4b0aa582d2c11961e6b0f8d82d6c2cd61f4b12989ffa411421d810fa083304866209e30572874e43d717fe98400876cc10ea0ac10f2a876041a421721048585c2c2cda1ecd2e745cfa6ef5263e8a9f4d52a42e2563e98b5e957a42cea1f1b25d48792c15b678a8aaf4c20042d7a51e9049a8290c975268691a1a879d2a3d308010b5e82df415b615db0f258232c3e361fdb0fa5879d47f6617130f2a875543b020d210f6690cc4138a5ce9a198833143c1617cf1b11553a62d7a6c690f8987f6c10760c3b0f258552c16961e9b052d8336c15b617db0b9d8566c2ab608db0eed8326c2a7653690f3a9fea448a15369840085af4f2d208750eaa855543b020b7d0f908338c8ad309d30ea15e5a610020b490b5e87ffc176a08a10ec087d0411820cc1121a82df414860c350b1a8790c19ea17cd065982fd42a5a5be10fb2829742e922338ae34c2eb42f996c698b258792c3fb62b32aa34c27ccc8d30ad311c8511a664ca08bcbc34c7b34e8a20cbcb434d6ea42c9548698f2a821d419c64ba8b034c32ec3ca23cc0bfd4c200441862275049a8d0d2ef5316bd0f018580c3cea46a925d456ea63c961fdb31d452ea619360b4b061d98ea617161712a1d4c54c412f6157b05bd832ec2d761dbb0bfd87e5c3c0e1ea70ef383434117a0abd0fee87cb475460d28af54c9264aa916ea985be90cc4743e0adaab54cee047bc21548a354c76cc1536174b0e9d8242c2e6572a9840085c4c3fb61e4b0b258766c3b020b2104465d2a62ad21dc8aa54c5af43cea33b30b3a5e2a619c60b7cac54c290c2e2568a984e28e9429153153b05a5830ec3dc61712a054c331419657f298f5e82ecc13261d930f565dca61802177b0ec3889042de17b29ac94834a42ff60a07065d85eec3dce1657055e832f4f7920bb2a694c26ec2f0e3eb2aa94c7af482520bb2a294c265cbc5234e0ac94c30043d7615fb0aa48752414123d40a094c264c2b261eb2af14c765c2f2e09bb0bdd8579c17f60cbd0bb485522b4530c011c70826ec11f615fb0bc38205c3a9216f10510930a66e821538ba14cf1043a9154298b54856a43a920abd13d0857ead0533ae5167c520a6180209311fd582d042de217a10f2457f2612f60b7b065d876ec2ff61de7118f51f2613761d96bde4c7974155a09f3054587acae7931d69069454f26136a0be3062650f262d524b90bee4c2ecc4cce226132a4537261766097b05bd832ec3b7617fb0fcb87f1c5e3e0d28b8e4c300412623fab1e1a507261976097b131357b263fba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb0bdd85b9c194e1da70453828f42eea1f4d057a87932ddab26330bf353b563d7a1fff2e6a90b5418061fe70b5d85a5c3a6609ed04d98228c2d7d42d58f299d4543d655cd5860087af43ffe09970acb82e5cfaca0cbb0b5d876ecfc0a46050bf38255c3e4e154905a08300c73a20a610f298582c13da088305ba85afad6ab0c010f5e82ecc3ffe16732d2a8265c3b2e0b970bcb832ec13761dbb0bdd822ec2fce17c70fc382fec168209950aa48318414c2168b0f45827b42d7e5965060182c8c12715a55beca830043d7a0bb30fff92e543a9215490b38879c413da16bf2fca82c8c136615b30b458760c132a5f150be3829841376172705ba57e563d7a0bb3060185f9c19761dc70f8b826542da6168b0f5952e56176615fb3f02826ec2d162d60becac7ffc146609b30f11827b42d7d559584d495692cb2b378b0b5e5165618020b4122fc9f052d32b7495394a52656b42a46a4b8cac29c4ab4951958f669f852c32b095305a99ca52fd2b0acd0adf57a562dba5d84b74acc6843d794e9585a087cf46c4208bab34ac22ec17760cbb0bdd8761c132e5414b94ac2eccc2ca09f30f3887e5cf6f21d48b64ac2d747e654c9585aa90512e92b0bb30b38875243df609fb065d85aec2e8e1f9706638581413e6155305c257c5618020b41171a87c22ee2b0b49049582c6c3ab6173b0ee4821943dba088b0b3687b8c3a6943158600856ec3f0e0b410f6c824e2ea2b7d6515108582c79661e5704ab832ec2d7617fb054b827ecc6ca1d48bf0ad3e14132a48450ea4826a4474209bb230ac5e1c102e48e4ad0ad9054d42b0995250ac771c2f8e0cbb04dd85f9cd1c97c15845d82eec197617bb0ec395056182e41a4b20ac3004ab4a0a710b38826a43ce216a93df285f9c182e0cbb0bdd825ec3df60bbb29f255f961766098b0f4585932f7cb0bb33cb2859cc81ca41e521f254f9616823711061850f966e8209b304cb82e5c2f2e0cbb0edd85eec11760cfb0bfd87e1c17f61549310290e14127141e5860087af43c660cc3257282d0411760abb065d85aec3df60afb222252b96d1ca09bb052382d1c2b8e64e50aa4877ec17f61dbb0bdd94692c9cb0c010bd09e1143e720b38b472c5e1c91cb1d9720d25c3962eea0b750fa685f5281cb1ebd06018794ca0ca7d6515108582c79661e5704ab832ec2d7617fb054b827ecc6cb15493102874cafacb0c0104cb85e5c197617bb045d82a5c17f64da4bcb2de994c2c959658f11826cc3b860997065d8285ac2cb1ebd05d9827cccf4a1f97062b85df4197609bb0f8b8b3aaf4cb0c010f5e82ecc2d1650650bbe9ae1413761d7b06189a1942a9217a105a0822ec19761f1704cb9c522d0cb0bfb2b5285eec2f2d50658600973e4fc0a460504dd8552416821d7b0bd0830c2cf4b0c0105d9827cc3f2e0857062b832ec2d7609bb0f7d85a5c3d765cf926d2c5524f9f21d32aad2c7524cb4b1efb0efd82fec19761dbb0bdd85f9ca34b1f870bcb906963d7a374121bc826cc127209c3060155a961766168b101051a963ffe4dc50ea487bec13f615fb065d85aec137608bb0ba387e5c3c0e0cc704ab875ec2f8e09953852833145a0e0a9eb852c20042d7a1fff2d92824641a320b190b8c82b5c12ee1fcf055787c0475dd5b258fff9f0943dfe15ff0b1f857e4ba4a094d3ee25749617661fff3fe287fbc3c1609f3322288ad49c4a4a25046e87fcc2ede1fbf0fc28314c18c60c991d91538963ffe0ba911cf82e443c961e9b3612879443f7d4a2585d98559413e616050ff982e12f84b1ecd242257096a7d21f12b612c200416920c632c1285a4419ea48a91768560963e260bf51a3a820eae04b16bd056d85cec7ab20b7cbfe2c7ffc3dfe15ff0b1f857e4af8b73c50a9d82d2c18761f13053199112978b0a5332225cf1615660cb3052992212878b0cd505a05f7162a6209310f688de8a9b8b0b490b5e87ffc3d62167130a287bfc2bfe1eb70b8782abc3abe163f0ff785b142ca60ab30f1d824ec2a761e4b0aa582d2c12560ceb0bf582b6c2e7615eb0f0d87724be8a0b7d0afc87c94169216bd054292f84140a08650be982054168a08690b218222abe8b1f250b4c87a129e8b165305598de441659674585a4876cc184a16250f778594c95a173458ef7822fc14a60c631a5a5f516ff720cbf045f8aaec45c175458f5e82ecc2aea1775292282a0c2faa0b390b9c85594a8d161458f6690f22828b1f030f4282f6c2e960beaa722c2ecc2ff60a07065d85eec3dce1657065e82af42fba2360a922c7af42aea177505418300c4c420b433c225d1163e463e82aa22c3314de096445af5496ee2888b1f090aa45e11618020c61067c82d92908b0bb30f7d857ec49820cbb04dd8262c3f2e226ea7c2c5f1c104e09bb0bdd857ec17ce7428adc2c5f542ae96b858afd8325c3b2e1d493a4287aca870b0c01063087c22bb0b17130445884cc3fb57585845d85fec78f60d28a2c2c55243df60cbb0bfd87e9c12ce0d290fe682f7419d97e8586008771c178e17c7065d85aec137608bb0bfd8225c2bf61d970ea4855243d66690505a0828241a5216713a42c79c42da554859e3d859c41a5144858acc85a943b09588584f9931243f2d48858b5e876cc13a60b7d056d8792c3fb6291eb782dfee42e3d4f0585ae82b34474157058b52856642b094705842c82d02f60b0a211c0f56c163b6a7fb8b582c26ec3d762626b982cdd041271530585d985f1c2bce0c5704ca8be843e794d0584bd9c324197617e71ba0514163a9262050aa456416124609b2b482c55c412e216d2b882c5e8414120d290b54830c2fc0b1ebd0f7d82fec197617bb0bf385e5ce9f146058f5e822ec17760cbb0bdd8265c182e74f8b102c30043c1275f8be02c2ecc3a9215490ab8829c41a520b690bb4826543e7a6805850583372900b1ebd045d82eec197617bb04cb8305c69e609b2a7fcc2f346f0177f98ae68c91aaff31d972e7c8788c13657bf9860087e5c18ae1657065d826ec2f761efb0f5d8281c3a9215493afcc2d042c12) (ReplayFast.packedGroup 6 0x154b049585cac5ca5521d8bc5830b4e039421d8aef82fb43fbd5c1d840085af43b661d9505ca8577c10ea4ba9054d85d2c3a763828b80ec20042d7a1db33556927b412fa157d064982a4c2d261fb70adf969d42e661e3b049d874ec3c96154b0ba58592c2ab60a9b2c76829fc3caa0b2d043a879d4114208c10ec0527b6100216bd27d691bb412320d19058c85c6415ae1fcf0f808901c75dd46ed8afc9abb2f5db17210f9082d12d5db08010b5e9d1b4beda5acd3c7687654172a15df0fef821d41536174b0e9d8bbbaf1db60ed2c76c773471c256a918298d644d60960edb9dc87afcfa8a6444afb6dbde410020c010b5e951b419761efb0ee3875242a921eb10b04878241a52080704dd87aec1682097134b6876543f2a15df0af787fb49e89696db536929d43fda1def0b8f8594c119a15dd045f91f34132a17a532ba87c943cc61699264a5a9b6b60a1def0f5f9cf142a760b4b061d823342e26734521985d1b6d4ea786caa36c5fec2e0e5dad06945e1b63d9a38e12b548c14c13761eb10f5d857ecce8a26271d729d6129f5b09e50b62833146d761e1f068f9fab41376080704438e3841a525dad2d669bc12bb5b1ebd0b0482f742a9245850f7d832ec3f4e0967054b87f3411da1ec30b468908412657ead860087aec2bf61d490aa495114b59a1e0905a0825c42ddd6aad840082d243d020981059885cc41162088f0f4785c04101e1fed2c56827949cf25978ac56c57e4b4f168ad85e693fe4e15b30532b54826ec3d7615fb13139db2412f634eb1a7055cb63c1e564d177751cb6159a38e104dd87aec2bf616270b938205c3d2e1d490aa4954b4825a442cba96c57b45575552d8600855c4b2520b410694829842ff61575065d832b4bb11412d86009bde45bde0d290bb482da4141234eb065e82d043dce09e70fe0858847b220cbb0b5d8e5ac2aea15330f53878345ca2098d2680510b618027b052c16c30043d7a0b41053090d32a05b157f1f6185a7cec9a0c3b0fe98e14a9f9b3ec3040f9d9342ca62d44a3e6c7d9c3dce4dccade6c20042d7a0b950fca87f7c1a3e15ed0fe98c8ec56860a6ca6e6c7cf4eb9b680505d95573617920b290bc592732f39b1ebd04418560c2a7149cd85d99db343d521da50ea487bec1976361eb766c57342a614ecd8b629cf12ed9b499520da9e934cc9a72cd2d66d2b343fda0cbea566c2fb474d572cdaa66826a43a921efb0afd832ec13761f970be39c332a99b0acd27c282af4132a1ee7065d87e5ca19970cd84ca9433618024e4d0ea48552414e2167104d4879c4be2a0a610bd087af4da9a0acd11d0826ec2c4e172721a6c5dd42aea0a830bea5b536139a23a1055e826ec3dce09e70b1385c9c102e0c97065d85aec188e15470f638769c12ae7544a726c2b349089764d8af6855faac9b15ed0f07599363ffe15ed04bf5e9363ffe653520069ca343c12758d04ca9b134ff1a698d26da5b136909a0a710ea4857ec137615e738c682eccfa1a518ca426c2eccf8ea76f504f982d74fde97f8d85d9829c43a921efb0afd832ec13761ec70fd38259c3af66d8d05b285a2c1316518d061687f34b3196d8d8428877441861758d8be39b1d413760a710afd87522b31b17350fb65a636f8ea77f53b7a5c636159a2276a8c6d3a34f8ea0a710ea49f0943ffe4db4a746c2ecc3ffe09f33b7a829c43a9215fb04dd8579c99e9728d85d9855243df609fb0afd877ec197616bb04dd876ec188e15470f6387e9c12ce0a970fdd8781c3c8e166704ab85f1c2bce1f870f9382654da1a430d2e8682ecc2ce6098b2982833b412ba1fcca186c2eccfa1b168b2e86db25413e56d0d8fff936d4f21a17350576830b43f99790d85d985a2c13e677f50538960343f9a640d05d48202c2e6a0c010f5e823b4d81a0c030ba18330c13860b6505ba85dd43c421e8d0b3c9703616720cf8b606c7af43daa09210b4182dd2c81b0c0104108a5441265580d8f5e87d74e9ea16d50601832d49de9400d8fcb9efe419761e0927fac7bec2a9177f586009d7d42a921efb065d822ec18f61ec7054b82d04156a0b650f5e82f44126609c30f305d7d618021e0905a0822ec15760cbb0b5d8761c138e169705b2955d412657ef586008782416da4e94a77ac5d0c16e976f5860082eccf1ea15490f7d857ec197609bb045d87e5c2bce0b4104f987ffcc9ea4cf5b64a936d2e9eb39d10ba9856b2c9eb0ab5061692cd2f1eb0c010f5e82ecc3ffe1e0905a09efe411760abb04f9832ec2d761efb0ec387b9c3cae09c70ea482d9413523f330ff685afcaaea0c030f91854e42b060b830b05555d62db22c40b2bac76cc3ba61f330f1d854ec3c960b4b393a830ec2e161712bf3ac5af43b660c93054987ccaeceb0b490ed9830942c4a62d10f77569d63fda15beb53ac7fb410bd4a758ff687afae4eb16bd056d82df419c67024be3ac2ecc2d165474b63ac30043b8e34410be3551d618020bb327da855243df615fb065d826ec117609670be382d04132a098b123a53ed618021fff0f0482d04117656f9065d9d6d43df61ee70eb68752413521f3d0ff685cd42d7d4db58ff685afaeb6b0c0105d992cd419761efb0ee385524132a1e0904c5992d4168141b5860087af41766519538ca95654826a65353b9a942d42ce6163304d987acc19060c033f4287d0c132a098b325a82d043c125778b25ac2aec2b7656f90b5d876ec2ace0c671059542d63d7a6995369a826cc3d660c832c828300aee6b0c0104cb85e5c197617bb045d82fec60814b358600822ec3f4e096705a087f343c120aecb69ac7af43c667d65216a8300aca6b17e7040b8305c197609bb0bdd87bec100e0bbb2282504d618021ebd0fff825fcd6aa6995276a85df4e06a09970acb82e5c2f2e0cbb0b5d876ec2f7608bb051387c9c17f60b410ea48552414c21e7104f685afc3c4670e4b81ac7af43ffe6e9530ca827b42d7e1e2304d98330c3d8609c331ea827ec3bf616bb0edd8289c3e4e70e4b1eac30042a925f150bd09bb54834a43150ec38211c3b76))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b704e28aaec2ba60cb30b89878ec3a760b3b0f2585d2c119615ab0bf58272c3c5633410b7085f5c3fe226cb0ac48bcecb68166c3a8219a80cb60a0d1d045b96ef43d9a48513a289050c3fb6083b061d8792c2a960b4b056d826ac12d6159b064d9ed0cae8635210b9b856e4afa20c990aeb930a4456679b0aba1c76e42b721f2504cc5ed0e2d7a0863053182df42c6a4869043a85cdc2caa4d432be88575a9a870bb30ee89190c126217e30abd827cc2d76155d0f53822f42b1a0a0ca0a1c7c4c2e26086304719190c2bae0a6316b98cf028c871ebd0ee8824c412f6157b2682832ec2d760c470aa385f9c12ae1e63059c85cdc15f20cf9060a85b64fb920c030f298ce92a08716bd0fa283254178a4f41046b99b84978a0ab30a9d82d2c18761f13048199112970741830eda9760c178a08d7050e91c0abb0769832ac18235a9b070bf929de8575aab070805059996ef458025983aae694872d307080535019860c143a73b8b0c1c2014aef94183a541874dafd070c950b4a8b0043f2e0c57065d826ec1a4e381f05669aa0ef1061ebca541c7af4a6064883064a85a5458021f97062b832ec13760d271c0f8e5d4f1074fdd0f9185e0c3ee9488384028e5d49ff209bb2d8191c0ccc06381f27ee82224138a1f992b0151c0e3e8a57c527a056c0ee6060bc5060e8235ae6070c1d330154c0e189617c504028e5d4a4055d0384b09c40c653e08bb0f5d832ec13761ee704038315c58026ffcb881c7bb4122208d70bc59380c99ba7602b701c77443c614e0384e299112ec070b110e9b5580ea8920bd6b301d680c11ad4603b5de87522f4071fc5362e5680eab9a472cb501d6ef458014a0384dd87aece0055203b34e8dd2c8f3a3b80be01c300418ae266704dd830442bc22c34b201d15741979440386538769c15ea0a4cb401c32ec2d4e1e0cb801c30043dc21fe105a05000e3e26171305318cf02dffb1ecd27fec32f42fba1fdd33fed25f41a5147fd84d99cff42b655bfd84d99b7f42b654bfd8f31877d2e7fb1ebd05d9858cc3c66489cbefec7aec6ade4614b6fec7af417661d5304a98300c146609f2bcfeda004653d59fd85d98ca7c13c208bb055d87aec76160cbb0b5d826ec1a3a097b0b5387b9c124e0ba704038315c89fa0d291b5087f742ba208bd387e855743fea09f304268778c2b6944fd8eae87944117a090d0ec6878c2e1fb08bd0eae834a46d4215d10ffa82932defb3b0b194f9ddf65f024614abbed185413763f80a3bec2d2415b61edb0f2582d2c14360b2b13d88a4b286fb1f2118255f5f6179a1ddeaebec288416816d7d85f289ec465661712aabec7ec42d09657d856c85b64c639797d859682e246dde155aa4becc9bc1765717d848283012a2fb43c91829585f6102617870f0b89f4abcfb080705a3834a412ca09d1057c599f6801a2c00a33ec2eec5f260c02ad3ec7af42f0e081735e8830e2a4fb1f47056389c0284fb229f04b2834a2b8fb1ee32f4a5b1f6a90a1d48a63ec7f742ba221c31260828243a920c010f66832f447ea1de705a0876ec3f820b7b05185bef62ff60807065d826ec3b0e099739de5eef663560d28addec7b349a216bbdac94879c41a5173bd840b90692a77b33411dda95f42877b0c650aa25f6f62bf245bcaedec5af43b660cb305598580c12161e12a2dec5af43d7a1db3319e859dc1716533d048a85a54580259790fcb8215c18ae0a5704de8280c138a0cbb0b5d826ec3b7622b50bd98761c3a8e08170b238300c3bb21ebd14a883264c98208f70acc90c7416720b4306918230c14c608f9040787c4c44ea2b750bbb87f6c7d4a09e30f25856ac11b253e0a99ed48f4b2f1633d8b5e87af4947a1d8b0b4a8b004b2f21f97062b90034137a0a03065d826ec3c1e1efb0ec387aec102e6e790ea48300c2ba622b51b20832cc1272527906918203a947b523d0bc5965e2a47b0a033a6e87b34bbba443d04dd93f74101e178b373c969e2887b08070af38315c47420cbd062e91574141e0c6305aa854b44e66155aa7eec30043d7a1ebb0bc385c9c102e0c0317358348c2eea16b50ae182d043c421e38aeeec2584b3ba080f0b88859dc2f1609c5115a95e72b3bb56dd1ab787aec47ea09bb04038315c4742455d0aaa8283c2f162a74ab6ec59dcf5ba0b8b356e5eb763d1215e50ac45ab7610560a2b0b158792c1696174b056d830ec15365c24a66ec2714fcb974dd84a694d742cee60dd05888203c169a0a0f16f796974653d60ddb7ae8203c2f1609c52bae5bd76169a0a0f0402955e2aebb1ebd32ae826ec2e4e081706018b9ac2caa579ca9aede574101e17110bc59957413761727373c9ae74af39655d840293fe28abb699d05d95e576dcba0b4d050792576100a55cd2c76545761a520a0905a0505762d6a0b40bf2ec8ad4ef522274b72ec3004169a0a0f0ff087b845bde0b412d2ec7aec5bc209bb1f11834a2a4bb1db305368342c10d97c5d85e9858d414d96c5d9e658dd2cf73a1d490aa4826ec100e15e711d0832f413521769069458176196a0ab5060187b5416816f9d860082f842c220b40abcec314ca33a0ab2a3cec26ecf73b08170ecb92a72d73b1ebd0b2a82d545cd60a0f06019f676176617e7040b832ec13761ee704038315c47420cbd34cec75742aba33a10694546766f223ac2b0cec300c3daa5f78bf4ec76cc14e615b704478fb0c656627b0b34ec30046b167a9d8af08304416816a9d9a988e3ca953b1ebd264e95fe42b6617750fba87b0c3b060c02a64ecd3cc3d79749d8b5e832cc15660bd31e385e276100215610bb087602913b0c030f29827caa13b1fb130245827677224f78a04ec594c3f621ff10fe9822cc59860988ab8ec57b4183a0b4ea38ec22dc17ae17d7358ec594c3fa608b2b98ec8144d892084eb18ed1c141805431d8f5e85e643f3243150601534768a5238e104dd87aec2bf61d493d949b874a23a3c7b2d14544769c8a0d28b08ed1cb4a43a094d38568e382dc3b09951a7589c7aec3b0d2920e485feacc3b0b490fed820ec3c96) (ReplayFast.packedGroup 6 0x7d730f5e51dce14320bc50aa456dce3df61dfb065d876ec117617e70f939c74afae74eb32a59826ec1a461f231261555ce2efe6573ba969aeca8ae71d5d055e5e5ce3ff61ea70694875742d52090ca8b9c32f42ed2326aa0b9c5524fb661d48af39c55243a927db33a96875faace767b30f7d827ec2bf60cbb0b5d826ec2ff615470ba387a9c2bce7873055e832f43aba0d290474911ce3ed20af8bc39c3004122a1715057c823e43f420b410b0287a7c19aa1e0d11d18307c2ca659b2b3d9c55243a927db30ebf9aece2bda15d30659878ec3c960adb3d195f6ce18021e09310282d042ff60cd50fe09a00a8b6715dd2cc65e6cef0665a02acd9c76cc2e261f13053187c2ccae961b384dd906ce2bce0c57160089bbadd676a930af353ace18ae7732bb59c30043d7a0d270f938229c19761dbb0bdd822ec2fce1dfb042382d042a920c613a22824e2e967467d05a0552cebfa64bd3160087e5c18ae0cbb04dd8349c102e7ed2b059c55d41a4e1727065d826ec3f2e773396009e34aae6717fb38198201a8e670b2b30998d702b6670bb30517832bc3f5e5884a999c2ecc2f3a1f9d0657833fc2dfe17bf0f9e827343dce15e7065d826ec117617e728995c4ce3fc6164ca899c5c9ce3a5613394189192282673ac1065e5f8ce3b4e0ba7065d85aec3dce08571377598ce157a1d5d22945e8ce2d7a17130f898338c41e57233856d87b6c2bb61e4b05a58232c10560b2b0fa59968aa8671e4f051198a4a88670c953c19c5a5458021f97062b9c0ce197609bb06939ca4a80671ddd05ee99ff2bfa709cd3ece9e34c97a609bb0b939fb4a8fa7165d0faa85ab2b7a70abd12908343297a71ebb11fa826ec100e0c5722ae88e82bba74dd33f695b74e3b8a6c7ca6e9c7af42cba1f550aba8b9ac2e6a0c0304168320c2d5971d38f5e94a4ce88a7ed2a0e9cc14410297ed3860087af43eea1775046a83354cda7415d060151b4e3d7623f504dd87f74100e5c932782834a2c5a71ff12de650b4edf3a7cd38f5d88fd4137617dd0fee9b24aa9a77d5305ef5934e13761ebb29495e34e100e15e7062b9900c474170d3b3a982584aea627b104958792c3e360b1114258577aaea709110f2759d4e100a435313d8824ac3c96099b25fe83174c6a71ecd2b0c50d4ebca61e4ebea9c2014a8a61e4f0eec82444bca61eed0b4e87a74163a0c9d0aef85e2c144663912e0e83314ea255e5386009b14c2bbe5c533efe92c8c942a6fbd04dd855243a921d7b06738579cf80a710522ca5714e14467452b629c2f34a2fa68acba29d680cb3055453a4298577c2f16081d2c29c271414465c1ca429c76d4179a178b04e283074bf257f93bd4e83002bf270b113a2899e4c197a15dd23c959e4e123a47938fef8798cb526162321c98792c159616e120c950e4e16921db304958756c2ba61fad056e87b742e1608bd0ee482c4c18ba17910ed882a94cc3941938ed9820ac13361fdb0f1d82e2497fa0b130b168242c11655a93955d87c4ad52709bb2549c5c9ce5276a831c0f54a4e85260c00b149c5a742bbd42938bf08784416815c93929982ecad927080733fe5324e92fa38e0ba49c32ec137617fb0afd9898af12708073fd15624ef13a17d90fec820043b120b890b5087b043b015f138f5e8566452a2153906018320ca4f94713860087af4b9c64ae305a052c4e2bf23ab2b989dc00ca62708bb0f5d832ec13761ee704039bff29a271dd93c895d44e3d9a3f92aa89ccccc5801651385558286c80217913840082d24f3c61d31059885cc43e6208b10fab855dc3dee0bf706878323c131e1e010b8087d249fc60b8b0b0c857e42d7a7d232cbc826f418c609550f89821d43fb60c3b0f2582d2c16360adb0a9d82714196615d3292482cd489827722a7f1c59dc14320bc50b5e82444fb7a0b1d0bc59c38c3c1e1e550f3a821d415c21635056585b2c3c96154b056d8556c91c579e3a93182e2caec569e384bd875ec197609bb0bfd857ec8c057ee3864e85cf43dce15e70ef395b8e197609bb0edd822ec2bf60b7b171352b8e15b216d12d3e824e4168616f8be71c5a94623d5ce38ecc831442cf14ce38bcc8b202e9c70c010a98824c415a217a1069485aa42c9148e39d6182df2e1c77d2304f29f28ac1c70c4b0f4e9f7f4942a6fbd334a91e8ca54557638f2a857e43cc673233e9187c4c10ea1fdb041d830ec3c96154b05a587a6c14b60cdb056d85cec2b36155b046d8776c2a767968b8b1c85d4109951638600995f43d7941638f5e8204c2b32087905b19698c3d060b871de091212f4c70c6332225698e102679cd05b15298e3b320c510fdc5498e2bf246a2b131c32748c05426390fe825eaf8c72c012d518315ad8c708bb055d87aec197616bb04dd825ec174e08070553878c415ea16513378909f2ff4715e737fe57e8e2bba08ecb7d1c7954b9461e74bbd1c2ecc3c4a092504ca51e8e1766179d0fce85adc195e0a3f067f85bfc3e7a1ee70af3832ec137608bb194f91852cb471d8924d182e22f3470c31193091852d347091133115268e10020b490ad882ec4453141a384889969412915ea3befe99a54df7a72a2bb51c2004169217f11c7451a8e17167d23279156a8e13765bbd2551c7aec653d72a3a50a94a8e13760ce70af39428af94769230b5e5728e10020b490f8d82a6c3c96174b0b25824ac2c561d8905c48d5cc653150a386008d5bc964655cd0aa49f014a2b94f238f2a879d2ee4747230b3b82714af39472384889f6f4163a46230f0752c8e3d3a65a4b991d965419c66868b191c22746e825bfcbe91c5af43e360c9b25d48792c16960adb061d9e48e3e260c633c545a48e3e360c9b054d8792c1696174b056d830ec3a760cb304e9976f416f96623aae6984728c471e55041a821d2b447080105a487ffc19020a810b4087c4411220c91054885a442b9217570b6b830dc3c6e0ab70f5b876dc10ee16010580857e4df857fc384a89b80abf8716e105c45bf0e3bb216192e8185e2c2d7a4d8325c187bb4cd861d370b4e8247411ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a90ef88782c1a521fdf04f982d74673d7cdb84009bd6c3f6e1e8f3f3a82b3c3c760b3b15da8792c119617b10ed88592c12561e2b16609096c3b016f5b8b5e876cc8f367d5b29ad87a8c2b6e088f043f82d34dafa6fa2a9adde26c141e173734ad5f56ee2b6329f0f5d826ec18ae595b043b8263c17fe695aacadcb004f0b5695b84009796c1691715b840082d242dae157704d79796ef8b60ab3272dc78ec16762bb50f258232c2f621db10b25824ac3c561d810ee49096e4f623732be2dc200416920c5315648f4e4756a33b119a488f62f0b70bb3045d82aec3d764bd3065d85aec13760b670f7387c1c174e0807062b9466c1739479b85d985b3c2f1e08cf194f9e26c11760abb0f5d8753c197616bb04dd93acc16ce1ee70f8382e9c100e0c5705ce8b004a337339f0b1e875742aba0d2904f9875946d4215d10ffa833a42ada084cad4dc2714198a27c2a54ddda8c3b11729b9777878ec16762bb50f258232c2c96092b0f159da8c5bb1649bb18d9c8cc77bd789b85a69688c9a25689baa8987aea91371d4d2e0e922a4e789609b845e87f741a521e510f188ea8c3b1a1f2d1ee959c6e3dda0a1d2ea48333c2d9e174f0bc79e7f2a6370b11062f58c6e3c760b3b110f8792c119616e90b25878acef11651b8588854ba8a370b390fbc5e46e3df61d48ac8dcae7c16921e3b0a9d82cec3c960b4b0465824ac19d617eb0f0d878ac4f620c650ee982054114a1dc90af882624e2fa1544a10dc25ec72825feaae0dc7974b9256c1b85e29a78c2a6209310ae887b446f460cbb0f7d91dcc3a9226270b548888a80370c013c3587af2bfd763533c34825744d8177eb840085af43ffe16530559878ec1276153b059d8792c2a960b4b04658592c12560cdb056d8556c3c360c3b0f1598bac2b2a1d950fca824dc2fee1e2f0bcf830fc2c7e093f059f82f7c165a161905a6820143f6215df0f2782c44d0d562eb8fff82014e0d60a0f0b0782cbc3e6e1fbf0bef859fc2e6e17bf0b2f831fc2c326f6b04b0824443a9e1fb115da5bdaea8d60bc53435822fc3a9a4d1124289d1445802696b39b5c2d242d7a1fff0b328278c12261f2505318205416fa702504e9821a48d2209dcb4b5c30043d7a156f0ee8991241262097b0abd832ec2d7608bb0bfd8329c3b4e17e704ab9bbc415ea08bd0fee834a4165259f105018300ca79234ab05a0551aea8921d4f064a961aaf0d708991911561aeff560800b435c5a74b595486b84f194742e0d71e63048990cc416aa38c2bfd5c9ec43f6266e13bc4826241982368ab3d5c5994e04947ab8fff96b342bda571d0f97820fc121e0cb704bf875fc3cfe177f04af828648b566f9d37e5516ae3d7609bb062b8b0048da549ab8b4a82c54f11551ab85038b7bc2f761657160057aae3ffe5a2329559eaacb59a15ed0566825faf55764f3356587b343ffe0ccd0fdf54aae3ffe7cab32b9825faf957080105a485af4b85609610b0c9ccac2e6208b10b8095934ae5a1e0f0f1d874ec9152752d0ae98792c2e961713058d8756c15b60a9b05368e5cc14861d34b995d08acc9e63b1f0f1d854ec3a760b3b35658792c1696174b046582b6c18760a9b0f1585c4c3e2654a9251583444181e0b370eef854bc117e0c5f055f826fc3b7e4bd33801528ae16220cbf0aa7988ae4f626a9ca115d6b341a22571cae15dd0aca856657304875d0aecae60cb6aa15def2c5f1a64f32d66857b4ae3a1f2f041f875fc3cfe177f04af82864df9708052d6553f2e192a2c0118298552483921f96bde5daf2ccae6083eb5e5dcf2ccae61f2eb9e5d172cfb9615ed05fc875bafb9764f30f1d854ec3c960b4b056d830ecf46545cb8b0c9872af3970bb304038579c6582179d0fce82cf2c3970bb33d6582494164a095f05379d4b42e2608e32365c774459b57acbaab99b32ab5970bc53cd95ab2e2d7a1e3b0a9d8792c16960adb061d9e48c2e256ccbaa659932ccae61d7eaa65d95cc3cfd64cb9bc0826ec3d76172734a596b34c9e61e3b0a9d874ec3c960b4b0ba58592c15b60c3b054d87c4cb77a2c012abc9e98cfa95734ba64596e24723e45733d645f52e117e0a0f0ab782efc7b66266712988b0043a9e0bc52cc15a52efc96414b16009ce2ccae60bbea0a5df00ca4957e4b8b7a9a80c8c961f13063199114c496571ca325c30ecea5a0b4b0a9d927ccc4960b4ea925d95cc3add624bba29905246f021dc504dd823ec2bf60c0105d998d4cf0d21fdd0bee827cc16ba0d290bfd832ec14f6097b2414824c42a62578b8bc682d4418421574bdc5c30043d7a1f75302e85dd2e71716f522c590e2ac717080d055e50e2eae16080505d987894124a164f05e28f584e525458ba99997a2c11764bd3065d825ec93e62f8d053782fe441a55e8bab85927cc5f1a0a6f38e982fe42fce0cbb04bd8e47ad517165d055e87b9c13ce0cbb0b5d87e9c2fce16672ee95322e723e78e121e48d642c91727b1060e9624af1170c010aa48752443221e51052882d042de20a613ac2855d41976080d2ec455c2e2bf208053c7985ffc96160cc50f4f52c2e100a1ebd05d99e3cc15461da305d185e8c3f460af30f57824fc2c32760b05e285714199e0c1f0f4f85e2c93e616530a9d82d2c187659b2bb05c5e2ccc15560ba17c96fcacc175df306679dfcc11de2f8d2a05822ec3d760cbb04dd825ec3df608070a989d38cb121540bac05905cc3afe15ed32795602e18021efb0afd832ec137617fb0ebd854c412626ff38f2882944440177f3bcd8826ec3d7615fb2f39959cab7e70c010f5d85e1c2e4e09390bba87dd42cc243c4aef9d17cc3d7609bb24f98be34f36208eea2f9dc7cc5f1a49f2acf9c24c4d3e7086105a0527ce183a64f2b8f9c23bcf362391f2dc4826ec12f6157b0fa3832ec2d7617fb0aa387a9c183a7cf3065e82af43aba0d2904b2911caf9e77873061d82d2c3d3e153b0ee9902a2c9e70ab3062999112f1e70bb327b985e743f3a7f73299985cf4192a6eb2bfb9c7a54112a6eb3059e53dcecee608952b998cb02cee7) (ReplayFast.packedGroup 6 0x601785b385d9c197609bb0ebd93f9e126215310528879448fcf68c906005ef9eb3f60c010ee89f2ec14a21e5104a89679cd3ce637b05ce82d042bba1eb5045e87fd4653e7162acf3d49ece8a169e7860082d9c2ece0cbb04dd822ec2ff60c470aa39e6c416820d29059c8768494f57ae78b2e9e3ecbace1dd12e73878c414a2727b293d822f2b9cf0c010f5e82ecc12f6157b05bd832ec2d761dbb0bfd85f9c3f2e1e070f538255c3bce08bd0fee85f741a5209f30ed28794475465c870bb8822b418060b4111c882f8c13b24286aeb3c30043d7a0bb3349d9d144b77a097b0abd822f4197616bb0fee85f742ff60c470aa385f9c3c0e1ea704ab827cc1a521da50f288ea8c87525c870bb887cb43ac60c0305a0882d416720be30f688276419f164679165825ea88cf606738339fe9c3c5e179f3bd35c19e2aee1ef73bd35819e191e093f3fd3c5e2cbf4f695b12988a9accf8d77a785d99949c12c21d610fb09229cc54e15950bfb830fc167e178b04029614c169a0bdf3a2896ef4d276097b0ebd832ec137617fb0ed38755c2ece6e2730dd82e74416a15dd045e855743aba17f504f9834a42ba21d6538b194a9e2ada2cf8b153c20043b02164b0fa58792c11961e3b0aed82e2c2d7a2a6b1e9c913ec156548a78400826043a620bf706878263c171608053c4d8283cfa4e1e0f3a2896ef4d276097b065d85fec3b4e1d57259d899e2fa4f1dad349d875ec13761767271382e72ca4f4b1331e39791cb5f615950bfb830fc167e178b18218f02cfb8e6e278b0e9389e2cba0c010f5e82eccf1f6329f3a2896ef4d27608bd04bd855ec3fba17dd065d85aec13e60c7b067d85fec2fce1e070f538255c1a521da50f288ea8cb90e1771060182d04136a1ed90f689e0c2cf8f164b1e9c8792c55921e3b05599cf1e2d7a09bd1ab458f1e17be0a0f2d7d5f71e10020b490b5e876ccb5f61d9505ca829d42f1658530f8d8326c15361d4d05a68f50c3c960b4b0ba582f7c12561d6b0f0d858ac3a7627b1065982acc17121d890bc9876c43b921e0b0f328242c2f524be106348244c2e4a0863055c8a19416f20d290402859bc3ca27cbaafa3c30043d7a0bb33a2896ef4d27615dd04bd855ec117a0cbb0b5d855743aba08bb0bfd8769c2fce1d57167c87eec3ef609f30694833c412121d6917e89624416820c03042c8b28abc8f080105a485af413020b310b9882e2cf5ba082b0f158fec43c9608cb056d82cec7da17c4784f099c1cd10d6c4785a69344a988f0c0124289d144b77a693b04bd855ec3af60b7b3703832ec2d7609bb0edd822ec19f617fb0f638769c2fce1717054b8781c3b2e1fc73d8382d043da27586a1c3c3004168215b51c6d858f43f197587bcc3958ec3ca21ff5173a5e61e18021ebd27438dd0498521ed9063085984180665072bf29321a9d0f17c539825da1e3c62097b0abd832ec2d761da70f53821342c7a160ca943c311c2a8e451aa143c311c2a8e5c0cae43ce74412c60d0ca643c74cc170616b2aa43c792c2a96082b0695988aab10f08e3198f5a21e3d7a329f0408822ec3d760bbb065d826ec2f76097b061385a9cd20d67078f738aa7cdf217b07860082e0414a217093283830549a0e0d2926e487f742aba08bca683c2f243aba353305b25941e132a2cf93c83c75743d523aa2b483c201c182e37412cfe93aec6d4256bb04c182f52dc0f1dd13d039e6c490a209bb0f5d9caeaf40f329f0408949ecc6f54a07865382a9c197609bb04bd87aecd7c15c07840285f14defa3741040b8305c137617bb1bc082eec653d48078b4a8b00484c61e30b003c59842ee94007869482ca4b3e15ffbb8b1825ec15ea0cbb065355fee17aa0983048651feed3f64388bdfdc5f14d4295bfb8b2e82af43dce09e70af3832ec2d7609bb045d87e9c2fce16670b939fe4cbba545fb85b4834a2f3f71e511e30567ee6086096eb4fdc7a9c4f820abcb8fdc5ec4576a4efb0b5e82acc18a63ab505be53bee15b61edb0f2582d2c10560b2b195a56bee1716695ab57dc7744eef54afb8f28828c2e5f71ed1052654bee653e693ab17dc27cc2aba090d20bd85832d9f716bd0559832cc5d0609d3227dcd5a416f978fb845d87aec197609bb04bd8581c2d4e1ee704038315cc1356f7ba5898597a9ef709510bb15ddeee6f64eb33f199d6ec1376084d0b7d87f745565737b855e8b7bc8265637b85d9822ec3d760cbb04dd825ec100e0a47062b878c4ff861e51059c834a4bcfa1fdd0bf193b2282f7096305ea5f9ee157a3b350f738779c19761dbb0bfd82decf4f709310a9882b444a114a7b84b287de2e4f71e51363d549ee18021ee73add832ec2b422bc0b63dc30043fba17dd3c3d834a43b422044bc3dc7af4176609510f28834a42ff61ffb04038301c140e0cbb0b5d826ec3b7617bb0b538751c102e16470b2b82ce413e60cf90ac682f8c180609d504b182832eb771ee70ef3832ec3b7617fb05bd878c43ca271bb86948259459f161bba59d82e7283770c573f5dc26ec95455ebb865d82d9c17394ebb8f28830345ce956bb8f28875747ba61e310ec6822f2d5770b4114c0825eae577081726148dd04a2c60938be5dc2ecc3ba21e3104bd875ec16f60cbb04dd876ec2ff61e270ed387e5c3aae17670ef389bbc173a15dd045e9dcee3aba155d0694827cc12ca2fd115a88b3e296770bb30ee885774117a1d5d0aae834a413e6096522045d4ee2c961d4b0f2582d2c10560b2b31155a4ee2a620931389dc7b44b121513ba71d82d34df464d130ff282f94fd394e3b843f82e2ca6b5563b86008204c2f8a37412614824e4a2c61ed90b309c58c189a17dd0ff1570ee158615b4b61dc2cccce360c2d281d82adc1a1e08af061f823fc15fe57db0ba7540eecfb60aa30edb8323c3d5e093f0bff8333cafb709c534ad59f6eb5365bdb182f9f36ab7b7080105a485af417661d9505ca858dc3bee1e2f059f8793c14ea329f0f8d82a6c11761ebb0f2585d2c197609bb0495858ac3dce0807062b89ec417121d891600876c43b92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2f065782bf42bfa178f04029e26c178a0b2f2557c98d4c2f972af8f5e82ecc10265c2f0ffe823cc19e61d8f047e87bf43ce616cf058e85dfc5dde1e3b049d82014f1360bc50f258552cff7248510b3f82b6c2fb61ddb0bda87ed4d276097b0abd875ec197616bb04dd822ec3c4e1da70f538345c3c2e617d0651879642a720c9930978298c4869612f860085af410260b7d05e98750c11c633c105778774415b258910ada82d042c9a1d990f10858f4f85f17630686570be180216bd0f5e9e73c10aa0c55052a87fdc3f3e0a3f04a782c74107e752d1777878ec100a789b05e28792cff7217df056d85f6c2f6a4dcf0ee8879bced220b7d19e082f4c3a861d59058f5373e126271633b43825ec3fba6068bce7c30049d9e15f70b2782014f1360bc50b2f9fb3eef461dc73ea787f1a9d9f0c0127a7832c415621e77058e8243cea5a080505e2859242bf61dfb04dd876ec3af61f870498877443eee2eef3c67c78ec3c96769133075233e176608bd0bee87f7413e60d290f289e41cb90d4f4fa3a795d3aee9f5c4f22a755d3ed88e17bf32a751d3eca9e7b4f860082ecc2f3a1f9d045e820143dce1de73ea7c32ec3b7608bb05bd9d53e12623fef0a985953e100a694ea2a7c5af43e963d3911b95a53ee8a248512dde94e3c193a748f05019593cec9e6c472b875d93e18a64150ab27c7af4d276097b0abd832ec2d7617fb0bf38781c112e095722278300ab89f16bd0b258792c3c760ab30b018a1a2889f1555062982acc1276154b0eed9013cc09f0bc514a85013e17660c99121a8218c3c1609f30aae822f43fba0d290f289ebc475460985056954e3e991e6017349d825ec2af60cbb0b5d822ec2ff61e870f138769c3aae1e070f539f3dcbd1e1f8f30dd9d7dcb9cd5e8f860082ecc3cf26e2705ce85774117a7a8f8aae8757413e64c17069482e043aca5f4717e8857147a02206aa647db11c3a9d748f864e82c74ce1e460f0f1d9023c3c962f8d05a682efc178a660ea047c78ec3c96164b1e1595c3c169a7912ab87c2f14d2d5670fa8879ac3c3c961e3b23075ac3e100216bd0b25856ac15b617db1e1582df4c88a4331348785ed413a60c650ea187c842eb1690f85d990cc4ec1e7024a887c2ecc8c1e1e3b0f2582b6c678267ab3b07c2b743c164ec8b307dfe442d79460f865982acc2ca61dd31fc95283e149e6513058e8792c2f161e5f056d94644e9394c0f8ed98222410e6640fac079a03a881f17c53e239311ab01f178b182f5a03e3b661fb304009b9dc190216810bab85b5c186e1e37055b876dc3f6e08772d11874dc169a1737040285e2ccbee096126fb8c10c2bad6df78be29f11a9bef1dd13d035d7de1766163d3b9d597dee8a25bbd300b9a4ec12f6157b0ebd832ec2d7609bb0bfd8311c2a8e1e270ed385f9c3aae1e07051387a9c12ae1d97133c90bdc113a70f6a17bdeb9cc3757cf78600857443da2713b069482d043aba790705d4858845a1208bca47bc7fc42fad70f785d9877448eee163d0aae8757413e60d290eb28bf4456a22a44a3bbc30043d7a0bb3045e85f743fba09f30694876943ca20ba92e438300c17c6797706868588417a979778f5e82ecc2fe61d63059c90a1c15f208c304e1828542d656e778b5e9a1dc12fa1e8f2a3b856fa8cef08013a9d9f1dc3b0217f10f1a829b43ab6548705ad5f1de2f621d5505969e5f46d6a095aaa3bc20041692178b3f3a8b4e49cb5687785999119c2bbe080f062f82afc137e1dbf0a978303c3bbe178b040290c5c117e6e3704b0967ec3ba268b704f08300417667ab705e497adc197608bb06538769c3f2e37a305a082bd4cde209f30f1885f043b4a2894af5bc7b9c117a15dd065f8798c5f521ff10b8f5eade18027cb7065d829ec12f61e3105e09c4dc16a17cb78bfd8789c194e1da7069482bd43fba0965042694a9cadad68b7860082ecc2c7a6337065d85fec3c4e0ca70ed387e5c88060af5337882f8c109a09f305d0856d416ba156d38dd58cde18020a7b04bd878c4178215a905a89c4dc2b42329f0f5d9b18c13760a151f515c4de18020b413631857142e3e591b0ef75b8de18027451242896ef4beae163d286b9eb5c16827037065d825ec2a6209311683820842ba21dd10694825bc3ff64bd10b5d877bc130e15c524eb5c0de3d7a0bb3040985fec3d0e1e2706538769c2e2e0af528eb85874abae4403042682b0c2ada4dd72964834a459f2167336ebc25943fc54dd785d982d744c3d55d78ee8825bc97a21def0ae285e6493af0c3914a885762a3af56d70ae8834a412ba2d0705ce875ec13761766ab6bc7af488065c3b04265eb5e18020bb30f68824c412f61d7b065d826ec194e1da7220185d9c15ea084d0f5a82984173a1e5d04ae827cc3d162cf8a86bc22ec44460cbb0ad48d422beaf0bb3045e857742fba1fdd04f99b95ca6ae096f25e8877bc2b8a4d96a9abc30043d7a1dd10498825ec2af60cbb0b5d822ec2ff60ca70ed385f9c12ae0b41069482bd4a7920b2906018280cb3e16e57860082e042e824c570ee8824c412f6157b0ebd832ec2d7609bb0bfd8de8c3c0e17673bb8834a298af08012cfd825bc54d64bd10ec0877bc16421f210ae285e6417660b0d3a2892144b77a08bd0a9c8a5442bba17dd0fee95a44197e09f305018269413c6267328e885e94ae220cb2a6cbd3a5ca32e153104989d1443da215d1045e8de8c2bba5ebaa8cbc75ec16f609bb0edd85d9c3bce4468a74bc2ecc1026161d065f9d14490a25bbd045e82b742fba1fdd04f98234c134a7f170498825ec2af60cbb0b5d8311c2fce1e47068b8255c2e727ce30b059e7343ec57f17860085d443da20b411339822ec4446332b1e5985e9419760b293ce68245c3cae2dd2a18bdb89c18021ebd05d99ef9c12c2601705ce85774d2767451242896ef412f608bd065d855743aba17fb0f438769c2fce1d57260b827cc1a5261bb05c0857443aca2fd106018576410b25f470ae2830e2982f0c0105d9822ec2ff617070fcb91f9c16820d2904f9824247041) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed30fa18bccbf5031ebd05018555418a60a634a408300b95030b1d04af8bbbc3c76093b0e9d8792c2a96174b33078776c1536593eee40e92043af6c48104dd82c742f0e095f17779d4b4f19d9481b0278326456e9a481baa78300389030c0104bd875ec197609bb0f43857ec2f0e15490ea4a7c0416821e09048f8257c6476c0818f1d854ec3c960b4b27489983b3e030c0105c0828841872604f0aec7dc0618021ebd0ee891b2c12620be304bd855ec3af60cbb0b5d826ec11760cfb0aa387e9c12ce17e7054b87eec3d4e15fb0bc387de418065163056c9e7342a720b41049982a0c14a209210f06834342ae2158d04c6854f43f9a15490fb687c2332030bb35f00874fc3e7e09f30fcb8595c197617bb04bd8281dfc0209111d1a7f806d2b6094edf00fb8042b5eae012d997b8079c02ae0184889b0eb9c031ebd05d9a70043b460ba30bd187e8c3efa16fd7e00be806d27646cb04bd875ec197609bb045d87a1c3c4e1da70afd985f4d5fe093d058e9cbec870dfc0186678c10db80346cb0477670063d7a08133ba796ef4580208fd0f7e92144d276097b0abd875ec197616bb04dd822ec2ff61e870f138769c2e2e0a270f538345c2bf61e1730be8328c3cb21539064c9dffcd2b616cebbffc3004102662632eff82b64168258910510876643c421d490bb1854f41a195dff84008204c3fc66aff0a9e824f4163a177f1777878ec12761d3b0f258552c2e960adb0bed8776c1536619f0fea878d42c9a1d81389d9fa7ad5ff0c010aa49cbfe18c215d8a97fd2f4c100a329f285f5f3fee8fe09612abf943fc3dee0a2f0fcf820142f16774f12988593c178a79bea87fc30043d7a657f0f5e93dfc2ffa757ea7bfc30043d7a757f0f8c822643f5e0afd0afe93acc137617870f0b8204c100a3eb30b1c85f141945757f8402942faaaff4c0f3bb7595fe18aa0a550e9f87cfcc4fd697fb8019141292ff09970ecb832ec137608bb0af39c00ccc656e7fa5e9946ac432270030f28931f41a517a7f840285f14132a3a9f3dfd5c9fe2a6221433f3d589fef3f651ab3f19834a42ba21fdd04265d1fe18021ebd059985e2ceb7e6dbf2bdf9eefc18aa0a5505fb874fc3e7e0a4104a78b54c2ff26afaabdfd303c199e080534af5eefe977e157734ad85e3a977f0805361d942faa77f1ee70ef3832ec3b760b7b27f35b6fe3dee4dbfb4ad8593aeb7f08893f5f828bc3f3e71bebcdfdde8c3b8e17c72b7187f1ae37f0c01040282444178a7ecebf5fc30043d7a0bb3265f82ff42ffa1da305d185e8c3efa16fd2e5f83274163a0805048882f1488dd5cbf840282444a17d4cbf840292b7c9e7e1f3f3cfd8d6445bde0d2904888f382e17f7003285fd8d4cd27678690eae825ec3fba34e0a79fde4fc12220c010f5e8204c770209bb0f5d857ec2f0e1e172abc823f43dfa0ca305e291dcc127215390ea4914fe18c25d7cbc9fc7ebc8035593f84008314c2aaa0a630f81829d43d322072bf1fdc00cf69d5e3fbe1f958fc157e6c3f0bdf558fee47e154f062f826fc7a660c9d058e930fae47f776f37bd92c4c18fe7adebe1fc303c2c1e6c3fbbb792c4a987f7adf0e9b8203c3b7e152f0eef832fc117e178b3a968bbbc3c76093b0f258552c15b61ddb040282444e8a248512dde82f14dbbe0a03063182d54486a0c99302795a442a716ddfb2ef8774412de33c1198f5977e180209312503825ec2af60af5065d85aec2ff61e270ed38255cfede0a4d2b6b8238c17024f8937af5eb7eeede08050bc592b7ed2be595f3faf92c4c991e17df0b3f8283c3d3a0b1d05df8bbbc3c761e4b048882f14e8a248512dde95c3cec9e660ebfafd688c169a1736b7afc30041766081329648888c2ce60b410f68824c412f60cbb063d85fec194e1da70b8b834a415ea1fdd0504829347ba26dd7122d5657e96260b2eb4afc30043d7a665f044c82bf42bfa178f0f4e82444178a4aaebb2fc7af4aff6160cb32fc2004180216bd0f5e82ecc10265a9f0ffe821dc131e08fd0f7e879cc2d9e1e9d058e82444178a177f349d92144ee9e2eef3a96825ec2af61d7b0f1d874ec197616bb04dd8792c2e9608bb0f138769c3d4e0d170f0b985f415b617db054d8328c3cb2153930cf858d43c6a0b7d0ec085d0416827691056c82bbac33f0a750aaa984bafd3f16bd0ba08755417aa0a750686858d410c6243505be56a7e18021ebd35f787a74163a5b1f042a8315414aa0cfd04fe820fc12220bc517779373c3c761dd10ae88792c3cde1d6b378f854c4c8ce2bd2b78fc204c3ca20d290bfd832ec2c2e0ca3191956c7e18021ebd05d991bbcd27674512dde825ec2af60b7b065d85aec3b7608bb063d85fec188e1ec70f138769c2fce1d570fdd8781c3c8e16c70f538255c3f8e7cf73c0f822f4919e17dd0fee8300c13e60d290ed28794489de17890524829c4132a0b41136b82d92f03f1ebd05d9858f42aba1d5d3afb827cc1a5217390eb28b3e45fa2245b042485e2418060a51307782652d7df0c0105d98253cdc4e66ef300b9a4ece8a25bbd2428825ec2af60cbb0b5d822ec2ff61e870ed38755c3c0e1ea73e7b95bbc1a3a15dd19cf986ecf51d56efa20782e72cddf6df7281d51bbee0060c490fc4822ec3d760cbb04dd825ec2c0e1ee704038315cb1de15d10be8834a489df1d5d3c8382ea2b1df0bb30f18879441a525ec91f51583be4aa23ca305d25fdbe176617dd0fee9001c13e5776f840082584dade160105808235c163a08b70bc58bbbc3a76174b04e58776415c16d6fa0b787a74113a0d1d06678253c2d9e174f0bc7879dc2c9e4c8f04029103a82df4a0f0bc5830043d7a0bb33dd7946bc17fa17fd0ed182e8c2f460af30b7985a3c3efa16fd066783274163a08053c4d82f1418fe446fb49d825ec2af61d7b065d85aec137608bb0f138769c144e617d21c382e043da2166105ea9373af75f080105a485af4166217310458859dc163a1e0f1777878ec12761e4b0aa58756c15b6155b3e2e9497416fa0bb51d61546be18021ebd39578226416ee) (ReplayFast.packedGroup 6 0x4d1d04dd82da43d76761cd5f0c20141666b3e0c5f0c75ec100e7110d9f0c5e2dc7c20961570078f8773c29de10f0285b14b77a2c010afca47833bc30bef0afc9a80d2bc209c50ea793524c222f9e0caf0ddd3d63c21d4f2b1f93525f3c3e1e118296e786198a5bbd1600857e4ee9eb1e10ea7958fccc45b1e19298944eba3c32531324d64786efd65b04f0f0c25c42ce2789b0f9b9bd7bfdc3175736238583bbdc316f5743087d151dc20cc50b7b63b869772b6e0fb70f06043d79b6e18f5e82ecd79c20bfd0bfe8768c174617a30fd182bcc2f6e1f7d0b7ea0b84166609c50b6283314199e0805487082455f40182e184e282444199dbce18f5e82ecd41c21ffd0401823cc14ee1e7305b9a63841896b8e10b67823142b3d84e1aa9491f247701b8e18f4e925fcaa5198e184e285b14198a16cf048882015f682e0e14870d8444a17de0e1848aa0d0341c3fb610fc58212c83b20c0105d9a1d8413e60c5704dd87aed2ec21e9104c89201b2ec3d3a104888ca7d8ec309c50bc761d86198a0c9efdb0c2ecd46c2179d0fce85adc195e0a3f045e87b9c197608bb3f1f827142e9da36186009a2a502c21e410f48826443b22178106208201412221e3104bd855ec16f60cbb0b5d876ec3c4e1da70fcb8289c3d4e1de7137782ecc163a0c9d3b2f855742c7a09f35310856d4e2c58161860087af4166616c5066282c7c12229661044c82bf42bfa080525576598692ba6111380187e24189208bb0f5d832ec137616070f738315c8dde16150fe8820c489de3ea2f130c7b9c3bce0cbb0edd85fec16f64afb069467186180217a117706b1863e2217570b6b830dc3c6e0ab70edb821dc138a08d75c3082445a741b8618402b6186b63e4bd3385f7a1861692e3a10f88857242eae16d7061b878dc156e1db7043b857e51742c7a1046bb5e8497a6700369d0942fc162a1f15373f75e862f1608050488b4e8495bdc7a18444bae84c81e1d8b0b4a9b0eda741eba1a5e994bfc653ed3a0c5d0c2585a742557f3abf74e862d2ad441160078e861802f8a15d10825042a821d31065882ac418520a2904fb85a3c3b1ef1a10ec58325458021f97065d87bec2bf2774f64d0825844a6216490f3b72686d2b68ea10f3b7c6873942178b4f50b0685fd42695b0f3b706877d421e777f50e12851d41bea19298857e4ee9d9ea1d750857e4aafdaea18402857e56d418ea185e2824442c91b6a1bba79303c3cee0b1d04878bbbc3c76093b0e9d8792c2a96174b0eed82a6c178a09110b24857ec3bf609bb0edd875ec3f0e09310ee8a47043eed9ca18afca32843d3a4c0f0f3b63286100a17c520d1879dc836609bb230a82584b5f584a1b0d9857ebf1430c010b20879043d2209910ec8858a43c521f57051b85edc14ee178106209201c100acf20ff90c25ec16f60cbb0edd87e5c3bce26eee790c78c412f6157b0ebd82dec197616bb04dd876ec3c4e1da70bf387e5c144e1ea70bc38765c3bce15f978908775dfa42096104888335c17163042fe90e1485da42178b1821a6483da430bb30be291854c6460d1d3b2f855742c7a09f30426a98842b698521859985e2cee9e25314c90c335c4dde0bc5058ea5d04196df12185d985e2cee9ebe2112988335c4dde66f1064e98beb7c430bb30bc589bbccde209f30aae822f4ecbe15dd064e832dce5360cd6d310c5f743bc60a4cc310c558c17320c78dd10c57e5e441da218b2587d2c3c9608cb0f1d8576ca491f22185d9b2b042f3a1f9d042e87bcc1a1e0caf0aaf828fc19fe16ff0ab9a5084117a1ee7065d822ec653e7b4eca10c762c122a1715064a85a541896774f4d60bb1042e7a9dc1129885d3c163a1e7f3a968bbbc3c761e4b79e0825ec2af61d7b065d85aec137608bb0aa38789c3b4e17e70f2385e1d17821dd138b18293411c60be30489856d410c60ad9238994a1b1783ddc105b77cf0749020931045d82eec3ba20cbb0bdd82dbc3b0e0c176ee0fea04cc1d9dc1b4ad85d3c163a1e7f1777878ec12761d3b0f258552c2e961ddb054dabb043da21dd105b7b870413761d7b5240822ec19761d8748e0d64fccc1de1c18400830043d76178705a09983c2e8215551711876035d83093138b1855ec3af61fd50b5d826ec14ea1ea7068b85e1c2caa0a0d3ce6b5e033583096134ad824442e9dcac18ed9821cda581f2c18b4abed045801d2c185d99f3fc3b1609150b8a832542d2a0c4b0fc58212d9482096145a083494164a1ef7051787e7c19be09df0fe4820a4ee9e25310b27bdc0414dedc81045d82aec2b760bbb065d85aec3b7617bb04bd85dec3df61d8704638559c18ce0c170a98829458e820b1d04afa5d07f5022eef53a0c9e44cc1dc7418ea4830b5e301fb418fcb8595c54860cbb0bdd825ec140e7a7ac5a0f5105f082ea413ba7894c5748283410ad796ccb06831ebd05d992144d276097b0abd875ec197616bb04dd822ec3b4e17170f538345c2bf61e1744a08768c174617a30fd187df42dfafa00c4a0c30043d7a08131600823f43dfa0ca330be854e53c821d49229f855233c830c010409854f4127ae64105a087b4415b21661389979906180208130528876643c427c2edd20c2ecc2d9e0ccf04f97a906191e098f1600729061766a7810abb87bdc17ee0c8f04c7827cc3f2e0c57065d826ec12f61ebb297d7b1063dce1de7065d876ec11760b7b5240751063f2e1657065d85eec12f60a071d1a7e10618021ebd05d98215418aa0a550fcf874fc3e7e0cfd04f987e5c10ae1657065d85aec2f7616a7048b82e9c140ed7810eae878f41a5215d1042675e061026160d27bd828334f030bb34c8083494164a0a2f0fcf8337c13be1fc904149dd3da702091126df74e069b7ef7010537b720411760abb0add82eec197616bb0edd85eec12f6177b0f7d8761c118e156706338305c2a620a51654087525e302165d3f718577412bec08117777c6063d7a1fcd0b78bea05fd020c0360c0c7e64643e1538ff40c5af43d7a1f8305be82b6c2db61e4b0aa5878ec16d62eef06598c8cc12be))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d793c3482dfc15ba1ff10636739c62f1617337d5898c6c2b8a0a1ecb38c201416226a931bc0719c6a6267f933c49826ec100a4a92cd38c5af43b661fff0edabdcc411260c93054985a4c18e61fb7063b87a3c2b1e17af0f6f85cfc15fe17ff0aff85864100ad470da38c77349d65d471f0d887d143bcacbb104b0afec530e209c54ad882b3b30e3a87104e282b3b50e30b1d05bf85ccc3c76093b0e9d8792c2a96174b0b258556c1536d2b0dfd8c30042e2a2c0152d8874f43f2e0c570b2b832ec137617bb04e285b1412f61efb0f5d8281c159e0a1f3a719338c1681cbb1e6d882714159e0b1d0f4e832742e660cc50b62874ec1222174b054dacac414fe1dcd1fc9736c74b62b5b104628267b6b630acf3989a56c6ab9af8b1308e696c658021f97062b8595c197609bb0bdd827142d8a1efb0f5d8281c159e0a1f04889b74bc36315f93e31ae2c42f160ab30f1d824ec3a761e4b0aa585d2c2c96155b054daeac53962c6b1169cbeac38d6353134a58beac6178a0acedd58d51dc159e0b1d05bfb4ac565620a7f0ee6b618365630b4d279174ac610021ecd2d8f829fc169a1e550596821d411822072ce58e32c412c22d39331182b3b196353134a5882b3ce0066622ca58cca7d8961e4b18ee692f4ce695c4b1a6bc919dc16fdf8b18f66b9f83716317c56b9882b3d916209614458722c7a16288b18f669903ceef9b0b18ee69e6c3a163329f045d87aec17760cbb04dd85eec8cee0997062b8305c16fe3741068e91ff3ee631db30fd9a9cc3ae631e9d0488be844c1c5a7318fffa104413fe1dff0f5b826dc2e1e1f0f0b578757c16be1e3f0fbf857e4100a0c010fffb08441666178b5288af8c43c2a0c19660887d3c2ff61ffb04038301c138a0cbb0b5d826ec3b76774f04bd8751c3d761647129892c4c60861fbf0bb7833343ba2163105288254416820b39150f6f8c617661fff7c6885c942e2a0c154e1887d3c138a774f129892c4c60861fbf0bb783335f682693b04bd832ec188ea2310ff7826942d4a09f3059c85f8c8d95a231b18db4784156627b139e38cec455919c318fffa9b443fde16c5244daaf443f7e0ccd7da09a4ec12f6157b0ebd832ec2d7609bb045d831ec2ff617070f438311c2a8e1e270ed385f9c3aae16c70afd85e1c18021ebd0fff82a7dd7a20d290bd485745a7a20c39049c85a0c18060b430fa1859342ed216490f30975f3d7a31da545e86af46169a6acb276662f4617660ccd7da08987ba7a30b490fff87965bda215a5059c831943ba6275f06599c4043c76093b0a9d8fb043c96154b05a582f2c14d61d6b0bf58336c15b6096b0f0d830ec168a736b040a87bc42ede0cd10b94833a415f22681056e8238c2d327024ef68c30043d7a0bb304f982e94187a70c9122d833a411860b8113b169b463ffe09a50f5282a7c198a1fff456887efc169acad1b565993cb15a30bb306669805df682693b1111827cc12f6157b2c05832ec2d7617fb3ac287eec1a5215d1061e8c48448b6159d0bcc8294412e215d504907e347eb22091566c8830043d7a1fff722887efc199a693b04bd855ec3af60b7b065d85aec13761dbb045d831ec2ff61e8706238551c2e8e1da7057385f9c3ef61e0705438791c198e1ea70afd85e1c16aefb91054f858142ede17394928bf9452aa2604f0a9c8300cd5fe15d905019e73415060b810630bfe451d42097f0f0ea81432aa30c010f5e87ffc107270c978a882e043db2165905018560dff22d85104bf7c5463d7a0bb3040985764b12216c30ae18d9058ca1fe51860087af417660813061c824e42d06569105a187d0d7f2216590510820858ca31d490b24a29442c9a1d69069482ea417e61e0b05256294617660c8b0bb4879b414799251860087af417664ce37b7082d0418061ed90f68826d412721e6105a1878241412164d0645828f3c8a31fff42c8691463da21e60e228c30043d7a1f990bcc9d2cbb0a30c010f5e85a0c10b21783049c82d04d5fe0c610f0ea3a8540a316f10f28826a41a19ff91d3a08c8eb7f230c010f5e82ecc10264a6304a89c32416820a7905a187d0c3da21d630b268322c1495fb918f5e87745c4228b91060182f8c118616f8c5c8c7af417660813044185a0c15064713061c82ce415b246cb2c4885f8c1a1a0bf30525736463ffeb5910fa77d647ab22b59184e297e9bab231fff0fa787ffdb3221fbf42c8c2d34d596ca91327976646199a60177da09a4ec12f6157b0ebd82dec197616bb04dd876ec11760c7b0bfd87a1c188e17470ed382b9c2fce17170fbd8781c150e1e47066387a9c112e09570afd85e1c3f8e09956308a2a457921ca91866282a7b1523c11117f79f7243c3a0d290f28a084411bacb112f89991a379231ebd05d98204c2e7283114848829443ca2713b2c48937241a520a090b39823a45ad616051ee887f8c18060a4d04b1bdb843fea16f104568582b21230c010f5e82ecc1026c3110b39b2c441a5215d105b4823a45ad616054d8887f8c1806164d2e43bdb842eba159d0b7887ad41442206acd88c300452a23dd12ebe72c463d7a8211046e8300c175229510b38829c42cb1c311930f82ecb06230c010f5e82ecc12a270c92531a188414f2569105a08758c3e861ed12bf2827cb4a231fff0fa282254ee9e991105e287d3b32231fff1298bd0442b8a1ee513d887fbc1656631b05a587b6cd9f5c111860087af43ba22fef3ee4855941a521e51410882374147a0c0305d485e2414e23dd105a0718462a9255cd22fd7e8461802669537de99694ab9a15490694828243ad20b4105289e68b24231ebb7108c5e1c102ea410e108c2585f8218211846e9721bf8231fff048887d3cb5f61fff046282a7b98231fe90ef4834a3e8231fff05e2857143e9e8fe10ff769046127251630a9c610462c321ecd6f70bfb84febe6c470bef859fc141e0b2f0b2f831fc2f7e0a5f0f9baaf843e8a178b7bf082f94178a15c5264782fbd1fc3da2168f07df86ee9eb1e105e28753b2fc359d105d979f863d3a55cd2b548c14c6f02) (ReplayFast.packedGroup 6 0x9e29860082d05ac5209310a98821843ca25b84eb14c2dec3b761de7055e875750c5317d5127a7e8a618020b494814be0a416828c2904bd82dec19761dbb0bfd8779c1a520cbd0bd482f742efe23ef0acf89ec43b9263210ff888f4b18530c010498854c48fce0861065d855d43dce638b0bea7e0a6bf920c010a98829443f8208210b3f85e142bf2d9093bf58587b20530c0123e99086c126215316fe485b557391dfc9860082d048fce1fa1056885b4419760c3906948c6ac14f617b905a871f2618020bc37de4c7dd42eea09390a9c859843c420b40e5e4c7d14142a99c90bfd832ec12f61f670f73824c42a620abd7d24856a41786178b0ae28567c2c3ec2f10600b67242fda177f057682ad412ea0b415ce4c7f041359d9c9a85f833733393fcc9065d8b3e416528ec905a4857142b3e161f0bc583074c6421fb10b2982acc3c761e4b049589ec4c9021dc8c764c2f0c3eea16550ae285e2c8c920c1d0acf8587c15b609db0fd88594c3c96174b04ad878ec3cb60b2d045987f4c2f99e2c984ae9fca3459327430aba8335419b9fcc984bd87b9c4701dcc985e287ffdd4921d8b0b4a8312dac92be490ea487ac59a92262762a4825ec2af61d7b05bd9a78c197616bb04dd876ec2ff60a27047385c9c3bce6dd331028567c2c3e177f06628594c2bda1fd30459878ec1276153b0f258552c1696092b0af58346c2ab6085b65a4829c4b05a16f53bd872d26169216bd0694bc1242f5217690ba0877242e7a08a5062e833743d0a172d0b7a85c0c2ea9cd49845d87aec197609bb04bd8201c1262ef090a98715264c4e097b065d85fecdba662050acf8587c2efe0cc50b29857b43fa608b30f1d8792c15b646490afcb01237c931efb0afd832ec13761d7b0498854c538c21d691bd1759262a921efb0afda9926197609bb045da2f83f4930c010fba85dd4184269f2f524f2924100a56a8e524ed125b8921d49562487524100a262721e482dec1a521dbb0bb495383b89315fb4e24c26ec100a3b80d624c5fec1976097b04028989b689308bb1b10945cb28931ebd045d82eec900a0cbb0bdd8349c182e4c9d0fba85dd411aa1ec306017c126180208bb0bfd9457320931dd116ba824c3409315d32e3e70126185a5eaac024c2ecc3ffe179d0fce87dfc157e0bcd0b9e73e27af1297890ff6830742a9dd7898402bee232f13e4892d6679e27f7121f150f669bde4b599fb89a6bc96b3377130a1d0bf6832fb371316bd0bd587eac3c960b4b056d830ec7d860b7cc9c4dfa0d7a120acd4b3887c55fb134ff904dd87aeda9119d898566b3624178a9670e6c4f1624137608070af38315c58020cbd201995c738b131ebb0b938205d55e27b8b2b8e666269d664bd304dd85c9de5826a8b060087af49d6654b325e99f6741376087b047d85c9c10ce1d6770f887f34162a1f154db895c7525120c03173585d0c3e860cd5057682d04121217a1713082af42aba1d5d04068958414619289860087af419060883054185a0c2aea0ab505a082944b7a609210eae949f419e1b4898b4a9a80ba913172720a4b97c3c9130c95333e692263d7a15dd065e87b9c2bce0cbb04dd87e9c12ce17e70b9387f356611b0898f5d9544dd6119089e304832542d2a2c010fc58212c18ae09bb0f5dabc23de1316a939e46bc2618021ebd4b848215418aa9a7149f865c278e129a715384d946cb665c709994f96ef30e130acd57047ec269a52b508dd84c2734c165db09af519988b36131e630adc7ac261176326b11fa832ec2ed24ff4d984d16ccf7161743227c78c2617ee6f9d040770c26185e085f38e98297b7a1309cd33b977426f5da0800ce84c2b342a5ded0984e2b84241311cd09da84a342613761ebb5c846d4262f8e15e711d0832f417664c931c708262c4d5db909a94992a4bb213178b65686642618021ebb0bc385c9c102e6a8305a0aabc4c00e1e38f084c78ac11960b3b34f082acbfc1333b105be6f82615321e84ef04c201c2bce4ffcf704c2a945561ae09860087af410aa0c550aba8777bac130bf90f37658263eead6f10bba698264c960a38e304e69c5a01215770617826bc2f5e152f05e6ac8258ec20889200d6c8263bb20801328d820142f164ff904dd85e1c7d660bc50ae285e3c2f9e1dcf33709646c17ca08e5324db9bc43e4217217e78a602415662e5f0659660263c760b3b0f258232c2fd61e2b41789d5e3a0130b4955f88272417ee1e8f040782f355fe2167706889e80cdf95aff185c5bdfc43e8a9670fbf8c20141622967127fc826ec3d7617870b938205ccdc2aaf1064cbbbc42ee9abf1860087af52ae283f1042a8315527e37d7d0eef8201416223cd2c1f8fd3c43e8a1f15457882f355be1edf18fd899d135be3db7166f8d3fe4829209bb0f5d85c9dc3e2e5f1860082eccc6a678690fee85f7413e60b5d069485fec19760a7b04bd854c4126271c92bc5787c61802727f61b89f9eb03e31f750bbabbbc43c42178333697bbc61802c6f10b1c859841681f6f1991d87f4cc139d6f18600b2bc43d79e6f18400833044d15c6f18f5eaabc43eea17750b1c87b55d5e315c306016abc6e88a1ebce578c7cd4c3398af1842f85e2c178a15c50aa785c7c3bdec2f18afc9646b05e30b0504c47f3c615b616db0f258552cca021feb3abc733c613f24bd0c678dfaecf125f4f1f6b8857e529e1d4f18f66b4dc329e3d5714278793c612de08bf0bfcb92c309e3cd71042f85e2c100a1ecd5ab8b5dc482923f5369b8825bc97a21def05d9935e4f0d20cbf056e85f745dde09f30f1d826943c9609950b9d85e947211d77184b08ca7cb3f61ebb04dd9324c71c2156514d776dc6a6267f92cdb8d2f4cb7f64eb304dd823ec2bf6172724d574dc63ba2644931a9945241261c3718eae8203414a235912cf9855d33ae32c9911917b5c7aae28d7166b8c2f352ce18d7184e2820156ae369a30aa7755c63d9a5c06cab8c5af43b660c93054985a4c18e6173f0adf82f358ce21f450f8ab39c412c20bc5056785e2c2e661e3b0f258756c133e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d598ae285bdc19ee1ff10fd8bb423eab3080105a49c7ec171232990ec4695662d7a092b05958792c16961e3b0f6d82acc18a6fe08e4acf9965e03216194cc4ad1c497a654b304dd85c9c10ce1e67040b87ffc161ab48926e985d354912085b195d822dbacb30a1925e99be73ccb3a519054a93dcb8cb322b35578619663d7a1727040b8e07d55e20b99186185dd394b31f8b042596ccbe4b30acd340094a4d9b1192598ff890ef3c4b3169d0a9768967f8b2169d058e832fbf8b3154f048e82d3bb8b3094d3d5567166c5a60d1ef62cc20042d7a1fff0edab41643c320919068c82c642e320ad704bb858bc115e0aaf0f5787c05e0b20b8f04e28927be0b336bb05e28ebbba0b308010b5e87ffd34e215950eca82e542c6e1e2f061f858fc127e9b9904a682d3417beab990f278271527320961053a82a6c2e961d3b367066e66b83aeb9986628347b5733f3996c309a26ce005f39985a682f7da742d860c9ccfed04a77eb489343b89bbb073315e3654c7f667b0c25e3edeccc33142e3ddd9985e18288de532169d058e950cc101e1d370adf87afc10be0cbf0afc9192415b616db0f6d8792c2a960b4b0f3587f6c3e760b2b534c825342c260a130488a1a65bd32d861045f77a66169215d30b328222c90a21edd0a9c8772419320aa50bc882ee34d3309114d4ca1a6612defa99c908aea6613761d7b482466a663d9ad861678c822fb953315d30b32a0863e5330911524c8253585321d9f056fbc26385337e95040085af5e1321d9505ca85e543f2a16370efb83404110215df2fe9857e58e31a4998600ad425611209bb0afd8561c2f0e921123b98752568320938f84cfdc657c321ebf04b7857e48c920adb0f2587f6d9e3208bf0ee69c9fca85258ece78cc798d1e3309e305897dc67242209bb0f66ad4232e330c010658875243cedc719aa699c34c17bdfb19cd8c8335c3ceebe18cd8cc28642e221fd70600a59c4196216b10fc085f2419ee1d4917d587bec13f61dfb065d85aec3b7617e70b3d8331c3e4eaaf12b8287dd558d23d22d28ce76252111c51984dd9e72dbc11f9198bf38205c182e0cbb04dd85eec12f6080705dd8b29b62331e95044a82a54d52679cad08cc5864d0027f92c08cc7a54c9a679cadf0cc58659ae1de198ff8895ab3c33164b0fa58792c11961e3b0aed9d2736c3309bf04e6831fb2c33d019480c82f342cfe094d0edf8288c3fda4d12cd0cc30148779ea19860087af410aa0c55051f874fc2fbebb090eef78866159ab508d10cc2b35843378336684608662dba088afe0cc57a42fd20d28ee0cc31c57c119c1986008229ced6617bb05108211c2a71b4199b209cbfba8331ebd05d98768c2f4616f321c485a9ce92609a6ec0cc7af417661da30bd1826fc139a47faf80cc56dc3f6e5a22e80cc773520331ebd05d98224c132615930ec982e4c10ee098f05d785b7c167e0bff047e879cd8fd21dbf0511a9fa63fda9a70e3f4c76d5b99216cf763487bc5c6d2d5e9069385c9c197609bb067d85fec12ce1d7b0af3b77a51b520d290b4a8f9abbbd30c0105e4abda42f429c61051885a542b520abceaf4ef3a583d20bc974f482014770209bb0b7d8759d5ed199e9860eb6423d3d30c0105c082014770243c904dd87aec2c4e1e677164a78a383d3aee90eb485da4197a1de70edd82dec4d45aee98600834a42ff61ffb0403832ec2d7609bb053d825ec3ece1ee7057d87aec197a0abd517482e0414c217a14e30855d414621ff9563468ba618020d0905a0875b54591bce98ec585a54138adf69065d825ec184e0a670f73824c42a629c610eb4ba3a41a521ffb0b5d82bec2aceaf68f474c30042b5208510f2885aa42e7a0b41716482aec2faa16bb0aba82bec3ada0d08efb4c33ec12ce8f6967b46bda68b660d08e7b4d16cc16118f69840082d242f52176949b4834841212177f0acf85fb4647663210f1d8792c2c96092b0ec089ec43b9209b104c464da6b31a1708f1b4c30041786f1690b8a832542d2ab56905e4875a51b5209314654b6ea4d575b569f2b48349d4c921726f2b4c30051952dba905a0822ed9a92332b065d8321c3b0e08c77dd4854e3e2d30c01633482f254cd217750530bb9a41976097b0f7382af42b52e668f734c33ec6f460d090eb6832f43bce1dbb05bdb99a6100a1530d334e71242e4dc669fd34820151b51fa69860087dd42eea0a615134832ec3dce0cbd0bb4875b41a520d091b1a87feb44d30c01045d85fec16820d292fe4830844421ec698402b31a358d3080d05a8731a7df5208bb0f5d832ec1376097b04638309c1a4e0a671dc0854c43b161715064a8567cd15222230ad4821443ca216a90f5682e142bf217d50b0f830743eea0bc32c8d7bea618029b290ec5824542e2a0c9504e2a86a51b52bba905a09a0a45345fba985c28596377532a4545d476ea618020bc30fba830843c424348c5d4da0a4180209310a98830843f8215755ed4826b46efe0a66ded4cb3e4e8a2178d065d85cf43ece0cdcc6d4c30041a4e0b270b93832ec2d7609bb0bfd8599c11ce1d7b0af3834a41262153123f387da418420a510fe085cf4135a0cdcd0d4ffaa42e4e81a984dda2f83fd530c01625482d0519522d0704bd855ec197616bb063d8259c3ef61e0706638289c2cce159f6154b8b243d621f710b0f822d415da177f0bf687fc4c642591b05f282623855386290f288757417520af10ec2822d42eea08395228632a618020bc30bba821842cc20931141a824e389530c010ba0821442a62097b0abd875ec197616bb04dd8259c3c0e0cc70bc38567c183adf2905e187dd43c421538ef94d8c841002bb2905d482e143c7a161f0676b68843f62591b0bbf8760417ca17f104c46eca616e2c2f10b0f66ca610020b491dc08fd4c1376178705638589c2e4e1e670eb3b2f2509c2178b04e2b1f24183afa29059490f25c5929e290ba0821442a620b7b0edd8779c197a0abd056e876a4132a0b850bd28587db44216530ec082acc3c76631b0f2585c841642092b0f9589ec4e951) (ReplayFast.packedGroup 6 0x6c5305ef8577c169a5e52f842e1c143a6db085c84287b3480359085ff82a0214d8a687057278602170e0aea18ff82c5bd51e0a0c010f5e8215418aa870549f863c17b6120bc30f66a9263ae0b1ebd0ffe8200c10ee0b3f4b0c61c163b6ad304fd82cb0048376b488ed82c26ec3af6eb058ee8acc13560b08c5788293beb160b0ac532d17cc1619ca3efcd982c7b341261d305840085af43ffe0b330bc58288d4fd21e19048c8346416321719056b87b5c12ee1d770fe7820bc2c5e08af055787abc175e1f010b0ca2414171e09c5050e8c17b120b2407782c7c4163b1217b11c85744173c0aee04c882c2e64f39a0878d082dc00d840ae788c082c2015d8b1fe058b6d8552c3e762908cf02c7fb50821ee058e9b8553c137e0c0f0a978777c3b7e0c5f059b8217c143215f90402b6813740b83990ba676817e40a2c01062b826ec3d7670035a447c816178abd99710287bb4d345e205c844b7165fb31c2059600a5e2494060c56de02c271493e5dc05c03c831fb380b1ff10fd28c0c41311cc05da02ad3e52712edf8da02edfe5c80ab11949c4790163ffe097f55fcaa013080b0d270b93832ec137617fb0ebdbbfe3500bb4f9400272016180209310a98bbfe43da217fb05a0832ec3f82791ac002c2014952609bb0ebd8201ddff30c010498854c42ba21ed115d16dfe611760bbb065d85eec3b0e0d27060bad3e43ffe938904bfb8fe557f31fff05e2857143e9e0a9f0ff785fb4b235e3f98f5eaabc42eea1f750f9a8300c2f0608050a9c7b7e63ffeb1f90fa782015b3f217357b7c825ec3af60cbb04dd85fec2bf60bc534bf767e611760bbb065d85eec1a4e0c170b9abbbe363f308890b9aa3be4100aaef9045d82eec197617bb06938305dddf3aaf10bba6bbe7edf2cef9b549875eb1df31f155d7c7dbe6180209310a98857443da237a305a0832ec18422342dd7cc30043ffe15c5054f87fbcb236c58904dd875ec100e09310a98857443da20d291bd18214419760b41069382eec2eea17bb060baabc369f30895054a92a4c137608076608713e63d7aaaf10fba85dd4127208d575787a3e62a921d4904b8859c59a9241c97824743e64f6217ed11f7783e63ffe16530af6822cc3e4a1fd333f082a143d621fb10ea487d3b1ef31d7b04038300412626ff3376679de70ef2b87963bcc5e7df6f187798417ae1e3f6f3a5795c3c824a43f92164f050c82ccc2f16ea3905e182f14b6e61d490aa48201418021ebd4e0caeb643eea1775065d87d5414c21d873b94824e42a7215c36228695e61766088904e2ae1e412521e2504928349411be1edf0fe4875cdb4f21d8b064a85a543d2a0c4b751c82f0cb7e609bb0ebd9dfe412626ecd0528b7b6419760c870ec38349c2a721f750faa82355cdb21658ed3cf71e42f16ea39232482b6c3c961e3b0b0c82015b9b20c1d0ae28247c13de16530ee9822cbb8f308a30be2a512518f20a953d3f631e790f20d270f938229c19761dbb0bdd85f9c172e084720d26e1e730f20a953c79661e750f2533333b96a1e62d2a78f2e43cc300575b21f750bba832ec19aa1d8705a085984127180798f5e82ecc3ffe0aa30ed182e8c2f461fa3057985bcc3b6e0c8f0f5787d7c127e17ff0fbe825cc13fe15f90b0ca8ce4199e82b9535c85e2c138a0805060094efc185a0c1d7084a9564ee9e27b17aacb46e413761ebb04338759c3f9af9b905a08335414a21e0d1a529bb33f3730801069087604118209890f78bc6e4156a5fa2f8dcc75fc3fe21e9ee8dcc75ec100eb0b13766824c411de0b910f28834a42f521f6918e0ae8e43b620aa5062e82aa42cca41d30b9569ae61786c2b90b4a919242db65bf30aa5826ec16d61d7b58589bb34126208ef0f2882944546647e6e15cc2014ac1582b98fa287c54192a0a15068ab8ce501720bc306008ee04a77e09bb055e87aec2d0e17870b1385c9c3abad3390fba85dd416828c290406859842af616bb0f23829e42b8a16590b1c602e618023b8129df826ec157a0cbd0f5d8589c2e4e1d5d699c82d051852097b065d85fec2a8e47e7069482be417ba08ef0ebf877b42f16ccf10ae28307ba6735fc905289bb33c673165d6c0c68ce61666178b05e2b50652c7208052c05855243a9226270ebd826ecb7e61e9f05e183314178a080529dfa58e4b01647730ea4905cc4c4e1eb10ebf825ec2af647ab11f78bbbc197616bb049d85fec11ce79730aa595214179215eb068d8556c183e165365a4658e611767b790aa4875256892169566a46e8e62e7a1e95059e668e78fb21ee6f51ceb0e4104a083704fb830bc173ee6596b2c8293dd8721e953ce5826ec3d761727040bb0c23d8730c1d48446b0e748721ff70fcf82c45d432ae090f4a8d34cf395a439e41c87d14138a0cc50b62ba0e3b07317110b3b660e62e22164ef41cc5f3c123efb18e41cfff643f6e158f0bd787b7dccb28119484490b4c183a0aceffecc2ecd09b21e250692830dc3dee15f705178237c3f9208290eb9858642bf2fbd8e3ecc32ec11765292fdecd4c6c100a5b734d6c83254952609bb0ebd8579cdd9a09310528b7b641976177b0ec38231c1a4e1f177aec859743eaa173d0bc6855d3ebb3f1d90b27875242a9216f11313a7185edc20bbb066985eecbe2a1d85060bb114555e2220af8ecc2224183ae1093ba7a95644f62f559766c827bdedc2e6d8ef6cc3004117617e75d6c82d0555e208a70fd085eec108e0938f36cc5dec118e1f1704788334c1709bad9845d85f9ce3a59ad9ee6c82f142b8a164f048f827bc183a63210b2987ec5b442a559055989ec5d9b22bb4ee6cdde8c6f424a92f66cc20042ca61fb10559826243e4a093b0b908552c3b0215eb6e0c613662bf288d90b6b82ddc2c329089060e9006c2f1d88d9860082ecc1622c9590e98832c4156217570547858652eb21e770f2487bec2bf60cbb04dd87e5c4742155d130f65d66183a080552ac89ec4836609bb0b938205d55e21ebd0fba85dd411aa0c03065a8570c121e9d59049c85e1c13761d7b11d0820342a61)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99090f6a93f7361cb0bcd77527439617669d650f1282c943f920c5f0eeca5d9414de0bf96bb28593d30720a1905e282b35f249d76584e2ab5932ecbe6650b27a60e414320bc54db28597c139ac778cdb2c5bd418020bcd040292a4c13761e7b0ebd8251c2a62093175c2875243f82afa505a877596bff6eb04ceb2c5e2c3d9a8d64d6b2c2225ccca9aa4c6b2fa5941112d96504e2858658aca90250b8f715972112bb8934008ca7dad09d9658eeca6597cccadaa4f4b2fc594112a0a1963528553be2cbfe650aa782f151f0a09110402a58e440a64fcaff32f7994192a9f44ef32f9a959d499e65860087af43ffe0855062a87e7c147e1e3f4b32c586527e1e665fd52a869594caa8a5298d82f35f44a16f572d285e2d14c9ca65846faa29314cb9ba56e32a4994159ac6a4c932c2b3584ca7cd3294970996f066a51905e1b2315bc11dc65860082ecc3c4a0d25059287f24a636161905e682014952609bb04e2879ec3af609470498854c43da2afa505a8820843f82091f0fd2a469413de23a30ac285aec118e0b870593832ec2fcec6f0d7d2c7af4e39208bb05dd832ec2f761d8706938305d220aaaf10601824e42b861774cdd2c2ba43dca15e513d887ba41256477d0f2587f6c8e66464904a6b43e5518a531b04af82014952617350aee826ec154e17a7057a9621c3f19e5a58fa2822542b8aa8c5046f827bc123e178b0fd2a46943dca1ee923be91924183a591ac8d2c30756b8accf0d0d2c2ecc2f3a1f9d0b0c82f35284ac0a50b9e7ba973472cb24d752c22558d49cea5ef04826ec8da61727040b94a4dd189e6a59600a5e14f065c6a5854aa34256649faa58f6f82bfd5149daa584e2a6a97454a1f9f051fb58241622fa85196085fec19760d27438468a97c94a1edf057f833bc17f294a54e52d4a4c3d7609bb04038315c6582b4a5960082b348da594a5e252aa313c94bd3254b92b2293894b08951960be296100e09bb6c52c7aec102eaaf171086a2962c32a8c4e452c2ecd7e4a179d0fceb5c95fe4a80494a12b02963dce7f7955787fc96159a7f72df92e4e24112a0a9519608201c13760bcd25497dc969df61db11fb975c9617f20b6ecb92d4a4c11761ebb065d826ec3dce0c570566acc95964a2c016f0472c961766179d0fceae8e3664b1e953ce574c9617661e25069282c9411be1fc90eb9829bc17f2531b0b0c82f342f16091f0afcbe8942deab92543129646c13de15c57c92f3be5d609b925a324ba494bf121edaf492d192410460adb0f6d8792c16961eab0f35859ac3a7286256312827bc2b8a4a9304dd879ec3af60947058b854c482c60b9105a8a6c242e820998e312c31956b898625ed82b1623f44ba5790b2f6e8961766179d0fce828fc19fe16ff055f8588c8c920adb0b6d87b6c13b615db0f258552c1696174b0465820ac3fd60b2b0f7587d2c4f62c4254a12c2c44179a08055412710963dda091d0f3f87fc43fa6d5855d62a6863504bba390f738579c197609bb045dbc313204b0c1d040082d248c920adb0f6d8276c2bb61e4b05a585d2c1196082b050d8256c16561e5b0fa589ec5a78a0bf10ff8857c43b0217cd0ee4826c49df60ac1063288d141029d3c5840082d243b1209890460876043e428dc504328f9433b8b1ebd05d982e8c3f46dc00c6e2ed7145815f5c58588bea636b8b0b49232482b6c2db61edb0f258552c1696082b050d878ec3fd60b2b040a82294f4921dc8d8e2d19242db609db0aa585d2c3fd61eeb0602a1b137d8b080105a4aac152d8a17210544857c43b021dc9056088d132d8b080104c49d5e42f62320ac362c7fc43fa63320dd62c7ec5b98a098904158792c2b5617eb061983195ba12304b332478b162f0e08171c0fa0b16127217990fcc96d23b98b1fb104c4820ac3c9617eb0ee985af43f4a9c0505a2b7424114a08433b8a613168da6de0904dd85c9c102ee8c5d578a5823518b0b1149c4723168da609bb63427c3161802ff450f5e7431618021ebd05888de0413761ebb7fa2c5e1c2e4e081740f867d16100a0b1166f86bd16180208a305e682c44770209bb0f5d85e1c2e4efbc8e3a2c30043d7a1fff0ea087c64113209d705bb828bc195e16af0ad787ebc10820afd792282f0d148a87052324854bc15b61edb0f2582d2c10560b2b7d2287bb42d3a1f1d048e85e3c3e5e622b04b082f342c3208050b1c8761c170e17870423832ec2d7609bb0bdd85fec3f2e0a270ebd8579c114e2c010498854c54c8a1d750bea820343ca22ea1045e699162f1a15d11cc0822f3f48b9d09502287c54112a651b27fc8bc842c718a45866285f3be48bfc454382854bd448a1619761c689162f1e0bc505e6a8113f88b1eed482285e2d0e0a774f7084854bc2d3a091d0bc787cbda1f223ef1777b26143c761e4b067585f3d308b08010ff8bb4242f621fb10ec0830143e42f6f0c822f1d850e0ae258d022f7e142d2a084b0fc5a1c154e11df85d7c285864100aa584d7c2c5864100a9d84c7c2c303c100a8384dbc2c26ecb83623a0cbc2d934c18ade7858b8887d3b4f0b2d75660271e162a62093175c2875242a92cd4913137ae163df61dfb065d876ec117617e70f93aabc5f491e38593d8b2613470b1fff438285afb070b0b3352c27f6162f1e09115942776162be2209ecec2caa856b0a152f530482f0c103a9088dac2c228d4c11d585a54d93beb2b0b156b05a5877ab4b0bd18578c282c452d0a8cf0dcc2c20042d02f084ccc2c2004130287050407726162fda4a9b05c47c6163c5e8705328d74617430a1e2f4382bb213430ba6854b42b53c417661ecd31a996ef4f0d21fdd0bee827cc16ba0a0b3dde75a179f129088cb42c56550e0a1dded342c76d5b509c6858b938205d2c11fa858600aaa143d79da85860087af54432aa85842a83154fafa3cd2f942c5bd5cef1b2858b5ea32142cfa09af0a9f82ffc16666623438282f0d590a1ebef642e7425f611ac85c908826edc4318c858400a12142b021e190b1782ebcd8a68705049761217ae0ab0850aca878bdc962) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa1064cb11443f060cb505be875d418a60a630b2a8add3e56b1dad1777876743c7617670f25826ec3ad6abf9725a6f2d63ffe089566088201df9ca09bb0ff78205c97a2aaf1490885dbbc96b1fff0ebd8201d2092176f19a082535dff208bb05dd832ec2f760c1755788c8cba16b17b769ea642d62f1609c570849dd3d4ab227b17aac82584100ab489449a878142b8aae35699a8bbbc3c76153b0f2582d2c19d6173b042da611410de6573799a87c7c2a9a486af99ac7ffc2deaba04e99ac75bdf26a089f0fd2bf4d48be20cb2fe9ac20043c76093b0a9d8792c2a960b4b052d8c52c2ab61e1b0be685ec5dc120ac12df088393f26b1e63649a82acc2a760b4b061dbb8d3926b0c534eb8624d7c26a17ef2a248594cb0d60ab2f09acbbbc3c761e4b0675a61153c6a54490b77678d6b0d641c0f71ac798c7061ae35fc8caabc5eb898e35c1cc921abec6b08050588857e5746a1f8f34548bbbc161a486afd1ac7814efd5ba35fc8caabc5f5321f450ae28bbbc109e153b05a58216c161a6573511ac7ffc2e9a16f53bf57f0d7082209bf062f82afc3a6e1619484487b358069f4358fd88594c15661e3b049d82cec3c96154b0465833ac2bd61e2b054287a14131267e105f8b9bc3606bd0e5601a825343b9a9cd5045f700d63ddadfd50bafa104410bddfd58afca69c4101e1ddf062f854bc3d7e1d3779ea822242c32178b04e2b8424100aa559343b9dd3c4f62f5591600825849a21f3d59e9985e2da209d3d5860087ffc2c821e410f8887d5c146e09b705db831ddfdaa1eed7aea876d50821f5d5859b824742d3a0cb7066b85e2c138a2eef11f7a7865a1f21e3b059d8792c11960ceb0f15b8e142bf298450feb787563d9a8705059b82c45ff29fed5c382ad554166dded5cb6a854dc3fee1d3f0f9f8777d3cca169d7f2a8253b2dab9cd50e9887d5c3dee0d0f06478263c101ecad50b4ebf9542cedcad5ea2abf95545a9f2d585e685865423290890bf68783b45ab1677050cb8c25f9ab1ebb04dd8315d69499cd58bc59ab2d49aa0a290b478303dfcaa1e774a6ac5a741a22d454d26ac2ecddeaaf0d5057985bcc2f6e09bf054e8586558aa08055f2a7c35721aa1e2956aa82cdb21ab80d50b7f82afd81ab0a9d4672603570eaa96554eb2bb95416221dbef7aae3d54157efe55688263d57fcaa835563aa833fc2dfee7558ba785a7519c9c755fdaaa1d563ddad154fdaac7af41766965571aa877f42dfa17730667828641a220acd562aa1953c6ab9d656a2a834442d9d83558f1485edc14ee0cd70b4e8344530a9ad55854ead5539aab1fff0b57878fd4aa9b5558588b5153aaab16cd77fc8a6046465a5558bc5a8e14d596bc050fff87d3d52aa0d116f2a6a5563ffe1eed0b8e825fc64760a9ee8aaff95502aad1050b4e9a2a4c9e58155a6898f4cbfcab09c54cf46f9561896af44ef2ae8e143b6ace54f72ae3395a8aa1dbee72ac7ffc13fe1dff0fbfa61542d7d96558fff82d7c19be09df6d7261956199e9639040282ccd78aa8be1360d826ec2bf608670eb387a5dd1f21fcd04998307c8b6616c560246f15617860c012428a1015f791ac558fa2bd154178a0ccefa2ac7a7d204a99e8ea2ac2ecc3ffe98550679829dc3b1e1dff05e685865203198558fff85b35a0aa0825051b827dd9f2a1d5ee82ac7ffdff2a0c770ac787b7d9f2a15feffcac7ffdef2a0bb705478237c3dfecf95a219b14650dc9f7958bc5820142bf20c010fffb7a543d2209910ac8858a4136e17810620a2654112a0c95050aa4e55fe421630c9cac58c412f6157b0ebd82dec197616bb04dd876ec3d0e17e70fcb8289c2f0e17270ef3832f555e21f750bba87af52fc20b8d0f9a85f548d9615d90bc1858e3132b91954b0a826ec3af61630c8cac58c412f61d7b065d826ec2fcef1e54c0a77a563ffeaae57e8a85c3c3e1e0aaf05af858fc3bb286e504dd875ec100ec7150fffbaa543e9efc1963c27aa563ffe09c56608854c41262eb855b8aa9e148c920adb0b6d87b6c13b615db0f258552c1696174b0465820ac13d6095b0f1d876ac3fd60b2b0f758796c3e960c1d404a85f34153ec625060287ffc3ba2eff9111185dbc16521fa55f6291df3012b08010fffb8e15c1f20c05054fabc563fe21fd358e290df49ef1b71593d882cac16961edb2324a9e138e2b1fff0fa2822542b8a0bc50ff782a7c3e9ea315232487b6c16960b2b13d8830758c49a3158fffaafe5dbf2097efe8ac30052dca1d31065882ac42d620c290ebb85fdc3f0217c9630a8583d6c2a1f45044a83254142a0d153dfda90e48c920adb0f6d85714178a1e4b05a5833dc2dee1e770415878ec16561fb10b29830744f6209890459829156b89b6158b0c986cd2c2b17870b938205d89f1c6158b7a858641666e215064a8b0043f2e0c57065d826ec14f6097b0a98a196416a1e215da0a87d142d8a09c5067b879dd2e323d2304fd85aec2cf60cc72b8282d43682b8be574f285535b7ca89e567f283075d02a09bb040ba605755e2cde4f40ac2ecc3cf61d7b05238251c19ce23a12e49854c5d60a75cd040582d443eee1739043c92f442b320cf6e7f2c79dd2e3221c30afd857741376090f23d5875ec5ddeeb05243587ddbb7cb0bc50ae2879dc19ee0c1d3bf562f9617864649056d87b6c3c960b4b050d82cad1bca0bc50ae2879dc19ee16f713d89d6839bcb95e50f5e637963d7a89e57cf2826ed2bcb16270b938e07c3eea17830bea7e7963cf61d7b0a9887ce416a1e9e5b565afb9493e61e76c4f2ede15e3cb1ebd0bc385c9c102eaaf10bba87dd412720ad575786fb963c921efb0afd89304197609bb0fcb8579d2fc215dd2f5565b97b5caaea5610c83255098986e58f5db8b93f5cb3781632cb4313b5cb1ef7041785e7d19c9aae58fff85d5c186e1eb77942aba948866fd88f172c5c9c102e98e4e172c7ffc179a1d5efe72c201c180e09bb0edd8205c703eaaf1218e63397a1ca0abf587282b35964a1ee70af3832ec137608bb0bf385c9d31cbaaf1786287dd43e2a) (ReplayFast.packedGroup 6 0xad65048e940b3c79b08010b5e87ffd159a0919068c85c6415ae082f0b1782abc175e092f42e6b17343dda091d5d6685cbb8b9b9ca56a2a617362b9e15c564e6af8643dda091d70e685cbb939b0ae979828201416220bcd571a87b3bc39b0b4905e787fc43fa64f790bf587fac18361e4b0aa58232c10561e3b069585d6c131208b30ed8828b43b921edd06366eb37a2ea16530af58552c127615d3045962b363ffeff4d0eff87adc16be1e3f0b5f87765019a4649056d87b6c2bb61e4b05a58232c10560b2b0fa589ec5319a09616a2a87bb4100ad8cd0ae2bee33b19bdf0d67c666337119a8b050f7682c459ca988cd8fff87fbc2b8a08050588b5155be1a1eed48c660336183ad674ffa6c77653e99bf4d848ea8465a8a99f4d840082d25ec9a08910548830dc3c6e08770b0082c043a6e161905e6820141622fae50f7682474116e854d0f72a7535629a0adb0f2587aac3cd61e3b177791c7410461e053d9c675369e828e4d0beb87ec43a760b3b0ff885d2c119609cb0f15b15362dc27adcc2a6fc5349e828e4d0beb87ec416761ff10465878ac1311f14ddf26ac5368c92749d0e9d85d2c139616e11821ab8d42badbe4d856d8792c1596082b0b70923dc3b118e4d8ae291c73ec9b1ebd05d9a69343ffa0cf30edf85864179a0b11480c87bb5e1199a4d8b0ca5135a49a9e650f76b59d5204a0b1ee926f43943ddad67574c6a409415b609db0f2585d2c13d61eeb33f0bd134100ab44cfa26efc348381b44d8b8fb51361622cf8cca26c7e7c18be9655048e87bb412bed67574c682b6c2db61edb04ed8792c2a960b4b0ba5827ac3fd60b2b0f7589ec5df1a0c05048f87f4d24b1ef8ddf86b1894cfc1cf8dc6c6aae35aceae98d056d8276c3c96174b04f587badb719fb8d8ff7b1894153ddb8dc81299f857e1a16eed5c6c20042d7a1d950fca83404110215ef0fd88594c165a095b0aad8792c2a96092b0b65830ac4f625fc2c6c6c7ffc3c0a918d13d8834ac1656154b05a582d6c3db6e98d0b1f824755319e98da324b59d3531b08010b5e82e543f2a1fdf6f0c8347b231b08010b5e87ffded1a0b950fca858fc123a0bcd571a87f7c1a3ed5750b377da37acea0bc3232482b6c2db61edb04ed8576c3c96154b05a585d2c1196082b050d8256c3fb60b6b0ff582cac3dd61e5b0fa583015f11a091d7ae282f35204a086f044f8c8cc197608bb608687c7c3cc68f190509859957ae9f88d8fff82a7d8b6a176f58e287e942f9abec5040a7c23610ee098f0b6f82cfc2d9e178b04e2b59d5204a159edf86c7ec44d75df0d8fff82ba59e1a16190eff73c363ffeb70d0b0c87dfb6e1b1fff6a2a87bb58e1a161905af71c363ffebb0d0b0c85c3b761b1fff7586858643abdeb0d8fff858643d6e163f0fa785e2c153e08c54e8687fbdaceab5c50fd2b3045f14a176ece86ff3959821ed0def06940b41786169f060087af4179aae350fb787e95d21a0cbb045d85f9c90a282c50a9c7a43612f61d870a98824c42a720b910ba8832642b72379317da7043618021ebd47bc826edc589de0da7e68207c17861fb10b2982b3490a21539064c87c94969295850f42718363ffe08897106aa834154608ff7eba87bfb541b1fff7e06858dc3bee1d9f0b1f824fde9e9e20d8fff82bfc2ffefd750aff7f0363d7a0bb30fffbefd5bfea0ba30bd182bcc2de61db7064787d7c13fe0a190b4ea45d42f160acd0b7aa58e41666bff5060f85b1578aa800d0ebf857742e6ac8051f3a87e33001bfb550af6be8d37feb1e0545fa77fd63ffe85f56a2a87bb42d3a099d0b8e8757c16be097f0bc5aebd43c0abe756efa7efd617661fff0fb9821dc131e16df7a7a877fb17eb0bb30fffb77d415e616f304ff85a74159a9639747ca06a42bf5ddf58fffbf3950bead4550f7685a742e3a170f0eaf82d7c12fe178b6548a67d30beb0ab706878557d3ce9d9f58aa6a812333eb1fff6b7a82f0c8c9216db04ed8552c2e960b6b0ff587bac180a8af50fff82a7c3fa61fa504a2879641272178704dd875edaaa9d6f58fff8bbbc3c761e4b0b9db16d51c6a176edd7ac7ffc3fde16c50b2983065e5ea8af5e2da85dbbe5eb1fff054f87f4c11661e3b0a9d8792c16960adb0b9d8216c187646492001b71650732a234fa7af13d42d3acd7561bab5154187eb574e27ac5b3c2e9e164f04a78793c19ae1e774b3ab51542f161eed048ea89655eea1e050b6285864179af635232482b6c3c961e3b398e6bdd6109e15c5473a9a2a4179a08057b1aab8d4178646490fc785b6c13b62051062787e942a96174b0ff587bac180a09450f2c921441271a3758b888333b86eb1e29066bbf5d62d3ad454debac2d24102a0aa50ee487b75fc09cd758a9b87fdc3e7e8174dabac5bfd3ce9d5758fd287fc5bc321d5b05ad85d6c3c96154b0465820ac14360aeb060d82624102a717d4362745d62ca6557cc8baed865b809e1758b4eb5155f9aa6f9cc0bae79942d3a094edf3ac2a55f9cafc18cf3ac7ffc161ee7550fbf739d63ffee784c73ac2a55f9ca32c0db3ac7bb56aa9d67584e2aa9d32ceba675606a799d62e221e76d33ac2a753cc9c6758fff85afc3bbe09bf055f8303c3b7eb034d53ac2ccc2f16870570849dd3d9f6aa2750edfbf0d344eb1ebd723a87ff41622d455048e85dfda1f2a5591777bd5643c761e4b0675a61142b3de475f83aa7994123a083f687ca95645ddef5590f1d8792c19d69845058f7c1d7a1ca091d0b0c82f35216a095f687ca95645ddef5590f1d8792c19d69845048f73ed63ffe1dff05af878fd470abbb5056d8792c3c760cb30ee982a7b776b08050588b3955796aa3b5061d82d2c2a760ab3065985af418a63dded1dac30b54ab227b17aacab6d43ffef2b552da825fb5b6b0b490fff85714153e1fef0fd8bd0d5bb0a0988d2dae16d58b6bba996c52616d618021ebd0fff85dbc6682ccf104a687fbdf9ca81b504dd87aec2f0e08171c0faabc5058981b5860085af43af6093177fc822ec17760cbb0bdd8761c1a4e0c175578824e42a72))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050afcbf0333f3b1fff4bce85adc161e0caf061f828fdd13a1f7ecbcec7ffd473a09d705bb828bc3c5e16af0bd7ab875733a1ef904fc85e3c139e161905e28244594b2fd84d1cec30059b3a15410bfb8563d733a87050607b99d5a8a9cd9d8fffb66742bfe163f0f1fae6743e9eb31d0fffb39541a2216bedccec22250639d99d860085865c33a1e41049b831dd233a87054a6a82cdb233bd29d066b7867618021ebd0402b3a742b2a0855062a87e7c3e7e87054b3273a77d93ab69d7b4ec2cfdf539b69dcb4ea1c1418bd969dcd4e87d14142a0bc55d4ebea762bf2a61cdd4ec224d593a16cecd4ee1c141666ed1cd54ec5b5c3c6e0ab70edbbb2757309d29d8fffa0c74126e17f70f17830fc2c7e093f059f857e587d9ec9d8edaad553593b0c010fffb12743c821e2904db85edc14eee1d4d24ee1c14166dc49d8fff87765913a0a3f0fbf833fdd13b16ff50d2bf473913b0c010f5e87ffdbe3a0855062a87e7c3c7e1d3f0f9fa5a143b6a9664ef8efcc752e3a08df066f8277dabda870504fcb4c9418bd971de98e82a8c3d3e178b4382826fc16220bcd458e823bc13f290254fd662c763cf29dc4f98eef475663b1db551c274c770e0ab5550f5f876fc2bf2b1ecc18ec57e51a39fd1dc38282afb7a3b1fff672a82c442d7ded1d8edf85865f60aa584c68eeb8758a3aa51d055182edc151eb5ecd28ee147556d9c51d867fbd8730a3b0c014c8e855042d1ece1ccc8ee2475d23b178b04e2a40943d3d891d8fffa8474136e178b438282715c799a11d860085e2d0e0a09c50b11a7d34166e1e415aaa6b876135ec744e70ee1c156aaa0c0efb0ec7ffc2d6e0b0f0fbf85bfd4c3baa1d0687822bc187e0a3f047f82bfd0e0acb6cd50ec2005043a158104bb858bc3b5e87050497a535516da0b8ec10ec5af43b66abed04be8324c15261e930fdb87a3c2e7e087d720ea1c142b7de41d8eda85e2d77da1eed0b4e82474159e0b7f04e2822cc3c760b3b0f258232c2c96092b0bf5878acc45627b104b09e2742c32080563f6b5fb41786fa990677a1b14133dd7ed84cf87fc50d8a45c17b7871fb62b8a099f284e8287b77dbd4550eec85c4532ca0aced5f6c200587da0c810b40878dd0e0a1d370bc5a18b51759c3ed8b5eb57b42cfa088f046f854fd6bda08cf050ca1c15c2ea1ebedaf6e1c1516d9d5edd8f687bdc2f3e1f9f55b6aa7b4111287050bc58588c138a9a4cd4f6c593d0e0a0c5f0b4ea595363dbc1ed0edaa66150e0a0a2375b6707b610020b497576826041662173105fb878042e02080f55b6a9bb42cee169d6c1cb51534ddb1dd95d768792c15b64648dd76c2b2c1056b67562a67abb715da15950bc5a04b315dbc76d05e1b63b42bbed0e55e76822243bb2178b04e2bd93379db154f050c919242f160bc50b6d8552c16d609110402b766458021d3d0fcb8999c1976323304b7763b7d1da8b6d67167a3b73eda1d8b064a85a5458020c570b11826ed9c5a1ebb044482714a52698550f76b63333edbfb6d0f7685a74a86609c50bc58588d571a1619040285715a899c76dd5b6b6db42bbdfb6dea2a85865b6e1db6d8bc5b25b59c59eb6df5ccbcdb356dbb36d49b672db62f16fa6cc5b6c5e2d0c59f36d8bc5b4ab366db1e290f6bb42d326db178b0fffad5b43a620bf7068785c3c191e8705040782f3529aa9fad04e2859db6adb0c010fffa25b42a820a290bab875dc3e1e168f43828303d29aa1e7764b6c2715a559896d8f5e82ecc3ffee66d0efe82ff415e61eaf04ff858650e0a09bf05e6a7eb43e8a09c50b628333d46ea0c1f0402affd3ccdbba6d0457828fd0e0afa6dc316a98b374db1fff4c36a7eb43e8ae26d0b1782abd0e0a092f4a6a82714171de26dea368586598da1e377636874dd29aa09c5046b7b1b63b6aac613faf731b7e8da8705633a7d1b63b6a862d6716751b63ffe1dff0f1fa8e143b6a862d0fa782c44100adff4cc36c7ffc129af0194036a41b5470a15cd66aa87efb20db0bcd0ee6a1c15bdaa08bec036c7ffc155e870505e6824bb3f5b1fff63d6bceb412ee162f055787abd0e0a092f4a6aa18b4171dc7ad840087ffc19021e370f5b876dd0e0a862d5cc2a2eb729aa08d6f9d6f4eb417eed2ace9d6c200416921fff435687bb534e2e1094956b4ab42e6208b10f7b85c3c191e098f0b80afd342c32169d0f07859dc8af2752d1777b22b4bc8e1e3b04b08792c16361d5b0b9db7ab42dea0b0d0b5e87ffca4ba174d2c54874d3bd5b0a0f6cfa9497490d61fd50e9a8574c19c6088b0bbb82b742ff21dd16eb261ab63ffed2ad0f7b85c3c191e098f4382a4ab5a8aa0d11796a859dba55b0b33515664ab6166699855156c7ffd115a15950bfb85e7c187e163f049f82cfc2c32f8ad0eda87b35020a1eed050e908743c9e680150827e2b62bbe94d505e6afd343c9e9c590fef722b66576085ac456c7af417661fff4382a04b5da5a0ba30bd182bcc2de6168f04ff826fd6e5a0b11066782f14100ac60cdb96c2c442c320bcd0402accb43afe091d3a2885cd42bba1f8d5d1c8769ca1ae0cbb04bdbdbe3665b17ed687c9dd3dc212a5591777988ac3c761e4b0675a61143d3ded2d8fffad4b4181e16bf055fab8b36a5b1fff729687c3d8259e52de096b38b414520b116a2a87bb4123a774f70848243d4ab22eef3115b43e43c761e4b0675a61142dedc12dc316a38b3025b1fff0ffb878fc3a7e1ddf4316b35d35c5b862d7702738b61622f4f4c716c7ffc1622f4f50fa782f14100afc0cd316c5bfd0bea0abec316c7ffc111209c54a1682adc115e0a3f0fbf823fc2dfe0abf467287bb4123a1e7f5a169dd3c5ddee109687ca9565c70a1e3b0f25833ad308a0c9eda16c2f0d744a0c9eca16c5af43b661fff71e6879f42d4615a30adb8237c2a7e0bff0ade87ef43dfe1ebf7de68588d5aca1eed048e855fd6f9a27b10495b5f343c9615c50f1d8207cd63a169edbe6e9f35af9b1619040282c45da19a7cd8ae28207c813a169efde6cfb0d37121fdb061d8792c1696164b0495828acc916) (ReplayFast.packedGroup 4 0xb9dd856d85b6c3c96154b04f587fac2c3209c56172820157e9a0b110f2fa7b742b8aae350637a1b143c3d9edd8f7787ec4ece9aeddf36e87bb5a8aa1711052785fb5e4b21e5ef36ee42242d3a091d05278797c138ad2dd0ae282014179a0b11571a831bd25ba1e1ee96efb7c43ddd92dd9d73a1b13c5bbb85d0f76a73742dae1e2f0bd7857e55c399cdd8fffadd743e221e29049b826dc176e17b7063bb4f55493a169d048e8335c196e178b04e28588c8c920adb0b6d87b6c13b6f7250f258552c1696174b04f5876ac3fd60b2b0f7589ec42bf2ef8d0602a95743fadb75d8fffa15742eae17f70f8782a3c2b1ec55d0b4e824743cee090f0bc5827143bb215f955b69192415b616db0f6d8276dee4a1e4b0aa582d2c2e9609eb0ed587fac16561eeb13d8bbe34180a16f752aeebc541001c55dc3828303b0abbd95d067f857e5ec39d95d8fffa25743c7e1d3f0f9fbea7312bb1fff5e2eb85741126fa9d0aff785763ffeda5d0f7f877fc2c7e1fff598e85afd9cba0805732e739763ffe1f4505e287d3c2f1615f94a16799762f1615f90fffa18b43e9ece756ffa76977ed3aaa5d043bbea7354bb8a5d04efbea7314bbe25d4382857e54c3a8b6d0b67789762d3a87050f5f876fc2bf2eaecde2ec7af43ffe1dfd0551876dc127e17ff04ffb91742d3a845d7e1a79176199e15f9748eaadb308bb169d0511826fb70bb1ebd554ea7e7417fa17fd055185edc2d1e093f0bffae674199e870504df83444178a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbaf4382824bd4c3a1ef904fc85f9413ca1ecf5aaaa53541622806d0b0c87bb4123a0b8f571a85cbd759a3f1ef3eec2d243ffecbdd0e98827243eae15770b878323c131efa9ce5eec2d243b661fff716e820942c4a0837051b827dc185e1d9f05cf8557c3abe175f0faf82b7c2dbed5dd43828217babbb1db54a6a8293c2c32178b5cee919255db9) (ReplayFast.packedGroup 0 0x8010b5e87ffdcfba15810f0c824642e321ed70ebb87f3c105e162f045782abc3d5e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 127, 145, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 127 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h121, h127, h145, h155, h169, h182, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b72 b77 b84 b91 b96 b103
