import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 31339638464533)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642841255) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100948774286038799349235726)) (.fork (leaf 131405666967751) (.fork (leaf 122609573945487) (leaf 131405666967695)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 64327403610133) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134704738771093))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804250415303) (leaf 122609976631495)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913457) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300021)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 141303956283625) (leaf 141303956283609))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 154147487882384119948886206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))) (.fork (leaf 4276537) (.fork (leaf 4325689) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4555189) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4424145)) (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2309064248866691209409e0cc208c2e852c19860085ee43f723a409c0cc2da43eaa0984980cc7bf41931201986008780c1472163913f4c250477d3174315f4c311c148e0d5691f4c30042c5209530afe877e4154e16a70f538261c3b0e17870f438351c3f8e0a670f238789c198e169718b48250416622b689474c78fc3df60893049582c6c190937698ba189da63e8e3b6984c38295a56d317b106388a1a42ba20bd105b4834741712296985768218262d30c010b148254c2bfa1ed11e8885ec414e20c21065887cc41a3a0b690ad68e1a63eaa17e89434c58a42f6217450ae8828d416d137a984008580c14560c7b0ec085e4c13060b130ba98ac2413f617c305958276c119a17210f664daa6165609da9354c260c7553162b063d4aaa61256169a9954c31ec716122a98b018a0a43cc615630bb18260c18f6162b0b558346c15362b291394c201476532e311d644aca6746208010f018eb247b920c050bac8314c113e1fb905dc85d0c3ebe1639049c82fbc18be0cc50b8287c143dca089304928330411a128298f018d3c45a120bef06628ed2475920c050efc85e8c479327811ee4c30042c520a570f2b8355c130e1787052387d1c138e0c2706238fd2275930c010b1482a9c3d4e09a704c385e1c108e1e870fe38331c178e3f4984a0820a418520bc119784ed26180216030f0185d6456120b1304498e2245f123f890ba1834e412720941062f87a1c130e09c70614833c466c20c7b0b1582a6c124a0c530f728a244113d3f898fdc8dc425f130c010b018780c7512174305918260c18f6162b0b558346c2e0a08d106a0825043d0e0987177089a26154e08049d44c30043c060d390b1182504100a34898f4389226130e0aa69c44c300414ae0d5704c38291c138e0c4706148208412812b098f8285d4c46130b1b049587bea5a130c010f018c4446be22bf1051c858e4187209410ba18317c3d0e098704e3820a41852088906788a02459e138098f6185bca50130cb9063c87d7c3dca0a651af087a6c2c560a9a95f8c780c180a1df90bd188bc42e8535f18600858a414ae1e5706ab8261c2f0e0a470fa38271c184e0c4712084cbc610123fe09178c780c144637e09678c278c100934f18b148780c5c622071183882314198a089f05f785ee416621df9040285ec42c7215d10b428b1c4130e09c7041482e2416d2082706138761c2f0e16670f2b835143b4617429638c58a43f8e0a671c38c2da4146a1e449838cbc4477612071866385e1c3b8e37b18624820a24f63162b0f4d4eec618e217b104288a2c443622ee104024d6c62ea625b185898cd8273630c29052b8c6c6130e09c690d8c30042c061e0305d085ee414f20829044f8271c130e0a570ba187d0c7163179304c14a2c618f6162b068d8564c12a615fd0f368e8c418a61df9044f85d642e0a0bef05e885a141a3a0d45064b8261c14cd2e3185538c3044c6309870fe34e8c62f7237109518c30043c0608c506628227c17de311119e882504188e0a4706ab8a5446fa30c050402858e457a31fb90ba14cf462c5217b90598820142f6229510ae88295c3cae09870bc38271c184e26d184148eb4617120b689568cc2442c0532d18f688274417de1e3f06628c70249a30c010fa38331c7d0209870bc387a1c14ae1dc70f538a54410520c290402820841742094092a8c2a9c3bf13951853c85d0a52a31e030bf18578c2e853e518400831ec12f6162b04558346c2db60cfb0b7d87cac3d9a17530ec0857042fea0c0d0b6085c141925379184008580c3d9a16cd1cc882a8c3b020c0d04c14d6462c3a3b8092c8c28b419d939918b01828ac3e56162b045585b6c2df6097b0b6685d4c154609c304c14f2462c061ecd0b6687fd471230aa304c14a24617721f5e9848c5d4c17260d1304c14bc461662371186298227a4e2317b904024ec46130e1e869588c580c12c60b6304c14f4462c521ed10b1085ec4101229118f9882da262230c010b1482a9c3d4e09a704c385e1c108e1e870fe38331c178e30c11208c20a418520941040487b447fc30b69058c85ec26fc32ee106028db042d4e1ed10f048761c3c8e16209af0c5d6418720925062f4a7861452160b045e832f410052ee18b148780c112a1d8f043787f7c1a7e0cbf04f182f8c2e860a570f2b8261c2f0e09c706138dd8610520c290fc48ad8614120b6899b0c2e4c1305236185148582c19160a8b0ed44958614521d7f051f876a262c30c011630830a43b8e0bc70bc38211c198e0a17053887f0410592c61860082f0418420a711910820b260c30c010b148780c2bfa082904e38771c178e17c704c385e1c108e0a470f438765c10ae0a5706638269c17ae09410602820142f820d39053885ec42e860c63053183374181608990b76820ac13f92f218b14829c418e21dd1069882da266430c011710820a43b8e0bc70bc38211c198e0a170638876843f992e218600826842f420c710fe68c886198e1787060b4f0863c061de30f7185d0a48430c010fa38271c18e209a104144ff063d0e0b8704c385e1c3e8e09c7061388f0610520c290b14829c418e215e9058c82da263831fed044985d4a7d83091d0f86820b26d830c010f018e504130e1e870fe38295c128230c106028e30617c609e30ba14c306180216290f538269c2f0e0847066382f1c10520c2904d082e242f6215e905b44e506180209c70553820a4180a1df904f182e847483244104a04a906109208790414877e458830bc71a20c211c134d24418f0187a1c188e0987052382a9c1aae3781860289e0617c617429dc0c30042c520c71053885cc4116209d10ee88e60612820b6905c3886062f0e0c269f40c780c3e8e0cc704c385e1c14ae1ea70602877e42f4617e30ba149206180216290ec882e442f6120818ed4834ac5e030b2b05b54dc0614520bef0b0f876a256031e030bd28569418460a250ba18759c108e09569480c780c3d0e1f8706238261c108e0a4705b38759c1aae0a250ba18308c3b4934018400828a41456156b0ec0876fc3b51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4506628247c791b1f550ec24b2362c52370d05b48f834184a0a73060587ed419c92f0d8b3a8282a6e1b083519868309414e60ce49986c30042c523e0d05b4820d4521a17c118864a436151a2a0c9886c5f141809210d8fdd8300a7c1b16d105468a83415661fb505054a8362c420a73067285a9410152c0d86238d036148e0d571e104e0361452160b064a82a542d2a1e950b3b8763c2f5e086f0bef87f7c2e7e08bf065f8222c5d6a26750f318abd243eb0d4104a04fbd614561d80977ac20a410c209c704c38351a55eb0c010b1485f1449a22951052b8795c7b9209870bc382e04138e242106138a8c41052091d178882e243c7e17b105b4821442ba2323494bac782c6ff20a0b060582ccc3f661e4a933acaad44e513a7584148a9d6138e17c704c38291c2fae0bd71bb2491d612f608ab0f954a1d62f0e3075841b8dfe240eb1e0306238eed4148e0d570ba14eed63c161e8705c38e394130e17870fd987b5c106e1e4b05998282a436b263105b44fad63ec60982975ac32e4756936b5861489ad63c1209409d5acef54556b15c51b884cad6138e17c704c38291c2fae0bd71bfc829cc181530b58b14820a418521789040482da24e6b1f8905b44ecd62c5616fa959ac7a6c1336162b049585bec14f62ad0929ac271c2b8e09870ec387f1c3c8e3d10971ac29242c7a0828931ac5bec746b162b151ac31ec66c13235941a82fba446b091d1e1ac2f4414e12c358f0e8d0d619620c70921ac25843ec21d80941ac224c643231c0901ac5824185216210ae38761c3c8d3bd59b0a87f8c7c2a2755196a8317c5daa0c051b92830bc2bca1f5f05dc8dc425dab17591a6a8261c3e8e17ed114a4cb562fca1ee50617891943ebd34d58f438e79471ab0c01069c824e412820c5f043c87b943ebd27558f018fe24572a17591d2a87d1c198e09870bc38295c2fae15d70ba18dfe412460a3d0505499562c561dba9d2ac5fb4746221a5100c830bc17de09991584826d411261e5b0f1f824ac123a0b1b0538821442e092b959f4083014488217ed17928b454185e091d04cc878fc136a165b0aad8da562c56172b063d857ec55a1329593d88596a452b1e03061c824e417de2b090449878fc7f12091d0ba18afa45a293715849c878e4762b1743158ac29e4128133158aad85d4c2e5615fa968ac300418e20a710ad0825043da2361905f74f856180232150b144d856180216290f3189794642b08c506628227c17de17b90fdc880647d020c05055385a9c130e1d870f4387f1c3f4e09410f6885ec43e620c451c0c4979650ca37109cf2c30043c06276506178bc942e7a24651d32830143ebe0a79063187b9418be1e3904a08e3963d0e0b8704c385e1c3dae08371bb2cdfe41815276586008780c2bca17e50faf8317c10f20c790ba18295c1aae0987052382a9c188e0c050f1c8250274cb0c010f018869444cb174305d08295c68cb31b104144919610f20c7910d24a1962c060bb90bdc87ee43ebe21a50617826642bca09b50b2d858ac3d360c7b0ffd8599456221f23148c4869618021e03179285cf4180a3dc90ba1834e4124609410f4382e1c130e17870f6b820dc414b37f905054fc963da209849792c5cf4765137258b1e8eca24e4b0c7b0b918260a564b0a3f040e8b864185e09990eee8bde4644a37109492ccaa42c053125858985d4c561216fb0eec858ac6f513a258ab08a89611c21d809912cafe44e0a273914124b096130e17870beb8779c4d09282584008580c3c060bef18a2877e4100a17590b118ac24162608931262826d42cb61e5b04ad858ac12560b2b063d87aac163609db04c185c14154608d105a085b04199924c586008780c2fca0c5f0f1c8278c2e8616570f2b8355c3b0e178705238599c174e0c470f02825041662208498a2c30042c5209530afe82a9c3d4e09870bc387a1c3f8e1da7053385f5c198e1de70b4b87814410a2f11065887cc41726094105b4835046c320a71068e824b4750a09b50af285f943ebe0c5f0fea82d544d0b37f90bba4ea162c06165b0f2d858ac12560c7b0f5582c6c130608d1058983212410b159306a24fc162bf609b51b82c5cac2ab527058b148580c3cc615630bb18201413060aa70f53831ec130e17870b1587f1c3b4e17d70ef38596c136a15e50bf287d7c18be1fd51bfc85dd41aaa0b550f028ffe616d21f3116384dfe63c160c2b04158792a57f30801065c82ee43ebe15e504da8596c3cb6095b0b15824ac16560a2b0f4d82c6c3cd609db053285a243b0208e10ae487b04198209c10b8287b3442b20bee97bcc780c118a0cc5044f82fbc4e7217b90fdc8806458321ed1133c87d1c198e09870bc38295c3d4e3780933cc58a43c0609530afe85ec414e20cb10f9883114657209870fe38785c14ae0b690f1685d0c3eaa09850fd38219c18ce1d870bc38291c2d4e0a9704a385c5c180a0d1d04118288c2c421de90b364cae62c521e03055385e9c180a158504c28208c3eaa174305b4886043cad37398f36834724e7337d9169c877e4100a163904f18a3625a730c010b148254c2bfa0aa70f538261c2f0e1e8706a387f1c14ce0cc70b4b82504166217b106388a1a417a215d1068e82da415da164904304df662c5209530afe828e43da21df9055385a9c3d4e09870ec385e1c3f8e1e470fd38331c2d2e17b10538832c43e620d1d05b487d542f0a1dad06848588251b31e030ba189da45eb13f5984c387d1a5eb316290f0185d0c403216570f2b82cc43b0e17870bd88599c184e15d10b428e1c242b3080106008580c12a615fd0f318558c2ec608e304c1831ec14f6097b0b15824ac1156166b0edd8266c100e1f2b0501876f452320805055385a9c3d4e09870ec385e1c3d0e0d470fe38299c3c4e0cc70b4b8dc6412821e210598876042f620c7114348238417a209c9068e8222452d137198400858a41a821ed10ec085ec42ac21f310ae482da419e23868948cc32e417721f5f1f0cc26cc2cc92e19861e88aa26c33085104e88a3a465a12a198b7d85d4a6433) (ReplayFast.packedGroup 6 0x3be384e08343257c70d19055085e3247c708010b018558c2ec60983063d825ec2c5608ab04d587cac136215b105a08ab8e3cc21d809971c580c2c160b930fc98354c1306168b0561821f4135920e384008582c195609ab041d856c42bc2172110b18200c10fa172d0b45833b41a0e092b049d4858e145216030b05823f43ada1da905b587dac165608ab0b3d87c1c1306168b0561821f4195920638b8985a2a7f4709070583858ac165609ab069588ff42b6123a38b2a87c127b470a290ed48db0c3caa212305014a68e10020a290b018582c1456156b0eed878ec120e23fd0ec0828b45b861721067687bec13f61f7d047e824ac16560b931b6185a2c3b520c87055d8260c14061e55048982b2c186617d30bee4848e2c060d530565875cc198616e29d11c200414520a310b188d6f27847160b0fc9823b42d160a7d04014a08e2f720d4504028ff0e49120a6697e1c3014156608b893e1c26ac2f56162b04558241c3bf62dc38b018582c2ea60b930fc98a80a63870a290501833a42b912ec385a282e7a6d870a290b05855ac120e32c397ee876a24587089111218bdf2598708350bba4d30e4e6a08289261c5c34105938c38600858a43fce0a1704c38211c3d0e1fc705e389b44128133438515834ac3e56162b0595822ac2df60b0704bd8f1b24287080105158241c3b023c6d04908f00a54870a171921c211c178d224396218b20a788709dd15814b10e4fba1fc704c387f9c5f7928439a4e834aa608709dd125e8280c2f7a378392018300a4f0716030b0582054427a162b0ff58596c2df61ef90b7c85d4c2b8616a30f8982c14130609b50b3d82f2c61f932838ff388a0e762209409e41c27746bf92c8384e885f145f7a3883860087f9c182e09870bc387a1c3f8e0cc717908250256070a290b05892f414060c030bde8940e11fa1f7d1481c76a42d161f6b045587c1a5c07243504004d80e5e02167a9301c5e4c10a62a0384c18244c2d152203843282092780709b10efd822ac2f55240385148582c2ad60907185e876a27ffb08010b3082d843b0127fd858b8761c102d2bfd9d688250267fb263113ee48ff610021d610530876026bfb0a290b05828ac1a56162b0595876ec16d60b07125e8280c180632fd945e876a245fb1d991e7ec5e6416d12cfd8600820a4185217a1135a4a3f6179609b4987ec2cac160e168a9fbec772c2d152f7d9e3e8df726efb0c49062685d7276fb1d870ae34adf63f4e337d8ec385a9a46fb1dbb0b15831ec6c9a21bc92bec272472fb0b2b0f354a5f63d4e080498bec5cf410b23e7d99908bb725cfb1dbb0fdd899f62c56172b063d8241c2bf63c6c9e3ec345c162e09870ec387f1c118e27dd0be2829c27f7b16310ad84bef63fc637bd8b86824f410593bbd860083014100a1e39043c825025b7b0a0906144d6f63b520c510ec04e6f618020d11040882502437b16030bdd87eec1656172b060d857ec2df21ef90ba985a8c2b860982925ec27743f7a0a02945ec5ef4617b0cfd0b45482f62f56253c9f9ec200414520c7b0b3d825ec2c560b2b0455826ac16d61f2b129ec56c43b620a510f288e632427b08010b01828ac18f609071e36827ec16560c1b0f7c85be411b20cd90ec0826e41305303d84ee8280a407b1da91feec2bc42b912fdd853e85a2a6fbb170d053649f762c520b990fcc82da267bb0c010fa38231c130e1d870f4382c5c1282088d04e8829b27dbb176905b44bb7618023fc118b08250275bb0c0104148271c2b8e1dc705e385f1c130e1d870bc38211c148e1e8705a387f1c1a4e08a704b38339c3c8e1767058b8265c3f2e0cc704d38285c17ae094106a08de7468ba0bed0ff68207415fe177f0446820b268bb1e091cd68ee742efd285d860082f0410420b85063a856126f3b1f4506628d672773b17c516ce4ae766d5216cc99cec5d4c16261f13134e4b676493a3b1c9acec247c4b3b0a3906024e6762eb20c0494cec7e4c2d15319d99b08580a433b1f2b05c9822ac12f60982934ec580c2c161793042988a761306168b0b3d8d27616560b06924ec2014180a1e390eaf87b942bbe0bb910664dc762e9a0cac938ec21f414053b1d86008580c180a17590be0828843c720a390eaf8247c3f2a29ed0ab185d8c13060c7b0b3d858ac16560d1b0b2d876ec16d61e1b05838d7b4136a37ed0f82821142c0937ed8b058224c3e260aff0b45859b42f961dbd04014d7b6145216990f4c876a253db0a29127685a643d321da91b76c55ac16d61f6b0b1582cac115616fb0b3d87c1c78d924ed8b05881b42c56156b050d87c6c18f609071e3687bec2bf6092b0b9582c6c2d36155b04da885b43e260bcb0b45485b614522b090542858143daa1dd50412876a444db1f6904924f1b62c06160b0ba982c4c3e26286d84c18764c2d15206d8b018582c2cb616fb04da85d4c17960b130f8985a2c160e0b2b0b3d8cd82735b2c8d05128577c449a1d5f0f7282a342f9a22ad04164aab6136a092b0f2d48ab63f1a091d057f8bcb43e8a08c5066282e7c123e0a39129a4bcb61452222d0b4c87a64196a1da90ab585dac2c56172b068d8246c621a0a390be2820142eb2091f0abc8224c3f0a16050f82488b610020a290b148ad347e9a16210bac85f142f621fd1051c82014123e15790fca8224c3f0a1f3105b485da4559a162b0515855ac15d61d810ed48275411fa1e89068c4ab3614520d1b0b2d87c14136a160504ea8246c3b52172b0bb54833618a60b9e9fa6c58a42bfa16d105d88ae3416d12b4d860082ed45a9a17c11d264b5362c5217b10f8c85ac42c8a080498a6c200c429b08fd0ed44f9362fba0a029726c58142e09364d8b018758c7d693a4d860287fe4138a15789126c30042c523d8d0fe085f042f9a082d0ad2856d417d20b690afe8247417622b8d85be832643cba1f9c9ec6c2a345b1b1e390b104d6361366096492c6c24ac1875398d8ed4820c43b01318d932a831ea431b1dbb1b4a87eea5d1b0b550bf44da36165616069346c257418b93a8d859585eea551b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec904e4833c42e8217e904f0824343c4e0b210fe18761c2aca17590b5385b7c17721df89c43c30043cc61715174d8e5ac10e616a71c728761c12821e27068485fa27a0f08010514858a418061dbb0bdd858ac16560c5305c9855ac15d608db0eed878ec3cd61e9f0516833b43e620b690bb487d543b52097d1efd824bc2f1a0c890b90834641a6a09c89efdc7c5414120c2912fdc5fa42b8e1d870f134c7ee13321eb51af6824bc2ad60b6b0fb5858ac165608ab0b7d859ec3e0e2dc30f318314c3d3e1f1505988eca472d5377b8565824d457c53b7b8fbe85a2a56f70a290b148582c18a61f930f4f85a2c3e6209070f8382da42c5608ab0bb4876ec3ed62a7b8ed48c9ee11fa0c02913dc58a417a215d1067f824fc16d1387b93ee888d250f727dd1ac84c1ee18021fc706138261c2f0e0aa705c38f0aa5777160304898e46c2ea53dbb8b0585bec6d76162b043e8241c2d1531bb9af68300a43771dcb06014faee1a2630ba975dc2094124936bb8b7d857ec2c56172b0ab587eec6bda0a02965dc31f4480534bb85ba89f742fe628bb95e587f1a617717630ba9482ee6e76083d12954bcee3c920ce49b9dcd4ec107a311a9d9dc58ac2cd52b3b932a8300a66770c030501823f453952d3b8ae882da26a770c010b148780c3c161ebd0ade8592c2b16265b055385a9c3d4e09a7194d8261c3b0e1787042387a1c3b4e0a670f8b8791c3f4e16970eeb825043da20a39043885ec416ea17b5053a82614120a3b5b1ccd8c56c70b61e230bf98564c2cba1dec996dc20042c0616fb04fd858ac16560a2b063d8276c3b0209830ab08558c171a16cc9dadc780c15261dad174d858843f7217450fd18302c3b3a17f298adc254c2bfa399b068e828f470b5265b9cb58314c3b3d2a5b860087d1c198e09870bc387a1c3d4e3c2a9c2dc30043c0615830b1c89104180a09410f538269c65361ed10bc38211c3c460cc70eeb88f2a733709530b538ca6c3b0e0cd70f494ba6e3c0620190ba18301455372489052b4ca6e18020aa70b5387a9c130e1d870bc387a1c3f4e0cc704a087b4414722fca938dc76ec3ada0802958dc580c2c161f9305c985a2c539609831c8dc330c1595291b8ec98260a62370c010b148780c3c1609530afe8bdac12821e870ac38261c3b0e1f47055387f9c192e1ed705cb8315c180a0805100c8318c14c638e506058202c10d2178b05ba85ec418e20bd11c758dce27dd70a9b04524bbae120e36eb842985a2a4dd716030edd82eec2c56092b063d830ec13060d130f564e3ae2bfa1e1d0be6827f43d3a0b5c97b5c58a43c161ed1051c830142d4e216b0ec382654172a1fa704c24e5ae180a08050fdc8806242d70c01055387a9c130e17870f4387f1c198e3d2a9135cac4416c60c7b0b1582d6c10761dbb06568280c3dba0d0c97d5c2e1c188e17870523892aa5757158705ae8761c172d3dab8f5689634177535ab8448826fa4b570c0105f0822442c22163f05bf823fc3eee09411d55c7a1c170e0c4704c385e1c148e1ed71255c20dc1aae28ab8f018782c71ca37f9043985ecc141617431595c2ccc3c95332b85058211c3bad3d2b84a089f743da217b09295c30043c061e0b0f698274c163e080b0f6b8775c130e08470f438269c7857259d04a04b0ae130e1787055382e1c3cae0c051015c25041a72174297e5c5e1414ea17b093e5c22442c9d3bcb852b85d0a579709870f6b4cf2e4fba17b091e5c5ec416ea0a0a96e5c27143b8a1dee92e5c22442e22092e94e5c28a42c16087d063e8a40a5d9717b904a04db2e1a1a1f1d05654eb2e10020c0105148580c2c160c5305c987e4c1aa608ed0bb682e7c100609c5043e831f42d160907058387c1c2c560b2b0455820ec1a56167b0fb58260c3b520ac3049885c542d5a1d8104288350416a20891048f8e62c504609409425c580c2ac6176304c1831ec2c561dbb0fc98354c72a5338b9d4582bfa4717080105188e88c3b0217610ed84e62e3d0e158704c38761c2f4e16670ec2856d416893a8b8b018314c17261f93047682e7c138a2f0b0edd858ac18f609830bb18d6ca5e17080306018d6cc145216030b0585d8c11c61ddd04c187cbc18f60a7b0b3d879ec2e2a162b049582cac2e56165b0bf58266c100e0b6b05838326c1366168b1e118332c3b5209310b0c820642b7209b50b888ff8c2bbe1ee50fe2875924be70a290b148580c2c161eb10be28e6cc15fe35b30ab185d8c13060c7b053d859ec2e2a162b049582cac1a361dbb0443824ec16d61e1b0bed82c1c145a0c530fc98354c173e16050b4588ecc11fa1da90bb4829f43caa0a03056582b743bba0bd30f9785c4410b23b290602820142eb217b90f828eb74123e1f8905e882da44c62281291d9c300c1a9a0cec96d9c7d2c2d1535b38bbf82474458539b39e19876ec1776162b049582fac3e361e9b063d87fec120e1eab061d8321c562217151c59c20042c06160b062982e4c3f260d53197182e7c1306168b0bb18330c10fa0acb0bbf87cd4126a1e550b2a8315411221f510fe28ff8c140215df0adc8f86278670a290b058314c17261f9306a982e7c72a6177f1a298224471a6087d05de831f42d160907068382c1c3e0e162b049582cac1156083b045d85bac2cf61f6b10b18ac443b520c030b8a8ff8c5a2615de9c69c582c100608fd0eb687ab410760c3b051d858ac1256172b0ab58241c2ef616871ed185a2a72a716030b0585d8c13060c7b0b3d858ac1656083b058385a2c10fa3c5385018b14e2e9a39129a29c28a42c16177f04488a64c18f6167b0b1582cac10760b7b044382c1c2d16087d04018280c42c60ae910914a64e145216030b058ac4413060ac3066185c547fc615df1889858ac107608bb1c89821f4177a0c7d0b458858c1a0e1f070601824ac115616eb0fb5876a45a2709d5068c82a242fb939138401875b41959311385148582c2ad609070b45821f4100608fd0eb6876a4195a0ae9051d82b2c2e5616869409c5e9c3dae2f0d0ec24ff8e17721fd504028ff0c1289) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98305618330c7abe162b04d5820ec6f5e087d063e8a72c2d16163104d88fe8c2ca220e2946fc31ec2cf6162b059582dac160e3e9f1ad788eba56bf1f1d06864cd7e2e86235f9bfc8edba7abf160b04838c44c2d16087d1c694a57e18a6099e98afc7b441281215f848e8c5f27cbf25ef111a4b97e79062e0311be4997e18021e031f60820b43f9a17430446829341281245f861c85e1270bf1fb9043982134100a0b5d05538de7e130e1d9693cfc21cc2e853b9f842685d0a573f15e70bba4ce7e3c061e0b0ff38285c130e0847052b85f5c3bae2e9f0ba14fa7e753e0a28974fc792c6ff20bb306054ea7e2c623c230ed44ca7e3c061743174d8fdbc14ad349f91c588f8a493f16290f0585654172a25ef105d85ee4100a3fc30f224ec7e2ec6156304c14cc7e3b0e0b16918fc21642f613d1f86008782c3d0e1d970beb825043c960c4d0b2485ecc19b9361f85728d61c154d3a1f8fbe8e07a543f1e0b052b8795c130e17870f6b820dc7bdd381f86018280c11fa36c2900fc3004181638e50eeb8211c134e0c050402828e456293def9bfc8792c2f660c0a92f7c331c56de2a5b0bc3829e452f93eef8f0187f1c184e307b04c385e1c154e1e570602820142c7239509277ce88c3b6138ef8b998792a51df0bd119e54c3be3f8e307b1fb7c261c2f7226889bb7c282c4edf08b30ba14edbe10e60c0a95b7c780c3e8e0cc704c385e1c14ae1ea71cb7cbbdc2e85296f8f0582014154e0987053385f5c2e8a16350f254a9be2c5209530afe87cc416620b69152d8e5ac2ba20a710f53834742f0e16969bd7c580c4e360cad05c982b0c130523af8b058200c5b5f087d14ce4d6be1356083b04d88254417260d5310b14fabe130e08470beb8775c6ec93aaf8b7d857ec2c56172b0fdd8a68a595f08010b01827a4135a089d0ee18ef8a415f09530afe87d1c192e272f868e829c2765f0bd30ff94acbe18061f7d047e8cf1a7a5f27dd0bd8820f463f632a71c4789a3c705e162b0b7d8de3c505e162915888b70c118a1e9f0f9882da43eaa39a69c17ccc9c2c51282f8514858a42c06160b0f058de3c18a61f9305c987a7c2d1609830f9882cc41296091305b485da43eaa1da90ab5875ac2ed6162b049585cac2cd60b5b0abd8221c13360cdb049d8201c3fb60a2d10a78b70c3cc617151cb582a9c3d4e09870bc385f5c3bce1e4b1bfc858d42ee9214f84008582c166a0ab505a98ce3c3b7a17bd0efe82d2c2e2a0ced1efd824bc2f1a09b3050085c8415422ce69bc7c58a43e0e08ab0fb588a3a671f08b5056585c5417a60a330f2f825f416120c390bf485e94124e17870fb349a3e2c52167b059582dac451f25610bb482da4691f1f311247c314c3d3d388f8514858a42c161fe90f14823f416d21f5515bb8ebdc13ba092f0f8a8a43c6a1f167b059582c1c5339290f84008580c3c06160b062987e4c17261e9f0b458260c16620d070b8387d0c7b92092b0b9585d0c2dd60cdb049d87f6c10e60a2d067685e3415420d190b6a827542dbe0a490f3c820a415ca3ef79ac38271a5def163906024dbde2c1626f784838a67275ef097d1efd824bc61ee38f70b15831ec120e2b669c7bc7aec3b763b76987bc7bec2bf6092b0b95826ec3f763b778b3e8200a56ef16030b058242c496e16fb0f7d827ec2bf6162b049582cac2e560aeb046d8776c3c760c7b0bad875ec3cd61fbb05168b15c10060ced0ede82d2c3e960c5305c987a7c13060b310fa1820047bf6092f0bc68e21c140217210550824341a321fc3069a827542eb20ac90b6f833c43c2a17e905dc89d9a496f080106008582c734e2cd7063d829ec2cf61e7b0b15824ac1656172b0fd5859ac15361dbb0b758336c127617db064d8200c145a1dbd0bde82d2c19961f4b06768314c17263dfb0f4f824bc1662178d050085c8415420d19069a82cd413aa0ac90ba985b7c104a0cf10ff88798c3c2a0a730bf48349471ca09270bac825042f0e1e8d04a38588259af08010b018582c58ae399704be8241c1a0e17070b15824ac2e561dbb0b758336c12761fdb0401828b43e960ced062982e4c3d3e09830bc682cc43e860aa11c4383464166a1752962bc20042c0617bd0401876ec1776162b049582e4c15d608db0eed878ec190e098305168244c1866377b06764e65e2c16097d1efd824bc44ce080305a587d2c56ce162b0b3582d6c2af61603062982e4c3d3e0983059887d0c710e2dc3059a82ad42e2a2417188b834642dd609eb049585cac17b60d3b12c84c45e11120a890b6f87f5417720a7305728339c15ce09870ec38579c3fae2684920bc2004180231e7044482a841512178d0b6f8336c3faa0bb9053982b9412560ae70f158761c3b02158710fa4c79e10020d190f7582cac2b360adb060385e3413660a010b908b39e2d421565048682b242dbe1fc3067882ee42eb217e913b3c77e466fa1e2695b3c580c15d608db0eed878ec145a0ced062982e4c3d3e09830bc682cc43e860c891c4383464166a2dc29133c580c3b76162b062982e4c15d608db0eed878ec3d3e09830516833b416621f43048985e34710e1753064482cd41a3139a785ee824bc1412097d0bf48789c3b0e15c7058a830a2554f380906494ca9e1452160b04b98f41c3efa08fd19e38949c544e2727050185ef43f7a29029393c58a43b76162b1993c314c2ad61e9f12b087cc47db925278b05831ec2cf6162b0595876ec16d60b0705018bf744ac12a2795bd8580c604e0b9304c18244c2c0609830fa18b71a604f09070f83858ac11561dbb0fb58280c14fa256099e3c5bec6d763dc78b158db0a5b8f0c530400828a42c52160b0f4f87cc416620b690bb487d5412fa1da91efd855ac3ad60b6b0497858ac12560b2b0655859ac15360b5b0edd855ec14d617eb04cd8201c1a56089b0501826cc16960ccb1c438b70c158a0b35055a85c544b0e08891823876042b721d890b3287f1413e20bd904524c11e10020d210b44857242dbe0cf10fea82ee414e617e905728589c6b0f098706734961e1002) (ReplayFast.packedGroup 6 0x7f5184b297d4618a617d4b7a8c28a43cde2caf0ff187da44b5609251f77856bc1a6627dd061c8f10c180a31110ae7575462bba1edd26a8c34347225755185148582c892215dd05ee87b743cde15cf064882c54ef221f930b458241c2c560a9b05ad820ec2df60d0d18e08314c155e2dcb0f579fe4411fa1dfd0eb6876a4155a0851057487da4124a08590ad7893442f623b29061c82cc4621a3dc914a85fe4610067b91063e906443b5d77918b0587dac11561f0714ce5ee46120e0d070b15824ac2df60cdb049d8c7042ea6178d0ac98314c5b960b2d0f57833b417721fd50fe885d1410b20a6718d88b8d283230a290b0587e4c2d160907068387c1c2c56092b045585bec13360cdb049d87dac2ea6178d0ed4823f413aa0803053282cb410320ceca248c5c543f26160b0b458241c1a0e1f070b15824ac11561fab054d87e6c2cb60b5b041d85bec17f60a6b0b758266c14b6093b040387dac638217530ac98314c155e1eaf16e59778410060bbd063e8a72c165a1e333808879bc3fc65211049a825542e4a17f10fa48346414ca25ab0fe8876bc17725700a908c28a4136a0d250b0c827542b5e0ced0ed7830e42b1a0bb905fc822445f7e0c7311ff5c0463bba15cf0bf885c942b5e0955055983554187209090bd2826d416ce16d504ea8261c3b5e0ce7053982ee414920ae4aef0c28a411fa1dfd0eb6826cc3b521769247090b843bba15cf04c4825943b5e17d5053982ee43faa0a4904da82b942f2a08550673856bc130e0ab3061c8242416ce17a4a170c58a43cde0d0d0ff182ab410a225ab12f78c3bc4fba0b693470c7cc42f6148e18b6e8f10c3cde15cf04c487f8c192209651877876bc4fba3b293d2051d863c660933044e8215412494b618b0587fac1836162b05958241c13f617530fc98818aeac3087d2ab0c7e4ce8c16561863d96184f2c3162b0b898a862d2c30a290fc99d1842e26087d0ba98200c2df61efb047e858ac1256156b063d830ec190e1da90f2a82b2c2c060b9304c18770c72255c618b9282552d8c30c030fbe8cceae8c3160b2c3085a2c55a23b350483561866a1e160ab430cb80c3df148618400828a42c161e6314259e6846c9a1d630fb1831ec2cf6162b059582d6c10760887058387e4c1aa6333b0b45821f41006271b1c898858c3d5a16c105748db2af34316030b058564c18a61f9305c98354c66760add2a909280415860cc31eaf858ac10763913043e8a72c3bfa168b0ff48341c125616eb0bf58266ca94217152250552864f962dff2a0051286180216290f01970842ab21d5905ac85adc1a1e0c6f047782bbc2bde09af0ffc8befc2f8a0aa704d387acc7fc60987042382ebc3f8e0bc726c089f7416d22dbd0ee7554861002160b1588831ec2cf6162b0595820ec160e168b043e8e34c4e3639130b60889aaec430c010b1482dc42ee21fc90507568862d1609070583858ac165608bb0b3d8ac442fb95c218600858a42c061e030b05825cc94021f43056185b0c19863d5f0b158346c107608bb1c89876f410fa0bbd14e5877f42d161fe9068385c1c1256172b0b7585fac13360807048d858142e2a68c10b7a87bd42bea0b770627830fc137e1fbf063f825fc6b56169f0be685f143fce0817050b8585c130e1d8704238291c3f8e17d704cb8775c2b4e0b691bfc87e74100a0c0b050482ee43d661e2f26c082b7ad1830c010b149950416e217710b34879a4199e09cf13e58223c2f8a53410fe48283c13664d813a409e9043d1d53418f018271c178e098704238295c134e17430fdc82012ca831e030f0595004b4820a4304098284c2c260c4b0525877dc3f06098b0bbf897cc3fa23acab320c211c178e0828bd20c2ee410095a418f018782c2f8a17dd04d993604d0821ed304e98774c3f3e0bdf040587f5417721ed71ac382392d08316290f018782c8f021ebd04de82dfc3b3e09df1c2f82ee42e862a9b040251e06d7020c9f0edb99602d70343813a4099604100a0bb9043b50e062c521e0b05ca8ff8c11bd4d818400827542bca4600b2c0c30042c523aab288089f7416d2748106028201419726a812b408250410f26f010f8f55a0614721e390ef785c7cb5031f950f825aa063c061fb92c4085d0c2c8a0a57150f8261c18560cd515cf5d2063c060aa717df8261c10e63bcaac40c30043c0617b90fdc825042e8616d1052b8fd642f616f0184ea8579415121564ab80c201452de09a7061585ccc66556b0186009b40412820b310ad085f3c100a085917925b4063c061e8706238e394130e0a4705538355c100a4901863185d0ae2030b510442544063c061fc706138289c130e1787052387b5c3cae0c3719af5180615121565068c822842b714a018b018260c2dc60c7b0b1582deaf803084d04398573411ba1e9d05f955006112235ab0bbf85c544b5558018b8a8beaad0031629052b8595c3cae09870ec385e1c3e8e0b27061389cfc16d21649064c48ffe7dfe1e029effc7f2c3c952dff8448825ba6bff1d5d06058202c2cea1e230bc2487fe1166179c9f7fc2a9c2b4e098705238295c2c2e1743064685f3279ff0c01100c883fc4882315e9c7fc28d46e7d28ff8b9987b5c141520ff86028adf413092f7f97df8bbdc4f7d277f8b998282a76ff16970bc387a9a66ff17b30f2548dfe166209409ebfc295c543e0987061587b5c1815297f861b8291c144d217f8f0587f1c144e0987052387b5c186e38ef05f9489fe18021e030aac8756418de08ef0577857bc2ff2171517dfc2a9c7d5e09a693dfc30042c5217910efb8203c3b6e17151f5f89204737f0cc715b785e1c3f72297c9f5fc780c16ea17b5060587b5c130e0a67052b8af443c892cbf8f018782c3da6252b0fcf8202c2f721dd71a20820126e7f0b69139fc9f742ba217b0959fc2004145216030b0587e4c17260d531aef876ec17761fbb0b15824ac2e560a2b0ab582bac18f60907061d8321c175615fb04c185a2c65c6087d0b288e88c12a22bbb0ec0856c43b522163049a834841a3135df8b018582c51be)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39130629820ec2b72162b05f5534662c0673e90b8991fa412061f43260c9a8643cc60ac30b8a9d204dc32162b041d8e44adc331e9b0ffd826cc12ca168f062987c3c4b566d08b50cd2d842ea60cf904fd82cac15561e6b056487ac413c14c198b0185b0c178617c30ba987bec13f6092b059587aac3bd60c3b0643879ac135a0acb0564831542caa5be90bec51fa62c063a3535f456fa619c21f50b5f4c2d6c10764d50b9f4c580c2c1674610b458798c120e0d070583858ac12560b2b0b35857ac1536083b05fd8266c2cf60ac91b268debc18c20893068985c543fb20b0f04c1878cc75561dc50f9185c9412ca0c8f3f2485a3af9d308010b019b18415ba65f10f319218418b20a590b2c82564156e090f0fd7829bc2ede0cef0f77824043e02170306419d2a478860bdd0eee9cda42e2a4d68b9b4c582c102a16e305bd858ac120e2daf3e54535a6e2d2087d0fc98582c2d1609070b1582dec3af216e2b8b4c28a42c5208030fbe823f4bb52162b0ff582a6c16b6083b05bd82fec1a1a16e33b64823e41a0e1f07066482324125608ab04cd8201c3ed609b30ed4825942ed21daf05398e44c11261713055791d84178a17250ad782acc1aaa080b1a5d87b5c2bae09870bc387f1c2fae1de705b48dfe459855da985148582c2ad61e9b062d87fec120e1da904d985a2c2e261e553e5485b8ccd52092b040d8796c11f209b504649fd42cd530a290b4d85d6c187617fb064383434159609ad1136834caf953177b049585d6c18764d28ba54c28a42c1615cf35e4857743dba15730eb985dcc3cde0b1506489a8a410061f7d047e9d4a42c56156b0483876a42d1617130f2a82b2c150e1687059585cac3eb60a3b2694c3434ed91752985148596c16b6083b06869db241a0e1f070495822ac14d6099b052d87dac13121da904b297d44136a4fc9042a824242b5d6a29843e831f43f26160b0b458a72c120e0d070b15824ac3f560a9b04cd85fc42e4a15af048493f243baa09d50f57876bc138a5fc9b6848216476514fc98629859943d5e1daf23e4c2924da122c410fe45af263e2a55c8a5e4c782c3d0e0b8704c385e1c3dae083736e4c792c6ff2277ebae4c31cc40e955c99d559ab2415c6171d0bee822ec1976162b04958241c2eb60c3b06869db243bfa23aebb64c582c10061f7d0b4585c4c72255ac9995a87f22d5930a290b0593424be920bbd0b6e8200c2dc61f7d047e82dec2ef6162b0495855ac120e0c3b0643876a42d1617130f2a9f3c415955f49bf449f6243f266e49049a96d24100608fd388456d262c16087d063e85a2c120e0d070b15824ac3f560a9b05fd8266c100e17f10f198314c136617250f57859942b5e09c50ed79f926777a5e4985398befadc93160b04da901242d1609070683858ac12560a9b05fd829ac133608070f19826cc1a4a15af22248a72c13aa1dd53d8451126100608fd04c4825943b5e0a730be28befc777940498b89821f4100608fd06299ae242c56083b045d89c6c6e3a17dcb5c4c31ac3d360c5b0ffd826246b1a17d4bec4c582c2cb61e5b04ad858ac12560b2b0483830ec157617dd0ba687e4c1aa6168b043e8e44afd130d350f9a9022410fa0c7d0fc991a22cd1363f10b5351a262c16168b04838341c2c56092b22188266c100e1ee50629826cc2b5e1eaf0eb282424138a08890fe482f1ca6820847049c98226134e0c04a044c582c10061f7d047e9cc242d160d070495926c4c6117b098ed787abcd6130a732584cbefcda1173098b8999424c6131daf05398befccf626d0984e29e9029a130c01048887f8412816509a4d887b94125617fb0643834cc1595710985148582cb4121daf24d8824ac3ad60d070ed485a2c2e261e5521f8826d2b4130a290b05829cc5f7e7ff10b458241c3e0e162b04558596c3ed609b50629876a410aa0a550f578b72c2b5e0aaf05dc830e417f17ff18b8990fc4136a1795062a859542b5e0aaf048482acc1872080b0bd28275cc7e31d870bb350fc63cb6095b049582cac18760abb162985f72cbe308010b0192d84e7a272f134b08316414b216590f2c82564156e090f0fd7829bc2ede0cef0f77824043e02170306419e742e5e316e5069a87cd4b9e26960be78c7c7472255cf184008580c18b20a590b2c82564156e090f0fd7829bc2ede0cef0f77824043e02170306419e5c42bba0bdd0ef287f943cde15cf0ed7856bc12120c91052487f24138e0bc704c38211c3d0e0a5704d38a5448ae317c51dde5e5c68f621ddd0af285f943cde1daf0ad782acc3fc60a73040587b5c13ae09870ec387f1c19ce17670fc9858a42c1670710401821f45396168b0ff48241c16d2162b05aa82c242df617a518e0830e4155d70718514858a411fa1da90bb482da4106a1e49057282ee4cf630c530f5751ec61452160b0ae790cc43c520c7d040187df4fd6249b104958341c2d1617130ba985bec2c560c6b0f4d87fecc36149b185358266c100e61b184c4826cc3ac97eb18ed78292414e660313458858ac15361d9b0b7d82fec2ea60c530b8987abc3faa0bb931e882b9417a61e33067385b74130e1e6f0f6b87f8c101568b18b058241c18a6168b0f5785c4c3faa0bb90ba982b943df60ce70573824ac130e1d87064387b5c3fae0acb1bfc8ecba86630a290ed4823f41006087d05de8582cf8621ee50ad78242415661f930b458241c1a0e162b049585bec1336080718e0826cc155e1d6506aa830e4111217a50bb38761c2e2215c70fe45f0c62c161daf0524829ccc06244313218c58ac4ded44318fd582a6c3b360bfb0bf8828543c661f24b018c2be417ca0c610ad78242415661fc92be8c271c2f8e0987052385f5c17ae37f90ff95cf462ad679613bc858f46142a0bb90f9282b9419e20ce704c38271c2e2245d1842c830a2f3a30a290b059d54412161713043e85d4c100616fb0f7d857ec11fa162b049585cac18d6156b0f4d8316c3ff60ceb0b4d85d6c187617fb06438556c3b521e550565826d456120aaf0ee2975441366171537a8877741312) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6465255c830ec12560cbb3d1c5a9962c120b390bd294996185262659dbe85d9a84cb1fe70f6b830dc2f9a37f90eae8302aa8cb17870663591966c9a0c7b0b15822ecf47168658b019de94974a5f390f2d824ac1876391305c982b0c940177a58b0182c0c11064ab90b71830ec1256177aa5d2d8e94e74b1777052792182c74b0801051497a942ce21e7104b8855c415520b370f078563c3f1e0b4f046785b3c3c021701049485c7498715ea584009f3a42c02171d2cec55a962c06160b0edd82eec2f761fbb043d858ac12560b2b0b95822ac18d6156b057582fac3e361e9b0ffd8241c3d560c3b064382aac175615fb0ead9c8e495725f3926828314c3f260b930fb182b0c195a09ad061685db43ada168b15dd824d43caa0c550b2a9a49410021f51159f856c42e0215e0b492c200414520a010f00856e43b521fc5261283462dc4b0c010f0185bd43dea169f056f85f34da126a258b0b8291c2b4d722586008780c2ab20b590b578b72c41fd6c2591418271a984b09b30b3285622a84b080105148580c2c1616e50f9a9be142c021e01068083504998a62c50fa1878343ec60cc30b6194414112a1e950b3b8763c10de1fdf069f85cfc197e0a3f0617832442e7a6ec505dd824ac16360c3b3880826b417de08510629877144bde6b01118f5bb1618023aab3a40825047226163b045585c6c7462710104028771417dd62c58b0198814b4723a35138d5b3164b1a1efaa662c580c2c161f53054587fdc3d9e09ef055f879fc17fe1fff068187c0c3efe08af3d2285cf42e3a08013b82824ac3ad60ceb0b0d82c6c1876754504018e44c11fa16c104e0827a446c175458bdd82cac3ef616e305f2827943ef20c5305af8777c2f3e1605048487f54e2021f11042c857141a3e7c8506145e916180216290ef28777c19221593062985e7c138a0bb9368487f54154e09a704c38211c3d0e1fc7053382f1c2c7a0a4904a085d1410520ab11e7e5be16100216030b8e9dc1412561e2b0f5582c6c2eb60c3b053d8341c190e7239255c932143ea61ff7056787b3c13de0abf0f3f82ffc3ffe0d030f8187dfc115e1d810686834f43c4272850ef287f943bbe0b5f06488242418a647c90bcf5ca16722617bb059587decf6097c8586aa8271c584a1dc6a642c28a42c06160b18ce82b0c198616c304d6832b415960c2d0fc985a2c3d2a0b290f8287ac43ea17705865d82eec140617730bee5ec162dc63aab05f282794737a0b5f0eef90c1618023aab3e028582412814d058b019d416746a1dbaaa82c582c2df61efb0b15824ac120e0c87056585a2aa20b4e050656830ec12560bbb14f09e6829c0b160b061689c6c90c2162b05dd8241c12560c8705658a672a40b162b138d588162c063a35041d5f01614925ac8ae02c2004145216030b0585d4c2df61efb04fd857ec3bf6162b049582cac2e5608ab0515855ac3d360b3b063d87fec120e1eab0435833ac1636169b0bad830ec3e761d7b064382e6c157616070aad87eec2f5629e104018280c2efa1f7d047e82b74e4720b93279c92ae4c4f216e5069a87cd4ccf216950f4a859dc131e1d8f043787f7c2e7e08bf065f82ca4147e0c2f0ec08260c163a1e210fa190de43dba0a0d04d9826b4195a0b6d3bbc85a743f861e2505f85dde61002160305e1858cc3e0a1f510ad882c847ffa0d210eb28285286f30c010f0185f743bca1fe50faf8317c19220a49048487f24138e0bc704c38211c3d0e0a57050b8250452a217430546821342f9966798b0185c742fba0b7305659d1841a064d50a93cc2b3c46c16279af9c972e410a2080105148580c2c1656b9303c85a2cf9d209830f38875c4141a0c330b4e581e610020c0105148580c2c161f53046982b4c2da61ff7056787b3c13de0abf0f3f82ffc3ffe1f7f045788d843b020ae90ba887da43e2a1e2105928347c2d3a0b5f0f8882164178a35f10efa8f08475560941059c880d2ad7316030b0585f74857208d30669823ca957308010b01823d415ea0caca15cc2004d9720a28ae5cc75b43d596cb9b2f8859c43ce209710ab882cdc3c1e158f0fc782d3c119e16cf0b80824a498720a4eaf9cc28a4d672160aa79cc20041452160b0f00834048a727339359cc3254152a09b4b99cc28a42c06160b32f8876a411a60cd306a8823cc135a160d0bee514e610020a290f9a904e43b520d5104f4827041359413984008580c117e09830f06826b415821fc305b99e8e62e3a17dcad1cc2004195a16c10f565c8e610020a290b48856443d597c398be2821645e4a310ca61cd49648db256d90b899676496c21753159a85bec3df609fb0b15824ac16560beb0ffd8321c15560abb0b0385f7417265b190be9823cc15961db3049a8299418a615b90f7c937663d621ee0baecc780c14ae17570ba1821342cc559d98b0182e4cb6320b63056185f7411760cbb0b15824ac120e0c3b3b6455b662c165a213a3051b662c1654d904498344c2e2674610b458241c160e162b0595857ac2cf6364d0fec553662c06160b3aac98364e8c2168b0b618241c2c566be8b06cc2e4c2c065b190b6182f0c2ea62b350b7d87bec13f6162b049582cac3ff60c87055d8581c159617dd049a823cc14ca1db2baacc580cd7320b932d8c85b0c178617c332b085d4c4f861efb049587aac3bd60c3b0643826b4195a0acb05b6831542caa1f510bec82de42b61525985ee93464d732094b0b899d164983247e8ba2cc782c8b321e631e1085d4c14ae1e570f7d8261c2f0e092b0f6b820dc2d3637f90f2585eccb7320c8f068a82acc3fe55b99862a82492d73316030b059d1842d1608a3048382c1c2c560b2b041d859ec130608c31bd751666129617130b8a8eaac543e0b930600858a43c065b190fa192c64a202339f0ba185d4c109a08730f7d827ec12560b2b0ebd879ac15920c610be6877d4151a1fc304a082f4c1466080b064787b5c13ae09870ec38259c3b2e3d1f0bb38337416ba0b6904a4826748e330b553d8cc289417495b198b0189aa4d7d14b198b0182b0c3ec6) (ReplayFast.packedGroup 6 0x4fcd8f058295c3cae09870bc387b5c106e37f92dda8792ae79b1e0304e394654130e0be304f18ef2adb9b37f90f2585ecc3fe644cd0aeb517363c1e086f0fb79d6d2d39b41cd0afd85cac3f7629e13ada507362ea63ebb26828a78450954ecd8b018582c3ea608d30b698322c15161ff7056787b3c13de0abf0f3f82ffc3ffe0d03068585c44c99954cd862985e7ac99b458d3466513362f0e0cc70b4b89cbad19b0a290ebc9713411fa1e3d33a683544f61a1da90ba9855ac2c56670cb3a6c200418020a29372685bec3df67b0d0b15824ac3ed217510515877ac2d360d1f0be287f643b021f25042c882bc3c420b5f04c382acc1aaa6a650f4382502dc9b08010ba98798cce1a0c530b1585e7c1456156b04e28760446c21e210bb485d449f695c4d84008200c3b760bbb0bdd87eec2c56092b059585cac1456156b05758286c3c760b1b061d8276c2bf617530f318314c2f3e160504e2956343b02438d11b099b94cb19438da446827543bbe0a733684878f45f7d558dbc0a99636de6a0d1ea2c6c200414521f35049a82ba4f61a17530f318314c2f3e09c53386858ac1456156b05758286c3c761da90b02823f410060bbb0bdd824ac16560b1b0b4d8216c187609db244687604f02a0ac1066097182911b08010ec6824c419da0d190696834843d120ccd0eef82b74bf91670d841d876ec78a57b0d851485bec2bf6162b0b95855ac3f76314ca186c580c2c166bb531da87d4c19a616d3064582a2c3fee0acf0f67827bc157e1e7f05ff87ffc3e060b3d227a85e543e6a09350b889a0342df615fb0b1585cac2ad61fbb0401823f446c20a55042a821641a3e0b5f05e282accd4ca0c391b605a036100217530f3182b8c18a6179f04e29cfd4140217f504d6820ec2c560beb0f4d856e42cca6b090eef5cfd6100269f5047e8200c3b76162b051582bac3b021e2104988346410b2088918305a7d610020a29397a824ac177608030eb687ab41076162b042c828ac2ad63b290ec0876a43c420a553e3a5cbd610020a290f15875ac3b021da90f1085da414aa4fb4aa7ac798cc9eb3aab2684513d6f2ea0803047e85c441802437506a085fd4135a0c3b049587bec2ea61e630ac98314c7556179f04a085f14166217b92b8054dd62d720ab90bea50dd6b9720c3b049587bec2ea61e63062985e7c138a5c74bcbac20043b760bbb0fdd858ac1256172b05158286c16360c3b0afd826b42ea617f50f318314c3b02179f0b02878842e2209c5064292392f8eb396b068f571d610020a290eb687ab41076163b0b15822ac1456156b050d85c6c3b021da90b02878842ed20c8527dadeb941a3d77b586008780c6d820c0505c088f22b76b17b30ff95aed67d760bf50f7d89634135963b5a68298814b9720802aedac3004755651951b5a5d6d68b6a4d053e74596d6d98a1eaca2dac5d8cf36b218d3e74566d6100216030b058316414b21e59055b8583c121e17af0fd7829bc16de176f067785bbc3dde7ce90edd82eec3f76162b049585cac120e0b1b0afd85d4c3cc60c530fc987abc2d1609c511d182abc10b21711059e8eca4be6b27111cb55bcd610b217111f77897bcce6b2a6f0bd851cd610020a290b148580c2c164ad50ac08316414b216590f2c822dc156e160f048785ebc3f5e0a6f05b785dbc19de16ef0f77824043e0217030641879bc2b9e7ce90edd82eec2f761fbb0b15824ac1656172b0ab582cec120e1eab043582c6c2eb60c3b0f9d8321c15560c1b0fbd82eac2bf617530f318314c3f261eaf0b4587c54e3aa15e10b718271419224dd5042888e8c155e66d51f77897bc3b52176905b487664d1c14dd584d6834343fa61edd05658795418aa0bf1058e83272e3ab173d2d6a87cd413ca0acb0ed782f4ca32a08590f888b8d2cdab0a290f148fef43ea15ad5a6ec823e2d5ab3587057252b56b80a1e632a1285c54b9a942d5858a85cdaf9ab1f150457573562c06160b307282a0c3ea608d3066985b4c19160a8b05fb87fdc159e1ecf04f782afc3cfe0bff0fff8340c3e060d0b0fbf822bcd12a0ce30b9e98d54755639bcb1aac20042e3a64950495878ac3d561d6b0b0d82c6c2d36085b0bad830ec972a2361047e8200c3b7617bb0fdd821ec2c560b2b0b95822ac17d60c1b05d58756c18a61605342a876041a1a093104d6962543ea27895042c82d7c88ab0ab304849465418516855840082804f02a6f9504d68330416820ac133ca5be56100215c1046082704cf2b1725047c825543b726b9584ea826d2972b08010b1485da49d2a0d5104d6857041382172505af82acc12125195061482dd43b32499585058a2ec16d1519584e385f1c130e0a470beb82f5c41494e9584008300414521d81068687884135a17510fb482ba41a3e0b2505af821641aaa0ab304849a994d84a0c28b24ac32ec17763e4cbc4ac7d64b50158959ffe856c2d12b0c912a8a85b8c16f6177b0fbd823ec2e7a162b049582cac2e560a2b0ab585a6c18761f3b0bdd85aec10060a03047e875b42fba5a390f5682144c0f15515840099f943b760bbb0bdd858ac12560b2b0515855ac14361e9b058d830ec2c0e0cf3056e8314c2f3e160504e29c0541a3e66e511b09e0543b021e21042c8eb24100a6d09065c8777c13aa1664bc0ac200416a271010ae0826b2e02b3eef2bf2828242f320c2905e394d04108e1639304455f9683ca1628b3f2c28a42c5208030501823f415ba1edd0629875b42f3e09c52172820ec2c76162b0455855ac1436171b0ed4858142ed266e5068f8fbbc83cb7ae505b4831242f720c4d0558876645de966e5852a85d4419097ae58b148fbbc72d60b6904d3876643f126640a172c200414525a390f569afa42c560a2b0ab5876043b521e210ba8923961a3e396b042c8eb22c1cb516504b18338c16c6736526828280c3dba67658b019881413065b19063d94814b471736584008580c11ea09770bc785f7c3b7e4ab9041d830ec2c56092b05dd8200c14061f7d0eb98f57aa2cb56a514f08200c1406177d0fbe82b74d0ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e038539820d43c920ae4ab01dd8f4c23a5c0332be9680ea99a6a0386008780c138a0c05040287ee42f72202aae01c295c543e098706158a3faa80709dd0f78892f4193a0bbb049587cea90070a8d04a05c00e2c521fb5061a820d442fe0b68affec30042c521e030f059bdf43dae09d704c38761c3f8e096706738295c2fae1e370bb382da46ff21fcb0f248792c15ca0ce50b99879e42cf20c250ba1825042eaa1f390b8485e92bdfb1fc705b45bbf618021e110bf082502adfb0bbd181e59bf614e61fd52d7e5ebf615121e64ad7ec30042c521e0337be87b5c13ae09870ec387f1c14ae099705b4943f43cf216790ba18250411660c8d068482972a1fb4d7d3aec82c2415660c8d052e5bdf63c06080b060585ccc116637f9150f87f5c2e861d870426879e43eae1662a1bec761c108e0ae70eb3955f29afb09670673955f6184a08e4b2bec300416220c1104a0565f61452160b2cf6822f410fa0bbd063e931f4ccfa1f5304579f354fbba787cb33ed09f494fa1f15353e569f6b27a0c02b53edf774cb794a7d860785cdc185e162f31ee509f62fee16cf065f859fcc7b94c7d8afb8233c2e7e087f0fff98f72f0fb65bd05fb87fdc159e1ecf04f782afc3cfe0bff0fbf834f4917a16293c6e8798c78421753052b8795c2df609870bc3858ac138e0c270ab59baf446c20c290ff48ad82cb7b4cbd3b5e9a6f41a7a0a3eb4ded0f741a7a71bd8bbb87afc149e7ce8a0dec5bdc169e0bbf3e745baf645fa1628a75ecdc142bf576bd84b99aaf4112a1fdf069f912f4147d6abda5ee9f2f4fe7a16f705a782efcc7b97cbd853b8563c107e63dca65ec32dc3c1e086f0b3798f72897b7f3d0b3b8763cc17a48bd9cde8311c681a763cb05ec7f8cf1b940bd85598317afe7b563d349e9acf4ce7a0b370ebb98f72ce7b43dd3c6e859c4109e7ce8b59ec798c2ea616fb04fd857ec2c560b2b0b958241c15761fbb2c9e85f741805453d8f5f8293ccbe1593d9dbd8582ad27b0801054085a0415220d37209ede3743cc65560af1ec782c17ae0c37174f5d8f6bfba1e02ab1ede8f4f07a1f110bbb5e8f63c061671059b8293c737a1e8705c38311c130e1787052387b5c106e0d571bfc8f084d839783d8f0190f74f9d21d77042787afcc3ba39bd0f3197f763d0e0c4725e48e394130e0a47041582ecc3dae0d571bb752f763eea15770fc798f76f9d243dda3ce8582afbbb61ed2f6e87dd43aee084f0b3785f7c107e0bbf043f829fc2cfe0c3d2a6e987762c161753321885beabdbb16030b0597e742d061f53066985b4c15160bf70ffb82b3c3d9e09ef055f879fc17fe1fff0f8182cf4b2ba54dd8f31998749a1278dd8f019ed743b321f893b16820a41166173304e385f1c543e0987052385d0c2fae0bd711af5ed762c521e032aae822cc2e665101150f82da42e8617990504821cc54ea0c28aaaec58a4ec5a0b750bcc92652b2bb0a290ba985bec2c56156b05f587a6c3b524e5d372ed98749a114e5d8ebc8314c8cb9565d8f7287e541369465d840085e7ca8ba1ddf04ea9b17416be1ee50b3287994194215b8b62ec2424156673cd22e85517614920a730fea82ee415ca0ce705738261c3b0e0aa70b2b9bf34da115f9d8b059ee74116e160f0bd79f3a48f3b64310edd5ee761452739d04d48a12caac1739da2e691674ab3a6d9d044a834fcb3396d9dbada8563c169e599caacec5b3c197e75b4a2cec233c2e7e75b4acced90742cee1d8f0fef82cf42c061e03330e93424c93a1e630bb18558c13060c7b0b158596cbe720c53044f82714c23a651d04028301474621fb91c6a8e2242e85649d8ba985bec3df615fb0b15824ac2e560c7b0ebd8556cbe721e033c5698474ca3a762d045982acc2e667fed062f8a87c2f66082b0f7285d0c18161f5f0f6b8292418f20c35356a594762c5215750ecc85e64100a0c0505b48e354a201611d85538269ce90209870423822cc2fae1dd71052598763c061e8705c38311c130e1787052387b5c106e0d571bfc9bf34d83b0c0b25e48282c1766276eb20ed0734883b16fb0b158dbdab03b4d0906238eaac148e0d5737e658076afa217c8a00eca6742c157fed8b018780c3c160bd3045985ccc3c9617d7041b8261c2f0e0aa70f6b8795cdf9a17430591821cc13060c0b05fa87f0c3aea399ca2f6c2424afa20c28acf6d1cd4129a56ed20f697bb4c3db08af2736507b6107e0bbf237657bb62c065e6d0b4182fdcc0d956edbe6a87c549cd946ed8b0194bb41506168305fb981b4115d52ed85148580c2c164e6d2f3687dd43d0609770ebb85e3c109e166f0bef876fc10fe167f255c820ec18760a3b0b1d858ac1256172b0455855ac1436090705dd87bec2d0e171b04018280c2ea61f7d047e82b743e9a0c530b45876a4b4da1605054f8252c3caa66e504e282b2c3fde0bd33e16579b6f0da08b72cda539b62b9e0c0f0b9b830bc165e162f3ada569b6100216030fba823d419ea1d770427859bc95720c3b049587b6c199a0acd056e953d2f0db08010514981b42d22723935da98812c0db0a290b0590c3410a24ecd22e69fcb4112a0c95054a85a543d2a167704c78763c3fbe0d3f0b9f832fc1652088b28d6857ec2e561fbb050182b742e2278ad25568eaacdd5951ad8b0185d4c7d76670d0ab189aa2dd5b08010b7d857ec2c56172b05158556c3b0262ad2f9c52ab62ca217c52956c2164564962ad86008788412821e093e0287d7c3dca0c5f055982164ec5978ad8b149bf345dc21e570ecc85e64c15b17872056c309c16d17f2d8b05907342df615fb0b1585cac120e1fbb14f08200c14061f7d056e9a7342b1e0b4f046785b3c2d16094b3916821642e22662d0ae2964b618a61f0eb496c780c3c160953056b85f5c3c6e1e4b0bd987f2c3b461e52bb16d46546f625db4b316c782c12a615fd10578261c2fae6dccb916c2f4c15665505062a8323af85b1e030f0593f34df9a702d04c385f5c6ff21e4b0bd98befc403e396eb816c780c154e1ed706028202c2c72279eb7e6ce3043c05) (ReplayFast.packedGroup 6 0x4fcd18ce87d0c14661743064785c44174645ecb3d9c30a4105216092dd9c312412816bb386009d8f4e86678dca9d9c7c44f1b963b38f31932cc8e661671059b8783c2b1e1f8f05a78303c3e2a17113c6e5a6cebd6641b32399829dc2dee7ab2a0d9c563c169e7ab2af59c28a42c06160b045e832f4157a41630ffe5eaceee660a91069b832dc2aee1737216a85c44a16617530f31930ca99671603391c820ec147662050b1585cac198636f70b4382b2aa16716fb0f7d858ac125636f7061d821f4e4717733a3998303c3e2a4d32a399c28a43b52156b05b587dace7a2162b0595822ac110e167b0f838ac6a9a6708010514859c412e21571059b8783c3f1e0c0f21198293c3e22173d31199d8cc3cc678dca719c201c136576338ba9886343ffa1f7d3a309541412960bd327e68f084ec596233843e904f28467094d32199b0cab8673b1f0b015b0ce2e224c338f1e9e372e8670a110ef082502c8671e630ba98acd4431a16fb0f7d858ac12560907061d82cf4b3a61ffd0bbe87df4b27a550504a582f4cb97208510b88998b43aea0bb50ae29a4b4130e09c70f6b820a43fe60a490f59879942d1d59d3843e8dbdad3a708010514965f4a8865b930f40826042ce21e7104b8855c4155216a90f5482cdc3c1e158f0fc782d3c119e16cf0f0085c041252171529a98798c2ea6218d0b7d827ec2c560b2b041e8241c3cd67b530bf28323c3fc66fcd05599c6f49f9a1ddd04a5969f2f6a71ec90eee87f8c8a794b538f2585ccc3fe55353a12987cd42bca17e50b478323cb4a67e53043e90f741806083d2e0198474ec7a1f7d3a308a12cb0a673a4bf29c580c14060bbb268290f74431a092b06618321c15955a53856e87774149e611d3b1e995f48ae14253a4298a12ca8a60a4eb629c7b24140674539d46879aaa8a7083d2e0198474ec7a5853b2be9a80cb25948538ba98863413f656fd0595820f43cd61ec90eee914f4eac208030bbe87df498715b938400828a42c0663e30f14834a416521729063e9044c2b020c59052c8796412b20ab7048787ebc14de176f067787bbc12021f010b818320cf9d21dbb05dd85eec3f7643dd0b15824ac1656172b0f2a831ac19d60b1b0b4d85fec190e1e6b0fbd857ec3e0a0acb0ba98314c155e1e630f5787b14fe25409384f085722fe27097324899e44c2dc6094d0eee9944c13d20851318983184962716c90ae4857943b11631392f78fbbc4fba6734ae89c3004f85a3aab3a89c584417c20940b289c7bc42de20d32bc89c205415c6171d33545244e2dca0d150ad79844e2de20924a089d484cf9d24e130f31886329c2716033e749d6d49a0a43dd10c682b0c19861f630f2a94412a42716030b058220cd4864ab936308200c10760c3b051d877743efa162b049585cac2ad609070bbd87bec2d0e168b0ba9875e47b4577e38b148782c3e8e1ed70bd882fcc3e6217b305b48a5fc3c9563e38400828a42c06160b0b8a9158c3eea08f5067a82bd43d0609770ebb8213c2cde17df041f876fc177e087f0b3f8340411020b0304419a90cac866c610ede821f415ba0bdd0eee877f4c3ba1ebf0f318eaac2b260c530fc982a7c5396168b0ff48241c1a0e0b070b15824ac165616ab0b2d820ec16f6099b049d8201c113616ad0b71833b4136608150b0c858c4103209b50fa887e543f8a1e65337e8337a8ac70a290b018582cacc608bd055e82dbc53c2416390c682eec9a0a092b0561830ec1959566384008580ca7460c59052c87964116e0ab7048785ebc3f5e0a6f0bb7833bc3dde7ce90edd82eec3f7643dd0b15824ac2e56156b0f4d82c6c2bf623a30ba98564c18a60aaf0f3187abc3d8a73a30ed7820f475565a82b9d1c5794928553a385148582c86460895064a82a542d2a0c770b3b8763c10de1fdf069f85cfc197e088b3391875e4e54615e52e21858ac17d61e9b0ffd8314c172609b30f32859942d1215b8b951c7d7ce94615930629820f4113e3aab04e296a0ae9471e6337e685d4c14ae1e570afd8261c2f0e172b0f6b820dc2ab6083d05398dfe4be721ff30bf2902f2ce470c1504da9710c2ab6162b0b95831ec2bf62b110ba950c8e10020a290b018582cf98675b53e74876ec177617bb26828863487ba162b049582cac12061f430b6182b0c19861e6305b187d8c1216087d0ab582bac17d60a1b0f8d87a6c18f61ffb048387aac16360c3b0643879aca20a1da90656826b42f2a1f35049a859542b260c53159f8858c3fd2176d0428828143ea20d1905a083304151215c904d982b742c5217c53d6199b0ca38671c33f61859a43cd209cf13e58223ce9026d08b8e1cb7fce44951c38f018782c2c2638b2bf61c780c3c1625ab34208274c101e2cbeb361c26fc6b566e24bd61c2ebc15be15df05ef8277c3d1e1f1f12d59ae02f987080105148580c152216910ac8834dc196e0a770abb85bdc2bee17f70b009950cadfa083d330e94d0c10fa36f70b1582d6c107616fb0b5685d4c839a0ac3068654d0e14061ddd0bbb87f8ccafa0c532e0198474d40615b6b2a1c580c9a0a43dd0481821f44dd549438400828a42c06165904ac85ebc16de1da904ea82a2414c95643a55c8200c107608fd0b158d002d4870bbb21ee824ac10fa0c3b255c5090ebe72364d198a5710e2cb61dbb2f9c8a784f9d154438b018582c150616830fa98334c19160a8b05fb87fdc159e1ecf04f782afc3cfe0bff0fff87c0c2e2a0801208187774ca0617530f3182b8c2b260c530bcf82714107a611d2e018eaacd4060c612d418777c2bca7883063e99c341406162b0bdd828ac16561e6b04e4857242d120af10ec056a0e3faa0bb92541c3004c23a0a73368482fe43b82094104a487a8415ca17450b7385e1c3ccd7883a84195c0c18c2611d2e019a80aa1070c030edd858ac2ad60aeb05f587a6c9b022360ab81c2004145208fd0fb6876a42ad60b6b0b1582cac2cd616db0695827242b920ccd0b44827043b0165038b7d857ec6d76162b0b95831f42ad61fbb193d88d8282071f7f049e87f8cac05)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x803048c876a4a6ea1d810f6082b0413d152db848e87c4418520a712e6dd51943b8d6cdb84148c2d410920940aa6dc20042c0616fb04fd858ac16560c7b060d8260c14b21ef8a06dc5c742cf97f5b8b058256c13f609b5046585d4aaeb716030b05831ec120e168b2f9c9090c12b615c305958306c3df17d5b8b158241abab70b750bda9baf43f8e082706138261c3b0e17870f6b82b9c2ace515b8539833943fe60ab306125796e12320c02b72dde3749cb7525b37e65d96e3faa569aab2dc30042c520c2904148782414121f8906248e602a4b70c010b148295c3cae0d5704c385e1c148e09c706138311c185208290fc483124e0b7799b05b45416e180216290f019d8f486360c290414878241412094105c497c6af7371e0304e385f1c130e0a47052b85f5c17ae37f906058a5d418e61742bacdc30a410520c4930cd9e66e10120940accdc292414e63a74a4cdc32cc2e85719b8bba823543c95619b8600858a43f120c4905b498a6c1281769b8fb685b32ad370a4905399886c105209c704c38259c19ce0c25067258a6e3f8e0a2728808261c148e168d21325d26e2c5209530afe8271c3b8e09870bc387f1c198e169705b4834743e620c70af8dc2da43f8e0c2705138261c2f0e0a470f6b8795c186e4b1b9bfc8282c116617333c8d50c6e3c0609c70be394654130e0a47045985ccc14ae791baf1e85d0ab2371e030504830a4138e17c739e68261c148e08b30b998295c2e866fcd2f1e5986e135608ed0ad85e86e184e178705c38795c9a12521bb7e68fbbac437090905598292414e6601cb60dc24241566661d39e6934241851441b84cc85c54e05616ff30d598eacbed66feb0fbf87f8c9dd55febb70182da2dfd7080105148777414067deb0f74826d42cb6095b0b1582cac14561e6b1d128c70afbd7080111b0855ac16d6162b059585b6c3d760d2b0b3e87db4119a16cd04069dd2ac3d7092b0b9582bec2bf60c930ba953bae147a3aab2975858ac3d36611d062985e7c138a657d318554bae2cb60cfb0b7d826d42ea60c930629829542f3e23610eb585714ddfa092b04cd98c2c2b4e748105238585c7d815f6b85148200c18061dbd056e827743bba1f7f0b869aaac75565d6b0b158596c71ee1ee904da575ae145216290f05828ac2ad60beb050d87a6c46c217690f74833a42dd209b50f2d8556c1256172b058d85a6c15f615fb059285d4c16be1e1306498564c18a60ab30bcf858142e0a7bab0eef829cc3faa5ffd37be96bf42e321efd0f6b8275c130e1d87067385f5c132e163706728dfe43c960a5d065285b2af75708010b32879942d121d81046c856e2c7571dbb05dd87eec10f6162b049585cac1156156b057d857ec3ab623610ba9826d414aa0c92b0d5c28a43fd21e29047e94aacd5561dbb0b1587a6cf5fa1ddf3f159caaad5570c030eee9caae3fc61f7ea955dc2ac18060add04ee8777471ee1f7f0b158564c18a61e9b0bcf9ebf43bbe1fd53a955c2ae3b76162b0f4d9ebf43bbe159306299f8ac2f3e1f7f0fea828f4ea560bbb0fdd824ac2e560afb0afd85d4c19260d050ae282244f255752b8401876f414e63aab2d7e5e4ae2b260c530bcf98c2c7fc60aa70f028261c3b4d7e2b8eee8300c17761fbb049585cac15f615fb0ba98324c2b260c53068285e7c3faa09c505dc950acdf9a083d1d5592a0aa85716570f2b8761c2f0e166705d3878141289702b8514824b4e6960893068f9040c3bba15930629820f42f3e1ec52365878a411fa0c030edd82eec10f6162b0495822ac3d36085b0ead9ebf4136a1ddf0bca825543faa0a730b129987417725a8326be9bf34130e1e570af385e1c60ea1774a365c2004c9961d8d0fb68300c3b7617bb0b1582cac1456156b0f358760446c208e11fee5932e1002574b0b15828ac2ad62361063e8280c2f760b2b04ed823342d9a17f53ba5c55843b01574b8b6d876ec119a1f2d050156d2e2ece3b7d0be452d2e2d2e0d1cb9a5da74c153216990f4c826642b321735065a85ad4a49617530b7d858ac2ad6714b05fb949e2e29708012f2582a042d0215f72a855792eac96160f0bd782dbc6bd9564b84009292c2f1e17df06808220468014a4bb68585cfcaa15524b85148582c3cc66f8b044a85a543d2a0c770b3b8263c3b1e17af043785f7c3fbe0d3f0b9f822fc197e088b3e05830badf1708010b018582ccd161581052c87964116e160f05b785bbc120217031af6855ac3ed6162b045585aac1a360b5b041d876ec110e1f070f8287d443f26168b14e582b2c3d5a09ad0eb687ff42e9a2b5eb345c2004991609770bc7876fc14fe0d0104408d0042c56083b255c87e4c53954c8bb245857dc17ee550ab245c580c2c166d0b066985b4c3fee0acf0f67827bc157e1e7f05ff822bc46c27cd50eb5824ac13360c530bcf857142e22630b059e8eca2c61708053684832e42cca1ddeb685d542c119e09ff23995542ed21617f70b67832fc3bfe4732b485c28a42c16680b044a85a543d2a0c770b3b8263c3b1e086f0fef834fc11160c2f0f8a9482c3e22163d1c065482e2e2217c515925082e2fea1d80be05c798c3e2a0c53044f85714f016094d0b888ac92f0170a3f0b9e94ecad0170a290b018582cd3660add0bfe939cc3e7a0abd057b87bdc1a9e174f0fb782cfc2f7e1f0b0597975cc2ea61e63062982e4c2b3e15c523b987c54c3e65c3304c1875fc3e8617111792820143f723a64b0f9c20042c060c7b053d859ec3cf6097b0b15824ac1656172b045585aac1a36083b05bd8266c100e1e1b064d87cacb4721ead0656858143b021f51056185d343e0a1e210b71875fc2ef21f590f8887f1412be09b32182859943dbd47739588857743dba0b63063d988142c565a39065682d6c1a195d738b0185bec3df6162b04958286c18f61eab058d830ecb4721ead065687d4418a616050f8285f0c66c14e73b1d985d4ccac216fb0f7d858ac12560907061d8321ce47247330b3882cdc3c1e158f0fc782d3c181e1f150b058a67412960acb05e98780cd766) (ReplayFast.packedGroup 6 0x16290afe9499adccf16290afe8793416ba08dd0b8c827f2f4cf0d55061c87692d4cf09c918e1828643b51526784c685e7418ba1de905be5719e158a27833c835319e3f1a170d0ae65519ee8660c00b233c7e343f994467b0d38780af0cf0c010f019be9cdc4e37f9061585f5c543e098705539cd1adf4f0c010f0187b5cc38e1dd6b3d3c30042c521d910bc885edc136e1dc5061c8355441fd43a78f0182dd42aea6ebd0fe38309c130e1787055387b5c3cae0c0504028302cfff60a0ab0d3d6a9c16ea6ebd0fe38309c144e09870bc38291c3dae1e572fe356a9e8c4e37f934139f09c3c0609c70f6b9d09c14160c270513832cc3e66178705238795cf23558a785c38a1d4d04d48a78600858a43c0616f50f7a82ddc189e0c3f04df87efc18fe1f8106218597c9f0e17cd0ff38285c2c2e098704238291c3f8e08a70beb82f1c3bae15a7375e8dfe410520c29050583024134a0b690bc48e932fc4f0c9105bf5789e192208feb713c282cf00e5626bb13c311c12815627aae38780acc4f759b06005189e2fae0837061b8261c2f0e0a4704e382e1c144e7426be13c261c3f8e0a5731a39d09e180216290414830a42c120c0915fe5a09e3c061e8706238261c148e1ed706ab97f1eea0e0a0ab7e3c557c9f8f1e033ce3875d4c78e6ec70f438311c130e0a470f6b8355cab8d63c78f018271c2f8e098705238295c17ae55c786058282c10e6499abce3c30043c064ec737638271c178e61c784c38211c14ae09a739a35bb1ecf660c00a763c780c3d0e0c4704c38291c138e0aa70f6b8355c18520c05049c826942e86087304055b31e18021e030f3b82e3c187e1f3f0b5f824fc2c7e173d0be282164123a332118b0825043d0e0c4704c38291c154e1fe706ab82014d68f3ec139bd87f32e68f0c051b8a82012c68f17c705239b41afa8f714725005751e18f6167b0b1582cac3b760b6b18dd5151e101e09cf0f7f823fc2f8a215eb8a3c5c8c2c055147bddd82bfac28f1e0905048e30afc8f0a550f2885c12dc8f080105148580c3d0209810f38825c413061ec91d9d831eae48f1e0b05ba85ed4dd7a082705138761c148e0937061b8f7fac88f1f1311d15111e195e1f2f0507828bc2e5e1f37069782f3c2f9e17151f2f8c3bc4fb94f878b9e878baef0f1f4706638261c2f0e1e87052b87a9cd4054b878b9e8773ae70f17bd050154e1e3fa228eeb1c3c244c18660acabec3c782c154e1ea704c385e1c2fae1de71bfc9c66af30f160b048585c4c7b761752b8c3c30f43e6d5187861e828bac30f1603048187b0c3b661f72b743c580c2c16680706018c10c2c5616db0f6685b343fea0aa32943c772cfdb562878f1e828f4125d7c878400828a418a21f690ec087c842d9164878400828a42c166b07048587d2c14fa17530f7d827ec678e092b05958286410d61e6b04ed85b243d9a09c10ff85ac1e2c161dcb0b458241cc60f162b0b6d9da6afa0f1ecd04e185d4ada0f1e0328ca9d41e3e660cb33c8d5941e120e743aa283c2a8c2d99790791be8300ce9f653db199d5c41e187215a4a883c7e742e1a094ea083c7a5c132e09870ec385f5c13ae56079bfc9981e18160a0b04599f3eab40f1dbb0fdd858ac2e560c7b0483857ec5b857c0784919f3eab80f0a290b0585ba4115a6cfaaa03c582c1216753aa203c33043b0178078f998a87ab00f08ed06015a01e3b7617bb0b1582cac18f609db1e485ffee12464900affdc28ac1a561f2b0b1582cac115616fb3f5d5efee2df615fb1b5d858ac2e5617bd0fde87eec6f057dfb8400828a47e7a61fb1e368241c160e1f070b1582cac115609ab069587dac4a7961fb8400828a42df61dfb0b15822ac1456156b105e59bee2c06160b0ba98764c1546168b0b6687d2c13b63a8d05015f3ee3c065c0313cf5b3ee3e96167ca67dc5d8455c574fbaa1d8280aa9f716030b0585d4c7d761713207d8764c1546168b3ead95d2a81f716030b058260cfdb60c7b0ee58aceaaef71e030b538275c17f20a0b06058318c4edd737b853185d0aa6f716030b059e6d46bda156b05b587dac2c560b2b045585bec2cf61f0734bdc5d4c92f70d130b898a1b2a2f765b50ba9585ee2ea66cc50b565f9ee3f8e0c2705138261c2f0e0a470f6b8795c186e4a7aad3dd09ecc4f56a7b9b018260a94f71e030f8a92c6aa4f70a7d26dd589ee3e2a505aa13dc30043e2a763d3a195b1ee10c61742a63dc7d541412487aaa3dc7e4c6d85647b8b0585a2c192609070b15833ea90f7097d0bf45c1ee6bda156b05b587dac2c560b2b045585bec8c7577bb8b7e82da2af773c21041659eee3ce60ae4a3ddc27ec5b857bbb8f018782c10260a131ad95ceee1452095b0add85eec136a08030f74859f29b77160b32dd85a2aab774e3b1af6596ee1452160b05e58772c136a38f70f748200aa377162b063d8241c50d97ebb8583825ec5b856ebb84e38771c130e17870fe38331c2f625abb8fe88f4bad57716030ff585a8c2df152bb8b018582c122608cb0fa58260c18f60a7b0b3d825ec2c56092b0595822ac11d61feb0b2d8296c16d61f2b0f7c85be46bda76db04da55ceefab6168ab39dc7d5416d1473b8b018260ca9b60c7b0ba9858acbbb5533b8b1487cc42c6a0b690faa85dd2da770bbb30f587eeaea770a290b0587d2c199617530afd8cf1c2e56155b0fdd9796c1369413b863d8241c5b855e3b9af68cf1c9c770b6b0fb582cac1156463b8b3d87c1c5b855a3b8b3e85a2c3b961ffcb91dc58ac2db60cfb0b7d85d4c192609c3261dc7db41199743b9fbe8582aa877160b241d858ac2df64fdb341dc7d2c2ea5483b8483828a42c160a03060194f6c2d165bdb1b6153f6e2c060cfb0b7d8281c554e1752bdedc2c3411995bdb848c82d2cfeb6368d0b7954f6e3b96160ab1edca90c3b9943db8b3e858ac3d755ddb867d8324adbb70a1118b45376e2db609db0b1582cac6d8617bb05015676e130e17a6b4edc580c2b8609130f7c95d6c2c561feabf6dc580c453a160ab76dc2724e8a60c02bb6dc20041452))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16030b0589e0cd57668610ba98570c8e76090b295d5a93e18f609071b268b70cc49f080104fd82cac183616f9343087ae42d7254db0f6c87602f09f160b0b2d826d42f9646b70b8997e3ac09f083d2f879023ccb1d5f8f8b7d8221c5776523733b255e3e12a60cff048e9e43c2e1a1fe7040b8261c3b0e1fc7058b8265c19ae0c6d0436887fc44f60992b2c7d663c16fe798f8b1f95c3ab31f468f2787827dc3e9e08ef0fdf857fc2ffe09df12d59643c8a1e790f3847833fa8d1f0c010f01879dc171e0c6f061f87cfc2d7e08df12d59643c8a1e488f048e8fb04105a1fcd044682134189a27e8a447c24fce11f69d33e748354c4319408f8fd785dbc9e1d5f0f855f82ffc9e1f1f932f075dc3e1a267d46ab87c5b7c12de09bf0fbb8593c2efe08ff12d598c3aa61f27cb12d558c3e14e63aab29075f43e9dae790eae87c30042c520b7104789441aaa1f0ce33a5b9719a8a1f1e1d32335e43e123a24c2ac87c7f9c2c2e0987052387a1c14ae15a721075f83e67fa1fe6af07d46dcc81e1ff70f67827bc3cfe1fff0fbf8777c75566efd05399483e5f7e3d7f2107c30043c0617c518869303e100a0c79043c880aac81f1e030f0599fdc182616130bbf8577c112217c51ff188332ffef1629040282a9c130e1fc7067397faacfef5c032dfb8b7fcc26d5bf786008780cabee16f50f7a826fc15be35ab0be6829cc3fce3eaf050b557de7556611d276b9041c976e61f712d59cbdcf4ee1daeb0fbc30042c521e0305b8823c42c9e1e8f13e585f14100a0c790ba1822cc191a0c5cb97bc30042c1625ab3d3b85b7c2f8a310d04029e19c2eb271d7042f85bc410aa49770b458252c9eee47773e7d832341a7266b70be653dde17a65e7704528aaa4177547778b148782c101634bb2e8987b5c13ae15d704c38761c2f0e1fc70beb8279c3bce0b691bfc9e5de3c960ad50f1a85dd292ef09070583858ac16560a9b044d8baeabcef0bd30b999fcdc114a177d054d8f71c10057a778f01829cce0066c7704058302c11661d750ba1831e410096c778600858a43c061ed704eb8261c3b0e1fc704b38339c2ece0b690f249b80c19ca0879063c830941282174305599be9c2e121f39063a85e92976f0c010f0182104156e1f77043b896ac2f8a310d0402831e42e863ec10b1c833dc136e0c7d04499044aa36f16290f018782c3da609d30ee98203c139e5d3705ef59ade3f420940a35bc582c2d1609070583858ac165616fb0b3d8d934d576175334ed9fb6a996f2e5f125e5d2de5c0654b78515834ac3e56162b0595822ac2df60b0704bd8d9345b8540b7be74833dafe6f1e0304599f3ec2e86084d2f1e85f34148e1e9d0bcb82d72d66f1759045252cde3fc60b7eb99bc7b5c3fe553378600857e410f259370bd2574de10161ed704c387f1c19ce0b69041a8bceaf26f09390691564de2e120940b49bc780c2c861e430efb9c8dac26f0c010f01855643ab20baf2f2487fe2ec6f09db0f66558de154e09a704c38211c2fae1dd71bfc85fcae46f0ccf28a3548de2c0617230ba9508de154e16a704c38761c12ce176705129e99ac86f0855052a856bc155e1dc53c33520de2c16168b0f1985754104a0b24bfebc582c14060c03053e8fdf2efaf0d332bebc582c3efa168b0f2a96f5e1aa60acab5ebc20041452160b067485bc411d20af132898200c136a1d810be594dd42d1608f9056587c4c107149d7927792b5ae3af15e50bf28217ac3af080104e4857243e424406b76bceaaccaf94ed78ff38285c130e08470beb8775cac0d5ad79d559bbf2d5af6b67316b52b5e183a15b0b96bc23e444060924b16bdd25cd7cd42d7a6cb9315cdaae1dbb05dd85eec3f76162b049582cac2e560a2b063d821ac3cd60bab0ad8876c4a6ae77570bd7970caeeaf08010514876a4afce0819376d85b242fca0cc10ff854d5e10020a2905949e15c3e027c86b6abc200414520c0305019a55c165278570f809fd9ad2af160b3d2b85ebc16165c33063d858ac13561ebb0ed8859f4b80e092d232bc79b4e6957a578514876a43c3215b104d5856ac3b56162b049582cac18d65c96a62bc55ac2c5609ab0edd9601c2b6178578514878a48f2e0c03050185ba43b6209ab0ad5876ac2c56092b0595831ac2ad65c96a3cbc28a43b7617bb0fdd858ac1656172b0635879ac17561db10fb492c4a9b2f0801051496a5c2f5e1f011e21876ec2f761fbb0b1582cac2e560c6b0ab5879ac175615b1234b878a43de24b12a34bc28a42c621da8ad4bd70cc47c60c7b0b15876ecb00d62978fde9500a852f1743063c82fe2b92f175b0f358276cf02d7497bc4b827bc157e1fff31f35e25ee12e0cb7053b857dcc7cd7097bf8b831643f5e0cef31f35fc5eae2e177f04b7858fcac2d77178665859f2ae2f081d0bb18558c3bba42e7268b8783c2b1e08cf372385b942fca51672c538323a9a2f5e17044a821bc2fbe173f2e199459c2e2a0c7b2c53858ac18be165b0bf297ce2bc2f46170b37820fc10fe5617a8b39985e2e2a661ca30bd70cc18f60a7b0b3d9751c2c56092b0595859ac16b616db0edd829ac16d60b07050199f9cf02f0801051495f9c3c520c7d06748c70c2d9215e50ec48280415420b0d066655f9e429a0a28b3f3c28a42c1624bd197e56f9e2e220c2eb5f3c5c443b9e1f2f051798f9ea2ce17151d555f79e162a55e70f078563c119e64f4aaf3d679c18b21faf0677993d2b3cf42e726738225410de17df0b9f828fc9a125c3305c3831ec2f0e58a71c72858ac106e0c5f0b2d8dfe4be721ee53ae487d7a85cf1dbf0ebf8a784631a5c32a673d939c2cde7f6704b75939e9a121e8704c387b5ca1ce177f0b1f8eaaaa1cf7f67041f821fc5f557f67ae19831ec2cf6097b0b1582cac115609ab05b587cac693d6b6784cc9659cc6ce53678b88822bac6cf5d6736b385c44181d5d678b8885cdadacf69670b3d82cac16d6171122b3c30bc165e35ecacb3c5c442b9d696792e5970cce2cf17110b175459eea260c00b0b3c287498cd41678bde9ba1afccf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9870ec385e1c2bce09370613820dc16d227dd1bfc820d42eea17550f2587ecc3dfa1fcab8ffc780c777a0aa70b53958dc130e1d8706398295c16ae79370ba151bfe2c521e0b0f4382e1c188e09870bc38291c2bce1ed70613820dc1aae0b6913ee8dfe4df9a08350bf99a3fe2eea1fb30baa8792aa1ff0add0eee87dfc3fc6611d2e0199874cafa420eabbfdff7c2e2a5b7ea3bfc76c4c3ae4ad6adbfc5f14a87e7ebf21bf94dfea2ce083d1d5550dfe92fe0add0eee87dfcae5e611d330e9700ca2fe16ff37b7998fcd3a5497fa63f879b49cfd517f851e878743f1a3aab22879643ccfdd4e7f847e9106c18061dd5209f827543b76179f0eef858acda120a7305158befcdc7e0a3d0fbf531fe10020a290ed4855ac3ad60b6b0b15824ac1656166b054d85b6c3b7617eb04cd8296c1a560c030f369106c3eda0c530bea98efc139209650590856e2c77f08010b4487604eb7e6e3f0fa09e6faeb7f08010ae485b343d8279bf8fbf926fc147a661ca4dfd106c126a0a3d06929e19c16bd7ebf851487f8cdf9a1f7f052b8595c3cae0d570eee8261c3b0e1787052387d1c2bce1ed7049b8309c106e0c471bfc9459cbe7e162b0b6d876ec180608fd0ed482dac16560d2b371f9da6abe7f16290515855ac3d361ddb0f1d88d843fd20b69231f85bfc9c7e6e3f209f9ebf43bbe16290f05820f414e61ff30b998792c15fa0c350bba87f2c17d20a710f7685ec2827f0a29048c83064ddb56e3f9d12820029c7f20af2a2185744cc7f0893068f518fe10020a2904969fb7c3ba20a2d0bd8823f488361fd1060c833b4ddb617211512550fe12ea27dd0fe38309c130e1787055382e1c3cae516737e69680affbf0a290f1485da42f8a6a5f04008777483be16ff063e8daec140617530edd85eecc996162b0595828ac3cd609db1d128200413921ecd05509082ad3bf0c270bc382e1c3cae5167290d5077e2e2a66debf6fc295c3cae09870bc387d1c184e287ab36fc30042c52083d330e9459c92be635f37e68295c2cae1e5704ab8261c3b0e1787042387d1c3dae166705738309c174e08370eb38d64416d237f9318f9106c3bbe16d50f6a85e7c3e6217b11477827443c0a09410bdc87912c6bf7867308e9700cf4ee6a0305af8777c2f3e16f1042a82c943daa2aad0b4d5257e3c060b7513ee87f1c104e0c2704c38761c2f0e1ed70f2b9bf341816577b3e038282ad4bf7eef0f319caacc4bd525f848e90c7ac4bf162904a9857f43fc6096f04df82dfc3eee164f0bbf858fc3cde08ff3b4f855fcd33e17c537e68278c183e0a570b2b8795c1aae09870ec385e1c148e1f47064b8225c2dae0c27048b8311c16d227dd0b169459c9c3e0d1d045885bf4933e17b0b4cfcb9f4d2c1499f86008254c3da20941340085934146a1e350b29877b2ed3f16290f0585f14df9a1715052b8795c1aae09870bc38291c3e8e16c70f738579c3d2e0a370613820dc188e0b6913ee8dfe4a2ce083d1a478a3bc18e217b104e887eb42f5a0bad3d8f82acc2e667976bd8fd3f3414ba16cb0baa87c22e63f1e8d11bf87a7ac63f1e152ff750c7e180217c504488a54414ae1e5706ab8261c2f0e0a470fa38309c188e27dd288fc29c45e427feea08fc7d1c67ba09870f0b878b29c3f0c0105e2829c418e21ed13d0fc34c412815a1f848e87734943f1fe7060b8261c2f0e1fc706638e1eab83f0c01052b8795c1aae09870bc38291c3e8e1fe706138311c3b9a27dd0626829c4ffdf09d104a057fbe106a1e4928ad53fbe17a22235053a82612cfdf0c010f0187f343fce0c17050b8585c130e178704238291c3f8e08a7052b85f5c198e1dd70ad389f74d40637f9063882014181615a10631855e2fddf1715357757bbe3c06084d04e685d0c1166268d05f951bbeddfa1f8d0f0e9bf3ad5df604f0af29edbc3ea61ff70f67827bc157e1e7f05ff87ffc3efe1fdd3b1e9373cc23a5c032d6b9e43c2dfe544304498347c178a6f6f86008780c621a080533b7c58e414723b14bdb7c20f43c16692f3c57935bc18960a4b349b9fabcf34265f13630535be18021e0330b785bd43dea0c3f04df87efc12fe4dcf1ad585f32c2df5e6f0448825bca61d5e6f8b148782c84de7faf0b5e826f42b7a09f70fa7831a42b160b7f2bc79fabc8379426f8f3b82e3c18de16bf0b1f879b4911e646fbc8787f9c2c2e0987052387a1c14ae15a735018314c193d7fafbdd7857bc12de4dcf3c87875bcf36a7eaf24305eebe875e45af0b2793b5cfd5e790f3e748253a875f08ff3ae79fabc3bae0847050b9e43cf9d21efea2d7dfabcc35e1f7734d7ceaacb806611d35018923ac35f5caf3e87902dafd5f160b0edd82eec3f76162b049585cac120e0c870afd90abc6d86168b0f2a8aeec9a0942af8b058242c87b95caf9d5593b5cb806611d3c879f3a4895f6a0314af5e2be18b20ab7048787ebc14de176f067787bbc3cde08910be29f4bc905e572fbc87824743fce0c1704c385e1c3f8e0cc713ee829c413a23882be97c21ec11561d5b1d55990dcb806611d04da9a80c3daa1eaeb497c20042c06702f062c829642cb20ab7048787ebc14de176f067787bbc3cde742f0630960bc2f760b2b060d833e49dae450f3c87855bc1aa65b92ba17c23e418360b2b0bdd96b5cb05f4ed73c87920bef9d2156eb817d32dca96e2e0311be9e73c17ba550eb7e7c58a43d0e158705c38261c3b0e17870ff38225c184e09170ae682da42e1a16fd0458858b413d94dcfb9678782aeb9f1e030f0587b4c13a6080abce7d933c18fa080323678d9343ec60c7b0b3d858ac16560bfb04439e13c160e08553beb51b3e2c16624f0ba985c4c3b9646b6b967c7f9c142e0987042385f5c3bae37f906058282ca99f17b31c775933e10020a293527858ac2cd615eb0ff582a6c2cb616fb05fd8221cbc9e364d0fb1829ec2cf61e7b049582cac2e560a5b05838326cd7ae0ac90b4487604e29e794f049a87ba43caa57d739dd5e53e136a15d5235b829f4b7ad714f8f19834cc3caa0ad9396b826d2bc9f) (ReplayFast.packedGroup 6 0xb690f99875f42d959fa18f0585dd42eaa1e4b0fd9b5e83ef4317b50539b5e8612920ae4cbd0c300410f215f905dc82504113e0d41046285e4d17420a75055994cdb17431603159282b85fb420d5505f78c4946f52ebc104c17f6863c161775061a82d943c961f330ed2736863c0685216050828fc103a86a1043c831e41772089f0462aba85dd420c2f04ccacc84154e09a704c38211c14ae1dd70ba187d0c524a162b0b2d97ce42fcae6a1062f7ba86dd7ab6a0d750c30043c0617d71615820db6d4337f9059e881d5ac41e6a19bfc832cc14e617f2c350c780c3c160805055385a9c3d4e09a704c38761c2f0e08470f438339c14ae17d70bb38779c178e27dd1592856642d8aa4a11bfcb6c843f660c730f2585d0d3e82c720d250c317d71420c2f059ebb20371431ddd057085f94be72165b04ad8556c2c560b2b0b95828ac3cd60bab23bf702878a420c2f04ccacc84154e09a704c38211c2fae1dd71bfc824f452ea0a0b17df85ccd0281c7218baa824e43b4a17650bba76c863c1656370f998792c186a177505528239366430c053684820152c421759044f821e418f20c5f0462880642fca5f3905f78596c3cb6162b04958a49416360b130f8271486dd7ab120c290c30043c061fc706138261c2f0e0aa705c38795c981e0c04d890c780d6c421e8705c38311c130e1787052382a9c3dae083706ab8201418f217430b9e8a5d36c43173d6b10dee6dd90196218f0183014100a3bbd049c831e477d1ba21b71fab204a55a0c2ef510f0f042bca0c5f0faf9bf3414ae09870bd3a088544430bd16110c355448bd822185f782c4c524a089f05dc87f54a855ac218b018341417a20c930fa187b0c2b86e0210faf857943dca0c2f062f83554187217850bd387e9c130e1d870f4385a9c9a120c04f010c780c3f4a97c10617b0f0418be0d55061c85e142f4e1fa704c38761c14ae16a7214b65f0616927a1b050a9baf43e4a1df10568876c4b7ce2e18f5e0cf9442c560c3104d592b5be78315e50f72830bc18be0c910b9e9119b878317e50af897ce42b92397d04ad677075b8217e532436b706d4ce0a28e6e0c271c2b8e09870ec38259c2ece7b18f2e0fa704138e15c704c38761c12ce97410bb391c63d38317c9061487e24189254670508ab3043d0e1f8705aa8261c108e0b670eb39ec63bd833ef7041467b063ba20b5504be8f7ec5d1a54671d888589bad83160313018582bcd83091304c169b06446a091d626061b0618021e030b7a87bd56582081ef560cc3dc71ee58614560df56c5b85f2c18ec6876036583c2c10adf74b063c061e0b04098584c7919c2c185e287c44b43dfcc1a6e785f3379831e030f058304c2c262ec2d660c300473021628c660c30043d0e1d9704a08312411b9e4c18b14a8304a0b5c4c18fa38331c130e17870f438295c182e3c21132f72306b83e3c212b977c3062c560b2b063d8241c8f75e0c18f468588341833c2171c08795c141260acdfa0c2f142ba20984cfa0c780c3c160a570beb85d0c2d661e4adba0c22ed36820abacba0c782c3d0e17d757209519cdd8e175519bf95f433683162b0595831ec120e09fb1e367cd06180216290f018782c2d7a09bd04fb87d3c11de1fbf0aff85ffc2e5e155f04ef8787c15660d550484821743d2e09970acb8261c3b0e0a470f438339c14ae09d7047385e942e720b390ba18250418e6084904bca090302831e030f058295c2fae17430b398792b5c8316290fe38259c16d26ebd051287e24b6960ba4d320c261ce66dc6418b018324c13063aa9067d769062c161f13052a8a3f42d15ca418be8931eb14831dbb0b7db71036483156b05b5858ac165616fb0b3daf10304831ff30fda82b937883ec416e20c280de8820c02f620c76ecfab616036020aa103e883160b0ba987d2cd60d9441852b85f5c784220a4e220c571c3b0e0996fc20c2dd4dd7a28bb0ff96610614e60a4906726a106cdf60982e420d5cec3b75884185249756cc435b0418afd85cac3f762b2ef020c312d40830a4b349b701062c0617bb0fdd82cac2e5609db0afd9f41b5f0316030b0582a0c2d061f5304698334c2da60c8b054587fdc159e1ecf04f782afc3cfe0bff0fff8340c3e060d0b0b85875e54b01e3819e1087c447361c38184d587aec2df6661b0ed885d4cb80e0802d6c0c24742e1a57bac6c0d496c7841f5818bb49fbbb6b030a0b060585ecc56565100d2c0f6204115e0b1529b3ac6037303f181272d9baf5d3030c270bc38795cdf998981a92d8a543e30343a7313d6c6073502ba80e8c0c271c76d28180f0c0d496c7556662740c0c780c138e0bc70be394654130e0847052385f5c134e0bd71bfc83014100a7ffb060571a06180237150f017ea063c3a3e7cdd40c21643c7a627acd40dbf3417c609e3052b8795c1aae09870bc38291c3e8e09c70b9382a9c184e0c47375e85f159901ec81b66d8300359034cfb040073206180216290f1e9d09c185208291ee49ded410420b8904d08dcfc1171d88185a495dfc2dca15e50bf28777c16be50ff4040831858101e081851ea8206b14e7866e040c29cd260180818b148782d72021fe90539a4c042f8a51670f4382e1c188e09870bc38291c2bce1ed70613820dc1aae27dd05b48dfe4df9a0b550bf985dd43e660c350f2564c062f8a1593062985e7c3faa0bb946809bf3414ae542b04c3830e44aa18d01b6849ffdc3d4e563717df82d543f3217870ef98779c2ee9b9018514a10059402fe010ed4855ac2c5616db3b4d87dfc18a6179f0448829cc147a4b08ff00c58a43c161769055985f148dfe51671dde82a9c3d4e563704c385e1c3f661fc70beb8779c3c960b6913ee8dfe42eaa2cc2e500c7f8cdf9a1f7f052b8595c3cae095704c38761c2f0e08470f6b82b9c184e08370eb38dfe4145294010ed498c1c2ad594018b1485da416d2083d318f610062c521e0b0601876ec2f761fbb0b1582cac2e56156b04ed857ec46c217530bb48564c3c260ab30be29a97c3d9a1df5237f9459ce3fe6fcd052b8595c3cae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe431a72db460410520c290600858a43f120c491d559c16b50630bbd1b5d953eb1063160306018280c2f7a1fbd391d8900b40630c010b14829c47f821f4704a08261c10125efcd7e8c2534123a9cd10f8aa36054fa1d7d18f3a8285c6486dbd0d3e8d496c7556265f15219989b77a31e63356b76f46c28e0c28cde8c7e255981ebd18600858a42f8aa6d15ae8a2b450ba217150f2082dc411e2094f0b869e43c102e1d8704cb9743c18ba1e7d04598ce7b6ba30c010f01855643ab21d6f496885fe30ba30c010f01a2b442e2ab6d10b7a87bd42f0217830adf85f34b43e1fe7040b8285c2c2e09870ec38211c148e17d70f938775c2b4e37f917e18282b6da3572f330e9700cc23a44aed368c30042c521d9105c8833dc123a790f1910821c355a30b15042cbea0315a31e0304a18273cae5e1efec968da894f21de2d1b630b534345a31715416870b463bbab350c168c20f47556611d2e019bdbb39a3e0410f057b3462c521e0b04ca876542fde7107052f7534709a2167d0601826ec12560bbac268d0f6c4805f8d18637830fc2c7e093f0be2824f4123a170d041687f9c2c2e590f04c38291c11be1e87052b8569c2bca1ed5188682014136ac6810fca8297b6ea3a0410f0575d462c521e0b04de856f43e9e15ff06348562c16fe093d2bc77ad462c562724d5a8c23f41a31cb518b05876ec2c562eead9a8f1d85a6a35c33123a9b8fbc6a308010b018560414b216590f2c82564156e1eef048085c0c1906c2917928b95442f8a9950f2a8c5b942c2a09150ed7856bce7460855308966546803a8091055782d4d42a217e50af2856bc3b5ee85133d8685474ca269df06a9879b56ca2156f0516b594418c20b4d12f794e1c19d9b651849696e4baca315c904e48222575c1a6518f37822447dde25ef06a989f74446a156f062987abc586a69d2f928c582df922d69177c885a2c3d9608530f5785c55f0a2160b422882abc198aff1105e585994136a1daf0fca87f541772cfe10ad76114790a2f8518bf2857942b5e1daf7428c7f541772cfe0e428c7abcd3be27dd702897cd418c2cce0f028c2a9c3d4e7d8704c385e1c3f6a17d70ef3af043df23160b0485a0244155ea9910b8a826cd0722eb91055a85f942ea679870ad78784d4442156ef5c8c582d1b2217533cc38784c1a9608cb0ab78349417a2c2210ad760e462f4e1fa704c38761c3d0e0a570b539459cdedd8d91846282cd43d5e16650ed787f5417720a7367f0935f58cc2098728b382a9cbe69a9918b058305415e616f3041982f4c1a9615af0ba982454187216c50ed9afc443f4a73a3211b8301418c215c941b0b4583ad23160b0f3787e4c2d16094b4048b6a44155dba91b4ef89f73b5231715051e8eaaccafae291704082f4c2b5e17e5062a83493c5231715051e9f0b385231e637a48bf2462c161f4504e2877142ea61eaf055787c4c6dd5f4918b05aec442ade17150ff19bf3413c60a570f2b8355c130e1787052387d1c154e0c270623b8244155e809114ce782464fba51674c0899ec301230cc532237fc461396160adf88c582c2d161db305a58352c3fa6174b39d185d4c161a0cc5059a87b3419a20a650ba4827a37623160b0f0585c54df9a0a570f2b8355c130e1787052387b5c106e0c471bfc9459d6a220c7d043e9ce8c2d161daf041e87b2c14e64b52da88e00441802160b04a687e4c18a6dee10b4587abc2ea60cc5059a822d4156a0aaf056582f4d34220af30419876cc2b5e1fa5048a83554187242370efc87ee42f72290104a087b442e122b0105b385d9c130e1d870fe38231c4fba2678cd08c5c5413666fcd04f182f8cd3be1665052b89f743b5e098705dc82a9df82328d90efc6f0462c52160b0f05855ac3d3609070b4587b2c3c9608d50bba828d43faa0b690ed785da4e745b8118b15876ecd8c19811860082f4451de0b3104a0880644cf21df8e808c20042c0608f5067a823338023087d165d600463fc61e6efff0ceaacc61e786738eb67f86147a75cef7f0c28a43c52f580e7f0f2f84a2ce1e8705c38261c2f0e0aa70af38309c106e0bf913ee8dfe42eea0b550f5291bfb97c31e0b4b10a1484154e1ea713ee8261c2f0e0ce70beb8779c6ff268ff6d9067786123a170d64606b7861512168944f06378618021fcd041683134900595e18ff1b9786147aaee0d2f0c57342c521e032377832341752174306a49f00353c30c8d1d8a72786737e0870c4f0c200414521dbb0bdd858ac16560a2b0ab5879ac407a1d80df70c24f4ae5ddee18b059b1842e26c840d770c30043c0616f50f7a830fc6b5617157e6079b863d9a16cd04e082a843b01fae1841e9e19b75c30a290be294dfd65c21da90b78856bc107aa080d970c2a2418a61daf0f57829cc3faa0bb91b0f9b42379c308010b01823d419ea0cccd670c20f4c5adcce18b6687db418066edb0edd822242c561e9b04839459c2b0e0b870ec385e1c164e0ae70613820dc2c52160b0f0587e4c2d16094b0f25858d51ec20b690bb49ce8c3b5e161505dc99eeb1ec31f31180c7dd862c06c7610f6685b3415461f6d43b071d862ec64616c3b0c20042c060c032ea39bb6c3b7609830550858ac181a3ef4d9b0c276c2bb60b2b0b9585eec12d68160c1b0c28b4d8c2156d15ce85eeb3ac30c013bc38fbbcbe6a0aa70b5387a9c130e1d870bc387a1c3c8e1e270b4bac58412820b310bdc85ec44e7e23e90b428b1c362c30a3936ed7458614520c7d0fb487ab342c317590f8270586127a763cc0b0eb7041805fe61a1d3b86037cc3ac81256b779861962273ecf30c7d1c4bdeae6184c38295cdf998e61d6409275becc36e3f18e16d9862c061dbf14f08c6341305a661844887dfb8cc3158721be87e1bf4c31fe337e6828fc14ae16570f2b8355c103a1ddd04c38761c2f0e0a47055382d9c2bce0a3705738309c106e0c471bfca518418bed46113ee8ac93a8c316c55c5065186180216290f05a5e843bf217590f1c830e412820bef06628ac243c2608930f1fbde853f4215b5061a820d43c96) (ReplayFast.packedGroup 6 0x16030501ac10414fa17532c30896c3549316290fa38331c130e17870fe38771c6985e249e7c49e6d50892091d4a24abf443c061e0b04e98574db0920b150be283135d7122420ca24c27443e2a17c50f0494b6b08931eff69c47e12613a2411f0538761261802938904a0bbe243d0dc8498ff38305c130e17870f4387f1c198ec308d024c58a43fce0a1704c38211c3f8e0bc71a617be263e2a3464d7c4e3e259f1379b54e6863e26b4f608ff3cda87bfcae5ed7d13c8769e26183e0bc505e89baebf7133ec11dcf87f33b713b5810f0566e26a50e160af5c4c261d1981ab89860087d1c3fce0a710fe087733a7130b1544c064e2618929bd0f1c4cc434154e1ea704d38261c2f0e08470fe38331c178e23c0e6c4c5f1555a18d898f018782c16928509056e8777413ba1eb15b78b46241a861f8b04258203c11fe17c5044887f8cf36a8ad0e8c4c58a43c161e6d2d039e6d539a2ed097b4485af413ee1fbf0b8a92cdca61ed750fb44fbc242c9e09bf0fbb858fc2afe66172b0b85c542f8a495f444482f8cdf9a0a570f2b8261c2f0e1f47068b8235c184e09170f16bb224183e0bd12d5d8a3bbd9130c010514858a412a60d051b76876a57c121fe90401bab0416d21dbd04a58774413260c530bd89cc7c2cd98889bcc7a8b45ffc2611d2e01beb84183e6a030f2f87a7c3f2a1ed51f828ce73de13f3090f3b82e3c187e093f0b8a87f8c2f8a08913c8787f9c2c2e0987052387a1c14ae15a77a849a80d7a1217eef984c5c543fc6aee12987baf43c6130b690b7e9267b8613162905389387c5a75bd09864f8ce749d7af8d0f684c25bc5bfe1fe30be2ad743ea130c010f0182014cede0c04f284e48c42ea5a5098b2d899f42ab58509d484a70c5146279870501831f5c5a1a909f7048b9f46dda0a0306018cd0d4212be08f084c7f8c3eeda109b71f9059de88296f17a786f826145208fd5b78876a3dc13b3f14e68bd8242f8a9a08fb04c30043c0616f50f7a827d416ee0c4f061f87efc2b7eaff1040f66827541209b762046a82618021e034604855643ab20b590eb7825bc5bfe1fe30b8a82f443ff220ff0f53829d42f0e0cc7111a630262c52f0090b34879a44f96e4098b2787f8d81e1c4098f0f85fbc163e170f050f85abc183e525f0448afb831013d67105e77c02618021e0363f885bd43dea09f505bb829bc187e1fbf0adfabfc5ace21e2ed7f8ecfc4137e0bc505e8824746b561fe305e69f83d5d61c7f18600858a5d3e21d9105c882adc19ee99f105e2acfc54be21f76d9f8ec8c5ebe26e3f0515834ac2c560b2b0edd85bed59e20b0705019ff5c2ea609136a687d7c72de2acf17a78858ac18f6bc40d2f8c2244123a0871066385e1c182e2fbcccf8f59c43e6de9f185e2b45c5fee2d8f16d7885c742c06160b2d03ac10414060c030ba98772c11fa1f6d04898270c9bb608cd6a68adbc62ed2625f77f065bc78082b24105018300de8829dc15d78ce5f413f5daf1851785cbc3e5e8af1041ea63c315e316032d03ac104180617530fbe823f43eda09c306299376c119a092f0ff19111b59e31dbb0b7dba3c41405f4f1840085bec13f632db0b1582cac140208e1063d8276c6f21d8f1c478addc331e30caf2b0b7a3c62c1617530fa5bb9c311e3160b0fdd9b4ec2e5615fb0ba987d2ddc61c0f1849ebaf4301e36e3f0b667fdc6100216030fd785dbc19de09010b818573df6e2b77185018300c2c16b0410fbe85d4c3e96647afdb8c582c3b760bbb0bdd87eec10f66d3b0b15824ac1656172b0455855ac3d361ddb0f1d82cec3ff609070f55833ac1636169b0bad830ec190e1e6b04ed8581c2bf61d5b71a885d4c1a960a29047e87db4163a1da90bb498a5cf7b66a5ee8b8c2d25ace21faf0bb7833bc3dde0b152cb3a79c3bce37a1b5b38679c6187ae330f738d91ec2c16090b0ee59b4ec1805b6718f1eb90c3ace30c3d4538659c618021e870533825042f721744fd38c5e9c3f4e09870ec38295c2d4e6fcd0602629c6180216297c38a01c418820a4104b4855a43bee080f04db85c443b8aec71e638821644901cc718fa38331c158e09870bc38291c14ae17d70aeb9bf3494f5f8718600858a42c821e4105b885dc42cd21e6906678273c2e1e1f150b8887f243b8aa230c038eaec5d36208ef0fdf857fc2ffe1e1f067f87c542e2208594dd8a54c5e682155f0fd28355412120ab36dd8f370418519bb1f2d8b1ac416fdabb18b148782c132a0b950637830fc3e7e16bf049f85fbc2e221f1562d89efec2ea61e1305e282f443b0a17a704c38295cdf9a8390f2d8c2164178aa6c0e2d8c21652a620a5f0484830a4c4caecd0f4d8c30043c06bab10b7a857d43e2a17114360826fc10b2c6b12d03a54c41406165f0ede824250d61aeb185388231c3b0e0b170536831b43c261dbd1b5d85d4b8d635a07441861ac61852c4410fce6eac618021e037c58855643ab20b590eb785abc2e221f150b1482164178a0bd10efc82a9c2d4e1ea704d38261c3b0e1787042387f1c3f4e0cc705e38a3bc130a0829058c99cebf163171d4a9885c44162a17c54d98821656162f0b1848fb8cc3616390b1057fb8cc321630bd14058824243abee330c058c30042c520c2904e38571c3b8e09870ec385e1c3d0e1fc70f238789c198eca410bd882da41a620941051cb830336631e030f0587b4c3ba60b1f0baf82164121252653d3378cc618021629330ea88c410b2627b2c8d820a418526fcd0f048795c1282178705c4902b32a630a290b018582cb40eb04105018300c2ea61f4b42688e87c3b960ce90f749ff5cc8f6162b05838570c3d860a9b059587c94114a089b57187b8c6b40e0a02d718c7b941049ce318ef29861b1c63160b0b9d85bed0c6217530bde8352c1939c631b7e6960030c6316030b9d833ec2df61753064987b0c13860a9cc518c2ef538620a02d918cd7f4dc7e8230c918c580c92f6160ad118c271d5cc2d180c118c5b75506268074418770c7ad821752ce18c580c2c161dbb0fdd858ac2e560c7b0483857ecd2f5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad4c98cc5f15c711e31985148582c192a0a950b4a87a541652088b15927b467359215ecd68cc2164b4f5cd198fa38eda43c061f47066382b1c130e1787052385f5c2bae4b1adc8cc302c1416087313b77a46614e608e4d48cc35559b81c91984a685c55d4328619470cbf865e431e119e70c820f4b8063aab7a847f8663e8a08c5066282a7c3fde5f35670cc20f4c2398e198630af3842db6162b0ab5ac864156ab36138b36186615ba1ddd0b17a2864cc2e4d08f50cc26642c5e7167450cc2cf5e301f219c90cac86618c2083d5de864866107a3aab308e9700cd406bbe8fe0cc30043c0681817218830a410521fc7041394404189209870ec38560c12820aa70653be06610423a4cdc0cc582c2dba5c33063d859ecba8e162b059587df43b760b0739c385a2b40330a290b059efec2ea697e90f8987e4c2d1609070b15876ec14060c030fde885332fd317530f899de434fd3dbe9041f821fc2cfeb3a8ddf4c314c153ddbe9f9f487ebc19de1eef59d472fa6a23e0c00c5f4d30ec1805f3e986008780c3c16cae905218204c18260a130b098292c2bee08cf0ec187e0c13169cd11d949596c138e15c70ee38261c3b0e17870f4387f1c3c8e1f2704cb8331d35d2a5097614abba43abeeee904a0822e454821df90aef85ee4acba1ed505cf7bba613a293a8d774c30042c5209094f6082acc16d2c6e904a082745a751c6e99790834c42f620bad0bd68297335d31e6305718ce2c4be5cae98600858a43c16ad690f31bf5a42b2a1d95053b8563c2d7e086951b4858fcb86617630471831ec2cf61e7b04bd858ac1656172b04559e71c1a360a9b0b2d82fec3c360b07064d87cac14be1f955834a5da4138e1dc705e3ba9a4130e1787042387a1c168e0cc704d39a80c2f62b7698402856842d6197698600830a410520cf10f048312414920941046f87a1c3dca565d04c3920dc3daa39410f898581542c1a36986009e43c123aeac8feb4d596c2f8e0a4705eb9d73cf1b9ad698f018782c2bfaa509173ea39a504d209d30ae98212c2d9e084305c59596d265209c70ee38261c2f0e17e70ecb8215c198e35913733bb0a4189216fb0fae858ac2efa09fd040187fa4a8f58e698400828a42d220991761485bec3df6162b04958dbdc16361f130b2a83213d4d309c70ee38261c2f0e0ce70663a6105fe5208df064fb09a63daa565cc134c58a43c16b3a90aca87655d8526fcd27e385bec3df60a5f0b15824ac14360c7b048382c6dd0d208df0524b7b053081e8698b018582cacba1ed50aeab82a360d30c010428827451f520941183087a1c14920987046f8e504acba17590f6a8b9331f5308010b058788418921d81041482764138e0a850b828261c3e261605067385a2c17aa98412b2e8237b6753a2312b2d74ea63d1a2d8cc9d4c7a343c1216210bac8314d9851fda9eed4824fdc661dda9ead485875eb5217ef05e8a798414e1f5a99dc09736cacb5d5a9d794a56a62c526fcd7198821a42fde0bd14954a79843d0e15874d5485ec3935316290f0585af43d7a09bd0ade857fc2ffe0c690b9782164f36a0cff0f8ab2ca413bed4a90f0f82f1417a2af297154858753cc26fcd0bd8a4aa43d0e15874d54c261c3b0e09c7055385d1c10525f35062485ac32553bf29060078aa618020a710fa38231c198e09870ec385e1c3d0e0b170ee3831b410521e8d2dd9752a74a1216030b05abca50e526fcd0f6a85754df8eec290b7d87bec2c56092b050d831ec120e0b1b7054c58142d1680910aec8cd83fe53161d1a1a6fca7ea1209a7042382f1dce51af2986008295c1aae098705238271c188ee7298614820a43c125bb2c394f2ca413be565d0aaf9bf1c121239b137e672ca614e60a49041487d746f3e09c6c994c58a4129abd29769487ea5d052172ede94c58a42f52e82905177b4a7aa520caf0f979e6d41a5e17c54ef0754a62c5208594de482ea5625279b54e6887c55525289295b148287b5253091d4714724a6178ac308c494c2f142ba2e128d894c341534521f154f14784a614e20cc70bc38771c185208290624a80c33c5386293cdaa73456c528e298adf87bfdc981b6298ee88282412fa52db0614831d44bf5862984df823fc2efecac92d3d668a612de1f150504830a42b8e1dc70ec385e1c3c4e0cc73cda875bc123a1dd104be829c418ea17e8f614c5d4c1626c428e614c5bec3df6162b04958286c1636160540488dbdb885317530f89be0a63f26b82985c99fb6bb0530a2943248a9ebd0530c010b148780d37920a410ec882e443f221df7040787ddc10b2dbc9048e87ec43e8e08c706638261c3b0e1787052b82c5c182ebbc90b868773414da084d1e0c6ef27f7121e02ede4de6d419ed9bc98600858a5cb921e4105b885dc4199e09cf0b2782164179209c705e38261c108e0a57050bab604f36a094ee6e4c780dc70237f90fe68fb04d8f60c0af2e4c58a43c169cc90b5e87af4137a15bd0fdf857fc2b160b7f042c9e6d419fe091d0f8a8780c12a6170d4358878258d92d6c904c387f9c1a2e08d70416821b410460992eb64c30043d0e1d971bbe825038d930bc5111a82f44118e331f063666b267eb21f16f564cc58466423282e564c30042f8a6c1b37e68278c17c63b29052b8f724ef6a098705c085c9c11719cc9d1a4830fc3e7e16bf0b1f821643e2aa4c9048e9e6d4127da4c9c464820a4138e0bc704c38211c3d0e0a57050b8f0851bc188c9862485f1418021e037da4821343f1a79b5049fb5d2412821e8706238261c148e1fe706ab85d0c78423ec0eba4c780c62c2f84904e88208c6ed20a70fda4c3005e69209870f43825043c120a8d31ed830a3e6930c010ff3aae243f9a2c0d04a068d26180216290f0182165129216f50f7a857d4137ea9490ee687f9c182ea04904c385e1c3cea1fc70ecb8331c18e20b69044cba5263f12175cd4a4c2474f36a15bec4a4ebe25c49208ff0bbf9e6d42afe1f152d039596c138e09870514858a43f8e0b690ff487e241052a7891b76add043b52864904b99e8e30c93) (ReplayFast.packedGroup 6 0x15c904e485f0c3fe21d89063283493f9f316d904526f3e6883af4f8ee7cc5cdc13121f15042c9d96c2aca1fb6fa7cc200414521753773cbb5e415321e9904cc832d56ef2f7191f5d859c43ce21571059b8783c2b1e1f8f05a78233c2d9e0c0f0f8a82cf455a20c7b0b1582a6c17f61e3347bcc2c95c9320c8edbbcf8de5cef277911af679de610021e015dbca2de515821dbaddbcf426478da09070b1582d6c2db6e278c5bcc580c13868ac10b6d87aedb4f1e3798b05831ec2cf6162b059587aec3b760b072d1d7b5e6a9f6a579063d859ec2c560b2b0b2d876ec160e4dbad2bccb70d8af30a29048382c1c3e0e162b0595822ac2cd61ebb0edd834ac3ed60a030b3e824a5ecc2d82940bcf59c510121e2f0ee78283d8fe1ee7985148582c1a521f930b458241c2c5616db0f5d876ed705216031f5d8270db4f3167d046687db43ff9aa7984e58328cfdb58a798be2bc9e6b7ce0b151592749e7cdc20800c93cc5c45b771e2798b018260c161a0aa304667f1e62c160a03060182d2c2b96168ad63cecd85eec1cc79af9a9a8942f99f4798400828a43ce209710f648303b48f31df9623cc2a9c2d4e09870ec3a2c643f4e1f555fa06a1e6180216290ec882e442f221df704db876dc112217b10fa38231c130e1d8705338295c3f4e29511cdf876d410ea1e4504fc82613cf7367a70bdb8a54418720a572ced82613b7730c010f0187dd42dea1ef504fa857d4168615770fc7829bc18fe097f0bc085e0c2fdaa0390fa282314198a1eb5059a822d4156a169f040f82c5410b20c3d0514858a42c1615fd04b9b58e54092aa4951cc9d96c15bec8b90adf82f45c87217b10fe887cc416d21fc704138289c130e1d8705238271c154e15e7068b87b5c172e0c57061b820a4185237f9571c822242efa155d04fe87fcc3d96163505e982e742eea166d0f428784c3bf20cb9425c8200c1726e4b9059582dac3dd60b07068c8cb0bc973159b0603826cc2ac984b98edd82eec2c56092b05758dbdc190e9e38e45cc28a412a615fd0496b04e410a2d1397b4c820a418521fc704138289c11120cf104c38761c148e0c970f4b82e5c186e1e6d068e831c43fa2f539499c8200c3b760bbb0b15824ac2ad60aeb067583465627193398b058782c3b7a087d0bce85ccc3c961ecb14e585a2c1a320d07049585babea730a290b058782c2efa1f7d047e82d742f661e4b04a585a2c120e1f070b15822ac11d61f6b589ce84e43b51d13984e39d26c130e9438d09cc31f413d1c1398b1485ec419621f3110da882bb3c730d191b6182b2b5c731e0b05aebe1642f6616930f25758e63eaa15d17d1cac0e412a615fd6d1c7e8e63fc6e2390be6768e614120c2904e38771c130e17870fe38331c2d2ede611397788e63fce0c170b0b8261c2f0e0a470fe385f5c198e1de70ad389cfc6ff208050b2285dd328731fc7481c790e63c16ff290b0ebee643e8e08c755248294c130e1d870beb82c5d6fb1f039b75ebda6360730a0904bea1ac3207316293bddbd96340731f150f1e82165efb1ffd9ad0397fed5902c3810b15855ac18f627c347307df662fda97d8dbecc792c3afa0c6ccbecc580d36b21e632ccd82b7d51b29cd979ec824b4e6967ce90461bad443b75f3d985148582c2b7efcc104df970cd70320c7b0b3d858ac16564455054d8596c3d761dbb05b582c1c2cbe1ee50be2a5b6410061f7d047e85a2c3b52094b062a85da4136ad2d90f6a8261c2d3e09c70b9382a9c1852f6991886833c4144e1759045c82294148e0bd105e9830dc6ff277e2cb6cc582c3b7a86b1067882825a5b20987055387a5c621a179d0bac82f4c114a527b3b8b74b662c521e0b0fe385f5decb20b697b4c87bf471de5194ce6cc782df98209bf2e19831ec2c561dbb4ccc87f1c104e0a2704c38761c148e1ed705cb830dd83326dc8d46cc5cd42d6a35ed0eb582dac12560b2b04cd859ecb86609bf0be285f343fce0a170b0b8261c108e0a470beb82f1c3bae15a71bfc820a4181608057dacc22243d660cb90ab266d66a6f615bf383da6e64b40eca590b7d87bec2bf6162b049585cac18f6090706758556db2b21dbd4358824242cbe36f70b058242c199636c3062985a7cecb60adf0f729ae53b2b3160b04a98200cf61a177d0fbe85da59652168b04a587955ccb2f65904c38271c11ae0c297b4c8264c19e2f8590428827a3ecb316290fe38765dd2920b68f32cc580c1726098304899541417a60a330b2f824241aaadbb0e52cc782c2ea6ec290f0987e4c18a6081f453885a7cecb60adf502c8200c2efa0bd17c2cbda64138e15c704c38761c3b2e17d704cb82d75fd32337efc2cc782c3f8e082705138261c3b0e0a47068b82e5c186e166d05ae879f466fda05985148580c2c161dbd0fa5877f50d62d0990b45bab0419e209090ae187b0c120e1ee90b2f858ac3dca3eeafdccc32c42c3aed19558c66e66b40ec3990bde8280c2dba09bf6acc9ec342ed2a04951ccc7f8c2f99c3998b0587e4c2d1609070b1585bec2ea61e134acc8280c2dba09bf6accfb0a50d8195998edebe664137e16dd500ca20c3f333091d0ee689ff410d999998f05bda64138e15c704c38761c3b2e17d704cbbfa643c96c199857e85ecc16b9fe998b1485ccc2f3a1dbd0abe8200c16d2177d74a47da666ec21628db4cc29cde932630ecb4cc5c54cc2e9e6134efb8465861209e337e68295c2cae1e5704c38761c2f0e08970b6b82e9c122e162d564c85cc411620cb105d888064120a32b8d64cc58a42f62273f71847d266df9a4fcd052b830ad4c81e499848482acd1082e5c0c24cc24bc3e6e0c0f05078773c3c5e25cb4994722662e268f18c44cc5c4c10fa517ad84cc5e656251d099e3208764cc8f5e0998400828a42d221e9104d87fc661452160b0b4a87a54131e0b290445b36831e331e6d2cbe7dc666bda156b05b587dac2c560b2b045585bec2cf61f07658c76c66167a8840cd8cd8a1dda51eb1984ea959735633161d1e1a72c663fdae508c58cc58a43f8e3ff8d98cc2acc2e66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97a50b88b0e94145d97a58b88bf695874a172f0f178773c141e1f370b8a9459c3d0e0b8706238261c2f0e0a470f6b820dc1aaedda4e1d2eb695074b0b9337237f6962d9eada50657776971b4aada50467bd6935b4b16034ad2ab1e31b4b1f2f7ad2dbf34107a28aaead2c78f4b03995a585c99a9ebcb4b0a2b0ab59b8fd58f185a58b01821f4ea0a0a02ecd2c32c5934999a5843e85c4c7b560a02e4d2c58a53cc2de610bd882da43da20a356f5282a9cfb0e09870529a59c3bd4b0c012f9a9bf3413c60be306abbf044148e17b93b1365a962e2a69df5d48820f4ac2e9e615d52c254c2bfa083d330eb84652d32c92937e68347414ae0987064b78a963bf2083d6152c2a9c134e0987042387f1c178ef698f652c3004169e08cf0b6787c3c161e9d613d0da7984df9a09e305f18295c1aae098705238591c2c4e0aa7064b8311d62c22ecb7e08642963c7a08590b88a0293814b6e5d6f38602975e526fcd5f92e4aa469125f34cf92c780c3c16bb2504098584c123e0b9f0f1e9596c2b8e749b0ec3857443f4e2a8cdd92c78f5664a525b1d9482c7c3bde6fcd1d559a80b664b162904a9857f43c7ade710fcf9596c3b8e749b0bc382ea496968928d692c5bdc2bee17f76f3887adb6a4b0b770fdfa49e32a4bb8297c92858ac3b7653db06017e4962c060c7b148d7649610020a2970a287acd884a0c81054885a4413221591069b832dc14ee15770b7b857dc2fee16010580834a58c4a8dc50b018582c12160ca304c1a509414f5c6258b018582c1206e42546128242c129609130ba987bec2bf6092b0b958321c3f76c78550a2ac814153209990acc85cdc3e2a0b3d7882bcc13184b160b04e585a2c1a0e94258495938cbc84b0d1305fa985eb884b08010514b8d142ce21e7104b8855c43ae20b370f078563c3f1e0b4f046785b3c3c021701049487ca5798a0a9904cc856642e6a0cb5060787c556b8a8dc54de2824b47d760d130b7d858ac2ad61e6d38a566f17a78a160b0ba982c4c1396b7792b9da18c3a78b160b0b7d87bec2bf6162b049585cac120e09bb0fdd85a2c2b9640db0ffe637162c06aa790b056d7162c06160b0485ae815d58a16fb0f7d827ec2bf6162b049582cac2e561e9b063d87fec3d560b1b061d82aac3f76aec50b89a261413061ea30b66875e42dc1aec58468beb1412260b3d536282c3c178a1711719869b162c060a85066cb47e3f58b160304c18268c14ca15b2f562c580c2c1617530b8987d2c12260ca304c1831ec2c561dbb6522ba8143ff9bcc58b018582d3e8a17532a7d8272c1946a4c5048987c4c13063aa95678693162c16168b3f6d8241c1626162b4318b15e3d18b16030b05a83142d167edb04838270c2c5616db0f66683162c161f4b5d028244c140668075f8267d162c1616fb0f7d827ec2bf6162b049582cac2e5609070b4d879ac3f76fc797a3c8300c3e2a15cb0b45b1e14164a0b3d064782acdf0826c1af1a2f15155a8a16fb0afd8daec2c56172b2a039941c4219ad458b0185d4ca9f60ca355228b9f416261f134dc48300b8a8b16030b0585a646bda0b6b0fb58272c19460b2b04558cf1c2cf61f07150185d4bc28b171d7122685162f7a6386e0a2c582c2df6162b1b7b8242c2f7ac78506198244caa098e4586008780c3dea09f50afa82ddc3f7e0c7f04bf85e042f06a0390f17669163b921e3d51186a9171b128178e522c5bed1c621f130ba96c9162c06160b28dd85b6bc48b080105148582d79f2090b04a5a2a142ce21e7104b8855c4166e1e0f0ac787e3c169e08cf0b6787805740ae1850ba985bec3df609fb0afd858ac12560b2b0b9587a6c18f6169b0f3587eec633a1f4363c2a961416960b250647834554f0a0c03054c82664107ae499060769e162efabb84e3c2c582c196a0ccb05016ee162c16a5850ede82d2c17fa0b257a3c8323c3e2a0b3d048482acd5b0a1ecd0efa829743d2e0987360d87f1cdd79ad8586309119c3c064fcd0ba1821cc3b467247724c696161406550504cc85cd414660c0f0f328323c3e2adb190b476261610fa0bf50ffe832b412da08ccf0c2c244c2e2616030b05aba157e0a0a030fa5898d42ea5ae858b0582a6413320cb5060787c54167a9a0560428582c3df615fb049585cac2d361fbb0ffe82d2d1ef18a85d90282a642d321e9904cc856642e6a0cb52f1d820041452160b054885a4413221591069b832dc14ee15770b7b857dc2fee1601058085cdc3e2a0b3d444cbc415e60ae08504ed82cac2f7609fb341d87ff3c10b160b4782b02162ea61f4b0ffeafc163b760bbb0b15824ac18f6175b713c63c162c0616fb0f7d858ac12560c6b0f4d831ec2eb60983058685e4c119a1ecd0adb8568c18c2dcf8f982c580c2c1609130ba987bec13f615fb049582cac2e56086b058d85a6c155609db0fdd85fc4190a1ffd0f5b82d2db20a1ecd0be182294d8360bb6ec82c31842dc2fcf905db824241566c604f882c580c17fafa05048985d4c3df609fb2a82824ac16560bd305198770c17860b1b04ed82edd01221ecd048487adc18c2c6058614b6c655231fa05cd02ae8162db6f0c104ed66817e40aea05a09d858ac16b60b0d261d7c8164c6a1602d902e48153862271cc902ff0151b12540740bc8b9f41405fc058400828a41522169104c8834dc196e0a770abb85bdc2bee17f70b0082c041a5208a9047baffe418061dbb05dd85eec3f76162b049582cac2e560c7b0bad8276c2bf617530489b89e37ff316030bbeb9fe43b761fbb0b1585cac18f615fb05c9b9b042ea5e7f98b018582c14061f4b05a58332c2ea616fb0f7d827ec2bf61dfb0b15824ac1656172b0455831ac18f6086b058d85a6c15561e6b04ed8556c2f560c8504dab82643d6e16d505e282e4c13061e6d041eb87e42e6e17f10f8a82165c9320bb7045285b65a3f317c30b7087b33c3f31e0b04a9bcbe418c2171534efaea44cc2e7c2d708ca798413e615f304f19bf3414ae16570f2b8261c3b0e1787055385b5c126e08374c088792c3ca61fcaf97cc580c3d9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d37e69987414ae1e5704c385e1c138e0c27375e9b06dd9020c8f0f7285a3b1c6b16030b0585d4ca9f6a0c57d1a8240d808221bb74627e8d62c0640fb59229141b346bf7d5651a82e4d6cc1ca3585148582d206a0c616c1a822542d2a1e950b3b8763c10de1fdf069f85cfc197e0b2905858222d486a15e50faf85f15f4c2ff18d21ac580c185eb83510ceab203706b0859453c760d79faae834cc1aed4943c5de835d522953ed386216fb1b5d8300c2c56a954c81ac580d5faa0c030edd85eec2c560b2b063d8276c8a0e0982d7ead8c1d50c9cfd59b768b9f5b051f7d585148580c2c1682d56020875e453c20a030601b775416268e950ba987a542df61efb04fd987ec2c56092b0595b00443d560b1b04eda6d543d99ddd585148580c2c16a2d5044a85a543d2a16770ec7821bc3fbe0d3f0b9f832fc16520b0b044582fbc3b8acad50ba98faec3c2609c30ac9878fc3d9a16db0f6d8276c2bb6162b049582cac2e560a2b0ffd87aac2d3609bb057d876ac2f361e070b3eb38c411daac215f30ba884185e0859793c72b56100216fb04fd858ac16560a2b04edbae5345aba9550b15a290305ab16290b0583185e1aa1d69044a879dc171e0c6f061f82cfc3e7e16bf46c4828bd31aaaa452a7da70c443763dbacc6ae94242f8a5187042cabca504d1f0d585148582d46aa0b130ba985bec2bf6162b0b95828ac2ad61fbb371f8a78516aad8290b4a87a542cee1d8f0437834fc2e7e0cbf05948222c2f8aba20cdaac5f0c181a0a850b748234316ab0c010f0185bd416860c4f0fefa391346ab0c010f01b35542dea0b43062787f7c2f7e8d89472273557fcaa16fb0afd858ac2e560a2b0fdd8a78414060c0354aa859dc3b1e086f069fb255352abc0115522725561452160b0b4a87a542e7e0cbf05948222c17de1dc55d107f9562c0617531f5d8270d4caad655552287cf42e9e1f6f432a759563b1e086f069fa19534cab16770f7baa9130cab0a290b05a0955548a16950f4a85cfc197e0b29044585f1574420a2b0b1585b6c3b768be8c12ac28a413fe1dff0b94832a453c21dbb0b15828ac2ad60c7b51ca751561452160b04b9ab6543e7a08bd065e82bdc3dee0d4f0ba787dbc167e17bf04ff877fc2e520ca90ffe876ec2f761fbb0b1582cac2e560a2b0ab5831ec13b615fb45ca87d14198a37010b8aaea44633a9b9506309b8fdbce20b2ecdcac2005d72b16cd0f6683035e5818b958b0185d4c2e2aa3950b66b01047121a39586309b8fc165e08590be2bb655bce23700f6cac96c42c05ad9585148580c2c16f495044a83254152a16950f4a831dc2cee098f0ec7821bc3fbe0d3f0b9f832fc1652088b634a83315152a0c2f574a826d42cb6155b0b1585cac18f615fb1ad86ba5615321599453c63a562c060b130ba98ac2413f617c305959d8db8d2b0bef4e4aa2a54185e1f150f1e87714f4366ebd605262a56133209b50b2d8256c2c560b2b0515879ac13b66e3f0ae4b49e413919c958fa285b142e2aba91580ab8c63e92bd9250fa282314198a1eb5045ab2b95412a0a770f3b8563c171e0c6f061f87cfc2d7e17ef064f85c55214ad615051768257422a0b490f8ab9c557e2b0c010f01855643ab20b590b5b8343c11de16af04d785c4548f1e7158600858a42e220859648aad495c22aab150548ab493562bb91504968344c2c52083d618a855a43bee080f763870c562c161e6d363087e4d3e4a1dbb05dd857fc2ffe162b0495abca4120e0c8737e685a2cdf8e087d051982b2b722b0c010b1485c4410b2ad65648ac790416e217710f348333c139e9a44f08ac2cddd949a115c70aab8553c2ad6150f178283d2c299e15869b855dd2c29ae158b3887e3d2c298e15865b8783c3b9ed615f60aa0f932c2bd4150496a68543e5e172f065782f3c3e6e96a4cd0ac20041452160b560abb0543ce209717a3c9b14c2cd61e6b043e858ac165609070bdd886ec2d15ec15dc08b9693582b0a910b7b857dc2fee96a50f5b750562e2ad7e55c0a87cbc195e0bcf0f9ba2053702bd01541f282a442bee17f70f5ba20577522a7e5580af0394a2cdd0158400828a412e20b37046785b3c161ef4795d48825ad4fca172b06308576c2d9a1f6d376d75f962dee0b4f41f285cbb4fcb162965f287cbc195e17cf05e7834bcd3be9e6162f272f9767ca17f70b67a0f9367cb9ee541f28233c161e69df4f30a579307cb0a2972d2ae7942c5616db0edd8280c18061f6d053e823f4410280f0caf2c58a43e1e1e4f62f2ca3bd0bcbc1e50f9899ceb73cb160b72d2858ac2cd61ebb0edd8280c18063c430fbe859f42d1628437b307079618021629059887cc575ca0b68cf72c30042c5215f70adb87adc11ee0bd134efa79842f620b310f9882da43eaabae5f572828e44432dea4f572fe9c591cabf40e572c30042c52952542d2a3d9415220d37065b829dc2aee16f70afb85fdc2b6e1eb7047b85c55752269df05e8b0394a2ce9e610bd882cc43e62094105b4828e43eaafa7104c2b2396148a0c450efc87a9cfb0e178704158779ca675c0e58f4382e1c188e09870bc38291c3dae083706abbd6931ecb16290f36a3e95e4ca0b490f8abcd943ad21e7705c7831bc187e1f3f0b5f824fc10b21e3d6ad47cd9610b20c010b14ab5942c821e4105b885dc43cd20ccf04e787724107aa230d6b2c30042c52b52562b2831042ad21df704079c61dd8e1c56586008780dd2ca15590eac823bdc549e9658f05b79943f161eff058f87e7c107a0bd14058828243c12aa496c2482cc42f61de65841ea39942bfe1e1f40528767b1ccbf0b106008780c3c16de710b0982bfc173e0bd12b2da02c4138e0a090f048261c3d0e2ecb458c7c996145216290b01b419590ca1f2f0b97878bc195e17cf05e78773c1a5e0c0f050787cdc2e2a69df4f308a3bc3e620b690bb4aa1942c561dbb0601823f52b4a1da8d432ca8d42c05c865e1d282385074a806572d2741962b1e0a2f56d2b969411c28065b71f858ac3e563c8305ad85b6c1156097b713c63e9618c2) (ReplayFast.packedGroup 6 0x385f194f8323443fdc34d85a4a3935229a1f450462833143b3e1e1f587a97cd5072208590414830a4154e09a704c38211c3bae0c010f018e17c1892d6c9194f8806417820c211affb31e3229ba14d0ff6b5d43429bd7510be282164125a1e6d2cbe8224c3c3ec64d0426a47d31c9b16990f4c832d43d6a578f0ff6a993796eaf718e326e6934130ed6c90546b11342f999a4d8f018271c154e1fe70be683234151abc4d0ba1ad135abea08050484855d41851bc4d86008595c1aae1d87052382e5c188e5bb30bae6d13618021e03053c8318c57560940e226c7f9c102e09870ec3b5b24132e1e090fce6a136178aab18e426c7f54da120bb905538d61c3ec9904d861c835542b4a66890602601362c521f2f058aa4a34acb609c70ae38771c130e1d870bc387f1c14ce1fa70663b0c25371a1f3105d8b4b0416d19b8d8b148e3fd7981ab8dd9c69b1842f76ade112be6ce3610020a293630876ec177617bb0b15824ac16560a2b0ab582bac19d61e6b62c682a242e920d210ed4bb7d41aa2a138e2c6c200414521ec90ba085bc43b021da90490aad43931b156b0f4d9ce8be31b0b290445ae0d3a31b1dbb05dd85eec10f6162b049582cac1156156b0f4d8776c3c761ffb04838900c3d560ceb058d85a6c2eb60c3b0643879ac13b616070eadb8d43d51b51475cfa6aa37b7721e2ee546c232cf30ed28d0f898ac23a51bc7f1055764a363d0e0b8704c385e1c138e0c27375e9596bb91ba88d0630bd234103ae50d4646c2b74ac2df48d8527a52342fdae48cca46c26644b95e48dead2824bd1b121e6356707e236dd7ae98121d376236a4b66fcd1d55bf063511bc08d04cc820f42fdaa08d0527a36243cc669aed046c7775ca19c08d8be2ab435ee19ff0d8600858a594820bd11477a02c416d21e093d0f7dc362fdad50d7986b8cc4179e9e6134efaea453a1a6fcd04f19987414ae09870553a6045f819f30dce869bf3414ae1e5704c385e1c3e8e0c2713eeb90c5754a0bcece86e2865c2320bced686c3415221a092d0ff6ad43611264656ea86c2b74c50ee50dc55a8798c2ac617632e19831ec2cf6162b05958346c16b616db0f5d876ec16d6f074c886c5fb57fea1e6352848dbb46686ec290b7d858ac120e8a0d37e68295c2cae1e5704ab8261c3b0e1787042387b9c2bce0ae70613820dc3ace27dd1bfcb4833141b0a4f1af6820f5d5e9d20dc55a82b75c8620c0f22b3af035f81b0c530be76f0361452160b4c0685b542eea840d04178575413aa168b0ed48252c2ed2b31927e6610376d320bb9053982accaaf9980d8f05b0034156617330fe7830943c96565d0b1a820bc1772e918e006c582c9f9a094b14ce6ffd7bbeacff552848dbb557ea8ab4e7fac558c2ec65c33063d859ec2c560b2b068d8596c16b616db0f5d876ec16d6f07555fac2b758dea35ed450c99874b806fae1670c98c3c3f9e6a030417b09a42f9dddf5c50c824bb3bebf81904a07b7d610021d810515858ac1956166b2049757d62e4e0aa7040287fe43b8a08b8c2fac2b744b55f9f58663b2fa373eb1fe3737a767d63c060aa704d38261c108e0a570eeb85d0c11669440c8fac30043c06def50602820142c722265100c77bd6154e23ff04c3bebd35deb17d70eeb8792c2e669440db7ad0f742e261e6d5b2879bd70deaa6f5851eb7dd38deb8a19060761bd6147a6ed6fd7ac7a1c14aef50916208b3f3d5eb080105148dbb589eaec293efd85bec3df61dfb0b15824ac11560a1b063d82c6c2f56e4f5052887d0413621e310b1885814fc8e1da8f27ac850c74463aaee27ac58a50932e5c905d4ac263b1eb1fe70b0b8261c148e1e87052b8569cd405b0f584e382f1c130e08470f438295c134e6a02ffbac7c955c6208a4efbac5f155ee99f7585148940c2c15af75e0b0830043c06ce192e01a9dd4100a0a8d54f069dd618021e03670c9700c180a08057e60821343f42202ae5bac354c8e658b7585148582c112a0c95054a87a542cee098f0bd7821bc2fbe173f045f832fc2fda17157cba8798c3fc60a3f455a82b743bba0c2f372e9e2b3f2ebbe75051fbc5d415ba1ddd1d55830bc9a128a18f8bae2ad42ec65c33063d825ec2c5608ab0b2d87cad24e9be758be2828f47556657d7f8c87d7de782fe61061782664136a165b0f2d858ac12560b1b670c9700dc2320c05350182fbc2eb2089f0f8282c4c52499275c63a85665590242d70be2830bc3c7a7de71d55bfc64874e525b7e0c631d62f8ab8752df39ad9c136a15e50bf287d7c18bee8511b886e1d7fe32e3190faf82a6410b209b50af2830bbe0eb0a2955da85a643d32099975dab5ed43b521671059b8783c2b1e0b4f046785b3c181e17150b88a2863af6b0a91069b832dc14ee16f70afb85fdc85aa17372eb3a2863d76bb3b505146aed614060c0349da85ef56b69b3b58abb87e3c3b5193b58400828a42c16284b46da85a4413220d290b3eb1e143e960c856b5a636d7ab6a0a7d5adac7df4fdb5d5b58b3e8252c11fa99b4d2dac313d3069c5b58f9b821642f8a1711663889203336b08010514876a43eda0c530b3882cdc3c1e158f0fc782d3c119e16cf0f0087c3c161a1715041e8a87c199ace191d5583184d405d6b58548834dc196e0a770abb85bdc2bee17f70f5b820f42e2a17c52b0bb8463156b08010514b51542dca0ab50b5a834d43e6ad335054885a441322159104d4856a41a6e0cb7053b855dc2dee15f70bfb858041a529b354b9ab9095de6a5a070501afcd43df6092b058d826ec2cfa0913064287adc178aba910629a7b937e6b1753048990f6c8275ef358ffa9681c1806c145209d858ac2db64c3acb9af6cd4b40e0a037d9a85ef5f051fb35f902bacd42ea5db35ccd2be0a3366b083d2b0b7acd62c1689350fa58280c2f7636a95f8274cd610020a294d1a859c43ce209710b5487aa4166e1e0f0ac787e3c169e08cf0b6787805926a0c0f0af285f942d1e0c8f6c9a83185d269d935c71aaebc42d91e9358559820f56d31c9358b88bc4d3126be3795dbc7c4d71432))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bf27c387f8d473248a70ff38285c2c2e098704238291c2fae0bc70eeb8569c6ff20c2905058c43419e20bd3359b77c77ce3a0add578e7bc763e22aa8cd78ee3c741692a5b4c78ec78bd1b12c2d10f31abb84137de71d84b9b6c7418c2ca6d7e9683244137ddb1d8ebc85c55fa5a8b1d46c4a96d3163b1e63518e87efc18fe097f72f0826fb463b16290f05a7db5323afc6d0b9ead4742d7a1ebd04de857fc2ffe914cda8ef6474125ac899628e931f50659c51d8f018782c3da609d36b96764768a8eea8ccc8ec780c3c16ce1d4e68a53343da609d30fc587bfc697617c5048ea7f843dae15d704c385e1c3d0e1fc77cfa738763cdafb4cc70ec30042c520a410ec882e442ad21df7040787dddc212cc1d46c485f15643a1fdd668c821c43c3afb4cd90ec33dc123a08710fa38331c130e1787052b87a9c182e0805051e9ad1c3c05cc1d8f9ba30762e7ac5b4fa0ec77145dedb41d8f3b82e3c187e1f3f0b5fb10762e2afd2d0b1f87f8c1122f01d051ea2074c8de093ec40eedbd4f9d1f01d85179b31c125ac8993e74ad43596a217c54ad67ffb63c061fe7050b8261c108e0a570eebae4631fdb1e2f7e367dfb618021e030aac875642d6e0d0f0637823bc15de15ef50f6bf4b412de17c566f6a36243cc617f905538269c130e08470beb8775c2e2a37f9051e889fc141654cf0f05737b63b9e0b15042c877e4154e1ea704d38261c2f0e08470fe38331c178e89ed0b1e88f0353db1fe30b9ea4c6313db091d0eb79f3a59132b50d65a8afc5343dbfd2d16ff707b618021e030fa282314198a0ac50b6282cd4116a0ab57976855643ab20b590b5b8343c18de08ef04d785abd88f28aed16ff85c450cda1dcec576c5c543bf1f2ede636be9b539da1fbf063f825fc3c5e866d4af0826fb79db091d250f82f3339db16290f05ba5b541da099505ca82e3c3e7e16bf051785fbc193e866d0b1f85c55b1db0c010ff18927d07225f35059882a9c130e1e8704a0828e47e49a0ed84b9bf1b50cda9f6d7e3685c55ded99f6d8b27a89b3dedb1e030f0587f8d2eda09d304e7828f4597d976d8600858a55adad36d05b885dc43ee20ccf0b878223d909a904d0f4782a3d571ac0f0e9b6c780c3c1694cd06098584c123e0b9f1ff18c3bc2bbe27dd46b66b5b63e9e15ff4466635b6147a856d057faae343abe0ab3061c908dc6219856d848e888d590921fcd06268a96bd2db0c010b14876441722179104b4855a43bee080f0f9b876dc136e866d0fbbaa1e414ea097573dc87f8c737e0871048e833dd571a0877049ea1334da11866de168a09b3f4db0c617636b29b564da08917a3687ddb94db1e2f1ad5b1d8504d9b26d85a9a09b44f9608915136c5dfc11fecdacc136c25351569fc6d86578283c3e5e172f41967b1b61122b46d0b1f731b61692d46d7a36c253568db0b53455a751b6180225cb5c3682904101e1f77042caa1e370db09730f8ab01b520dab06d76d6823fc3fc69f2cd836c7efdeb5a09bec836c58a43cd2f5ad0b27701b6171e0c3f0b5f830042c521e030f058254c12e61f1576d682654172a1f3f0ec5858fc2fde0c9f0b9e87f8c10b2e5b12f9a8927d0722b0f5061482a9c2d4e0b3104c38761c79fe1e87066b8560c12821e93142e7b6b71b5a177f66d6c2dfd06598daddad6bd6b63fc6aeacdad6c57fc966e88cccad6c30042c521e0b04ca82e54171e0c3f0f9f85afc2c7e17ef064f82c5410b2b0f52f9a82a9c130e1e87124f85cf416620c2904a082f04104220fed756c7c553e5aa5b50600858a5b55a0b710bb88333c2c9e08590b9ea88c43b91daad86008780c3c16832d04098304c142616130fc18262c2efe091f05cf8ff8c2e7a215f3e1c821642bbe3b29057f85d6418720a3904029b1843abe0cb90bdc876ec177609411d6e858ac12561e87044487c6c3d36169b04c385594138e1ed70f59830a410160cf105e9bfdd33e5b1e030f058250c13a609cf047f85cf4597dd72d8f8aaacb5fa5a08ff0b9e87f8c1016f84105eb8291c2f8e565ad596ff4b4bc4dcb2d8b14824742e1a61670ae6878b4bdde0c6d0af487c23065b892d5e967f4b6129ae50cde96c25cc2e2acd2d0ff1a1bd52c59cd2d8b05b72343d7ec92d680885b6c13b6162b05958241c2f7609fb06018280c2ea61dcb16d9724b63cc6c918c496c7d14118a0cc5055a825cc2e2ab0154b16bb8b5bc5a0b536a2a778b6183ece2d0f4f7b8b63fde0a9f6716da77d7522f62dcf30ad8b7b34ae62d7be6658b6129a94ccf316e17942c51a62d84008580c2b020c59052c8796412b20ab70b078243c3f5e0a6f0bb7833bd245b1eef4a1682b75d85a09730b8ab33343bbab9810ae77b0b7a85a15cf0eee85c543cde661d32be750b6162ad5a4ca16e6cd412e61715666682535405afbcd0ae7b20b42aea1e3d372d720b63c7a882dfc46bc0b76ce21e3d292db6234df9a8520d016c58a43e8a08c5066287abc155e9e6134efaea45b34a85e57be6c254c2bfa0c710bd88a3bc3da20d1d1dbfb7a93f79b17c545e6bb7342fca15e50ad7ba4d43b5d8bcd85ba89f743f8e0c2705138261c2f0e0a470f6b8795c186e6fcd041eb6e23db9b083d330eb7b35ab9afae164e6856bbab9b1e635ce687eec2e5615fb0ba9ab335a319b9cd8b058300c14061dcb3a9da7dd3939be119318798474b8060aaf0ed79a80d931a1eaf0b1587b542cb6565cef66c28a42c161e290bb4aab342b5e16f1042a824941536169b0b15824ac3cb60bbb04da8300c140617cb1b616ab362c52fae105599bf3414ae1e5727e68261c2f0e0c2b0baa8579c184e177505b4828d4cf61accde5468582b999b94cd0f37633361a2617137c146d336fcf66ebd282d653363af217150ff1a23354de984cd8f0582a9c134e2fbf6cfa8261c108e0bb3577a623362c521e0b0f9e85af43d7a09bd0ade85bdc169e176f069f82efc17fe0c690ac5828f5869a172f04cc85fb52e9b1e6d5da6b5d442f8a9b4d7da6ddc3d6ca1bb4dc6c487d15369b08c506628767c3c3e5f350b538761c132e) (ReplayFast.packedGroup 6 0x1e870ac38261c3b0e09c705538579ce05a0b97062b830a5e83a08050bba87bcc2b3a1743053182d743cda09fcee7eed3743e8a08c506628327c2fde1711042c97cd4154e09870f438295d255184fdda6e824fdd6fa163f507e87d14118a0cc5064f85fbc2e220859124f832c5ab51a0fdda0e85b756efa17117fec821655e52cf7d0be2a6df39efbb4dd0bf782f15fb51b77dda6e87d34c5ae7f67042c85f155e529b7d0bf7be6752b519b7d8682a9fa3d6fb094d06489b31b96fb0b490ebcad375fafacd7d51be64df63f1a1e1d52f068df62e2af2dd0f36bb5f3fafbeb3d0eeebf4f4107eea7cf6bec5f158af9ad7dda6eb35f63eea1d770427859bc107e0bbf0b3fae1759979c57dc63ea39f55cfa0add7684a85f53cfa8d890f31ac5f54da21f76d8bec782dfcfa1f8b4568823fb42fb16295a6e879a5c811fe7dda6ea79f5393adc5ccf3ec2314198af87cd73ef0af583daf7ecc73ec58a43cee0b8f0637830fc2d7e08690b1f824fc3fc6091d553e82b75d4fbc1ed5a0e6a9f61802b4dd6260bb1f43f0a37bd0ff38585dffda0987052382dd4168e15a75bb4831c3d8fbb4dd064fb63d4f21d8c7dcede82314198ac1ed056eac1f5f0fa1e770b5fadef3f0fb1e03643eb01f412860d437b5e823fb90fb0c01062082905db79b07d8600858a42c821e410b34bb6f380fb16290f05ad3756f7a9bbd0b5e87af4137a08ef0fdfa3af416fdb7bd8b148782d69ba099505ca831bc187e163f0bf7b63b4193d9bbd86008780dc77aedbd0aac8756416b216af523c826bbc77b0c010f01ad3742dea1ef504df87f8df9819dbdfda6a3623db7b16290f01ad375b37a1e6904e78593c111e27cb0b8787f8c2e2ace192e018df43b37bb4dd58de87ddc11fe0b7f596e85c55bc59b1bd8b148782d69baf6bd435e85af43d7a09bd04fb82d3c2e5e0bdd044885c551d7b4b374ba67daf63c061e0b04e98203c112217150ff18b2fb0d7b0c010b14ad37412e617150ff1b8af52c5a0b9104db8bdfd099af41d3e7d78af769ba85f4d15ec22dd4c59c2bdda6eab2f415220d370abb85fdd117a1776d65ec75e51979ccbdda6eb52f3197bb4dd425e87dd5a97b1d770bc78213c177e167f4196612f769bab0bd60f6859c4166e1f8f0b678293d117b089104b9a58b3617b9c9d6d9ebfcf4166e171504b9822451c39ff3dda6eabcf42ce20b4f0b67af2735e7b8fed4284825cc2e2a1fe3639e87d3c2ffe08915ad671cf611220a3d5a6eb3875d7a1db3d8fbb8293d3ed9eb3d84a6a8cf3567b09990f5a85cdc3c5e15cf061782cbc3b9e9f9cd19ee34f55a7a953d7e9ec3164196e086f0b37a88f3da7b176f49166b4f63bba1dcf4a9e634f616de1dbf2173bb174165d953dda6e85f15d87abe3d063b859dc131e1d8f0bd785f7c3fbe0d3f065f830bd16ea826d0b8a83315a6a20bef69eeaea445ef1be3d8400ad375647a0a810b4082a441a6e15770b7b85fdd04dafd2d0b8a8798c118a0cc50adb87adcd3beba91451e83185a7b98a3dda6e9de1d6c59b23dda6ea98b5447a1f75701e688f704dafd2d0ab185d8c156ac1ed37238303bd87bb4dd056e877742e6e1f370657878bc2b9e162f06178283c2e5e171524afb7234ac2e08c5066285f3c179e69df4f30b98b451debaa4f01ec75dc2f1e084f05df859fd125ac45cefeefcb74103afbdd69ee83164196e1e0f0437859bc3ede09ef60f685c443bba1dcefdeec225414ee158f0fd7820fc167e0abf60f685c443bba0a2ee9eec2f842c2217116ceeaf7743cfe0bff48ee6f777abba1f750abb87e3c14de1fdf0bdf878bc3bbaca6ceaeee47743e7a16f705a785dbc1a7e0bbf656e85cbbb3bb0a91059b82adc2cee1d770f7b87fdc3e6e1ddd60f6647778dbaaedd0b38834dc121e1d8f042785d3c3d9ecadd05076bb76180209410f438311c130e0a470f6b8355c107a8adce36ec7d4c2fee16cf0f77832fc2cfe1dff0657b2b763bbab26cc56eed3758c61f2ddd330acb7769ba08911ad589f2c5bfe17770ebf858fc3eee08ff051f82dfc149e1e6f0bf6a32353ed9b4dd8f018782c148616430f218204c18260a130b098312c149615f70efb8233c199e0cef0b9f821fc13fe1fff0fc18262c2fda16297cae87d14118a0cc50f5ab07b4173e091f056eb95742e2ab55d0bbf87f8c61ded35d055385a9c3d4e09870ec385e1c14ce1fa70663a3573a6bb0c010b148de74100a17b9152d825043d0e158704c38761c2f4e166746aee597452229b8cdaaec77743e5e08594026795762e2208910f97877742efdf95dcfceae974129a1eb1504687cbc2e220b490f8a82165f4ba826d056e85b74acb6af2949468271c2b8e1dc704c38761c2f0e1fc70f138331cf36ae65ccb2ec5745a581e65d857f85f15fe1adbe9048f7e97650969ae8dd2ec5dfc12e68a5d46c4add443af2ce1cc52ec7cbc2e7a1eb15ba887c453632092d0f31b36241aa6597cde2ee88c4ec41dc5dca6682dfd58b9ec5d8eeea09b358bbb9f56e467317616fe7e275ad67d1762e1a091d65968573412fa1f092f777117770ba17ed4fcea0cb370bb0add682e858bc17ba1ddd0f5f85c54cc3a657d4b1674176162a0973402e87afc1922962cc02ee1864df9ad5a57c469496b3f3b0a990b4c87a6413320cb54dce875dc109e083f05df821fc2cfe162f0b8887c55b73b17c5781666e77873a1671059b8563c169e08cf0b678303c162a17115cfab0233873b35ed0ab582dac3ed6162b0595822ac2df6167b0f83ae674145e0b150b888b70c3cc65c3365ba9b31bf33b9e6154266e6777d3a09f70fa7857fc2ffe172f0be285c44162a09734b1682dfcb866f7196e188dbb5bcc9be9dee4eb8a744b960c010b14825cc3e2ada9d554e82dc42ee20ccf0b27877243fc617c50b9eb4603b53b08ff0ff1a99348a8daa9df94e877dd183a1f76f94ee9935a539b29d8bbfb7233a53b9cd14b16b7233c53b1f370507832bc3e5e092f5e4ec5c5573e9dc9dae19956eb393b1f7505bb87e3c189e0c3f0fdf831fc12fedf1d04cca96d3493b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5f0539a14852c4227dd055387a9cac6e09870bc3877cc19660ce7052b85f5c3bce1743063cb6c836747b4dd045794d9c10b2f02cd1d1c3184107a7496c1d1ed3743e8a08c5066287ad42f3e0d1f48a1bb90c2e2ace2cdad1ebc8d8b461eb55611a108d3345c5a38bf6aacf50846e8a364d1a668e2e9e1dff48a1875fb934708010514ab28c1902168104d4834dc2dee17f70b9b85ddd857a0add05eea6e0d69ba6efd0f0885f843d0e158705c38311c130e1d870bc38291c2d8e1fe7068b87a5c3dae1ec705cb8245c106e0d571bfc8f084cc0e0d150f0abd17411eeeca3466696e4bd947b4dd49be6b28e12e6ff236a51832fd22860a3eea51f128df146d8a304488293b894716cf65be832bbf147d8a34dc18293bb147cb7d0b97bd08bd14708010b01ad3742b020a590f2c82564116e160f048785ebc16deed3cff91c59c41a6e1d8f0ba7b2df4141daf238600858a58a460b710bb8879a41a6e090f0ec78213c2e9e09cf5611ad37410b2f52305f687fb4103a094f0b2787c443e2a173d0ee48271c178e17c704c38211c148e0a570beb8285c17aecdc8fa91e7e743e2a17115291aa88c2c9da5238b9eb620b8a471e030f05825cc3e2aca230fc585fdc2d9e1eef065f859fc3bfe08435611821642fda9f9d628e82b742e220c0159c187f8ceb9e1ed70eeb82f5c130e0847052387a1c3f8e08a704d385f1c1052ec810614831253be9aa23e611bf4b394470859461187cf42dee0b4f0bb7834fc177eac230ebcb317522861711040ea7e756705ac238f5abdb0b98470add6c416308f69baf822fa11e108dc539b42385af85e7c19721ed50b328ca54acb98423840ebacf3f04717116dce6e08e3eea15770fc7829bc3fbe17bf0f3f825fd804609990f5a878bdde3ac482e011ed375ed8617ed6f8e6ff0e18021e03062c855643ab20b59065b85adc3c1e0d0f0437859bc11dec1c304a685c55f38616af0ee2822443bf20aa70b5387a9c134ec47904c38761c2f0e084704d787f1c3f4e0cc705e389f749fde1d6f0ff6bdfb415bac5c365beac70c3c3abefce2e1c2f75e0721dcefce1cb7fc2f8a1df905538261c3f8e27dd0bf6b870d6387097365beaa7b43b9de1c3848ead4343addc1c384b782075fa5aa33d056e85c542f8a08590b88b0a943bf1f6c386008780c3e8a08c5066285b14166a08b5055aaf30c2ab21d5905ac85adc1a1e08ef04d785abd88f2fcc304b782075467a0b155f8a7f30e11228aecde61c30042c52f0c30f20859c414d20d3704878763c109e09cf7c61822442e2a0a3d6c417e30e2c9e081d519eb07b416920b150b8882b757bf9f0c385148582d69bafb430b4a87a5418ee167704c785ebc2fbe1fdf069f832fc1652088b05f7a450c147e081d0b8aaea45467a0b49453c7ed0fb68617ed515e76d0f568609770bf6ab5f356870c010b14a650c14820a910ec882e442ad20b370407876dc136e171572a1aa1e4112208590f9bad37412e6cb7d0ff182fb593c1e543da6e87ddc103aa33d60f682d2415bac5b4cca1e790c2aee16f70bfb856dc3d6e91430b8ab850b2287b4dd445e7850f69ba1777040ea54f4d3beba910b88bd8b33c87ae437721c3185bfb9ae4384b985c543c061e0b45218250c13a616cf7521823fc103ac1ed65be82b75a0062cbef521fdaf554870add0bf6b07b314870c010f01ad3753f0616f50f7a87e3c3f7e081f4021825343fc6bced0adf87fb583dacb7d056e878bd47326e25042c87f9c142e1617524e8261c108e0a47054d85f5c178e1dd70ad3858ac6ff20829040287a6df6b20c0ac021c26fc103a953d65bead4933f07b4dd4bc182d3dfe06962d760182b74103ac1eccbc1ed3753706eb83052782c3d7522eca5040ea54f33707b4dd4b167ae0f69baff036f1682b74103adc02d9c1f120d290683830fbb823fc16feb29cc1c1c58a569ba081d5046b700d5a7a0add0b6eb560c2ad2080f62da7560fcb0617ff6b817960f69ba1eb1042ca260d9306ad1957948798d4a1217c541347260e3cda9682c4c1c254c2bfa1e6d6b8182c7c2f8a565b49468271c2b8e1dc704c38761c2f0e1fc70f138331c2d2ec3097f86834732d070c010f018782c3da609d30ae982e0c10861e8b05c585f14acb6af2904e38571c2f8e09870ec38291c2fce1d97042b82f9c132e1f9705eb9b99ceb9e0b810f319f99cf36a9b7cca41c58fdf106081d50467120e137e081d4e4e7e20e2c7e081d6afe7620e2c52ff030b38859a41a6e090f0ec785d3c12e6c08365be85f157bf9c0838ff68207542f9ff03eb818225414ee158f0fd7820fc167e09730bf6b2df5abf9d703da6e825cd2c5adb0337e6aec0c103aec02dd81ed7f5d805db038f58ad375d806081d759e82d25a6061f3d5a6674c0e1452160b5a6ea340c192a0a950b4a87a5418ee098f0bd785f7c1a7ef18cc681ed375457aa50304bb82efda0baccbcd281c5f142c521e0b5a6ea700c3d7a09bd0b7b82d3c10b26fc765948277c3dcac1030462833150805c1038600828a569bac9a92e1985d8c18f6167b0b1582cac1a36165b05b58786c160ec203439487e55d6321ed50ed48767c2c0ada41587a87c14185208290bac87824189222831ca07080f08061ed504da831544d39dc03e0f6b94333807b4dd44167b00f69ba0b7f666685ddc3afe0a3f0f5f85f15b91a08c50662b78b30807b4dd4b16a600c16fede2ccc01ed375d67ab5fd5cc0821643c3ebf250ecf7400e3c061e0b71fe87b4c13a615d30fc58203c139e0b830f45832bc163e1f9f7b5ebe1055aca092d2b2d8271c2b8e1dc704c38761c2f0e1fc70f238789c17ce09970fcb8331c2d2eb1613f3378ff62c52b4dd5efebb7f42ad2c5b4defec58a569ba1e695e2e7b7f769ba962d37e6ad7f4966ede2cdafee87f5d679d5fd8b148782c3ad209950aca879dc171e0c3f0b5f821a42f160a2f0f8aba9f415bac1fd0b88ad374df9aa1fd842cabca383fb84fd0496b73f5ddf9befdacbe9f3a42e26cb50f77ec5c4410b217c55794ad4343c0615fd5a6e85fbd2552) (ReplayFast.packedGroup 4 0x1dec60895053b8563c3f5e0c6f041f82cfc157ea2e30fa282314198a0ac50b6287ad4166a08b5055aa5b8c169217ed79768777417baa37ccb71fbd8c112a0a770f3b8563c3f5e0c6f041f830fc167e0abf0b5fa8b8c3d6aee43051782c555486d882d171c5c55dec60895053b8563c3f5e0c6f041f82cfc157e90e34a41ad375dec60895053b879dc2b1e0b8f0fd7831bc107e0c3f059f82afc2d7e17ed0448b620c15bac41cc871fbd8c112a0a770fd7831bc187e0b3f055f85fb53f39ef6386008780de2c60c590aac832dc2d6e1e0f0687821bc2cde1f6f0477827bd5846bfc3054c85a643d320999065a8d7b43b9e156b05b587dac2c560b2b045585bec2cf61f070f8a85c45aac60bed040eaa7b412ddd5638be2a158c3cc65c335cb1825bb0ac736ed6e18afc5372c74b87498cb870c123abf150eb7b2dd5b861f1638600858a594c60841052082a442ad20b37055b859dc3aee1ef70ffb8203d5846a663044887ddc103a9f9d0b88a8cf34cc709730bf6a7e7596fa1f370f8aace0c2e7ab4dd62da7298f64c60c4f0fdfae08b64c716030b05ad68c3ea60cd30b6982fdc3d9e0bff41d1b518c15320999045794d9c3e2ab4dd6dce7518e2fdaaf810f31a118d22861f7ec231c25342e2a17c559d1a8e8d7f46b4dd708c820f4b806ce19068f9985cc61e786704029a80d68461ddedfd1c780d69ba15e50bf2bff843bbe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 128, 145, 169, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h106, h111, h113, h128, h145, h169, h193, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b124
