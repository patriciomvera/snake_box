import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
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

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold near at edge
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
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace TriangleCover
open Wedge Higher Higher.Family
def rfun (p : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(p / 6^i.val) % 6, Nat.mod_lt _ (by decide)⟩
def image (p v x : Nat) : Nat :=
  pack (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val)
def subsetBits (code : Nat) (l : List Nat) : List Nat :=
  l.zipIdx |>.filter (fun t => code.testBit t.2) |>.map Prod.fst
theorem subsetBits_sub (code : Nat) (l : List Nat) : subsetBits code l ⊆ l := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact List.fst_mem_of_mem_zipIdx ((List.mem_filter.mp hp).1)
theorem extra {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (l : List Nat) (small : l.length < k) :
    ∃ x ∈ d, x ∉ l := by
  apply Classical.byContradiction
  intro no
  have sub : d ⊆ l := by
    intro x hx
    exact Classical.byContradiction (fun bad => no ⟨x,hx,bad⟩)
  have le := h.distinct.length_le_of_subset sub
  rw [h.size] at le
  omega
theorem validPort {p : Path} {k : Nat} {w d : List Nat} (h : Sheet p k w d) (x : Nat) (hx : x∈d) : x<64 := by
  obtain ⟨i,j,_,eq,_,_⟩ := (h.ports x).mp hx
  rw [←eq]
  exact pack_lt _
def transformed (p : Path) (r v : Nat) : Path :=
  fun i => ((p i).1,fun j => v.testBit j.val != (p i).2 (rfun r j))
theorem goodMap {p : Path} (g : Good p) (r t v : Nat)
    (back : ∀ i : Fin 6, rfun t (rfun r i) = i)
    (forth : ∀ i : Fin 6, rfun r (rfun t i) = i) : Good (transformed p r v) := by
  let u := fun i : Fin 6 => v.testBit (rfun t i).val
  have inj (i j : Fin 52) (a : (p i).1=(p j).1) (b : (p i).2=(p j).2) : i=j :=
    g.1 (Prod.ext a b)
  obtain ⟨inj',adj',_,_⟩ := transport (fun i => (p i).1) (fun i => (p i).2) inj g.2 u (rfun r) (rfun t) back forth
  refine ⟨?_,?_⟩
  · intro i j eq
    have a := congrArg (fun z : Bool × Word 6 => z.1) eq
    apply inj' i j (show (p i).1=(p j).1 from a)
    have b := congrArg (fun z : Bool × Word 6 => z.2) eq
    simpa [u,back,transformed] using b
  · simpa [u,back,transformed,wordAdj,FlipAt] using adj'
theorem colMap (p : Path) (r v : Nat) (i : Fin 52) :
    col (transformed p r v) i = image r v (col p i) := by
  unfold col transformed image
  apply congrArg pack
  funext j
  rw [pack_bit]
theorem doubleMap {p : Path} {x : Nat} (h : Double p x) (r v : Nat) :
    Double (transformed p r v) (image r v x) := by
  obtain ⟨i,j,a,b,c,d⟩ := h
  exact ⟨i,j,a,by rw [colMap,b],by rw [colMap,c],d⟩

def test (perms : Array (Nat × Nat)) (donors : Array (List Nat)) (l : List Nat) (code : Nat) : Bool :=
  if code=0 then l.any (fun x => l.any fun y => adjacent x y)
  else if code<64 then
    let t := subsetBits code l
    let b := odd6 (t.headD 0)
    t.all (fun x => odd6 x == b) && decide (2*t.length+9 < cube.countP (near t))
  else
    let k := (code-64)%donors.size
    let v := (code-64)/donors.size%64
    let (r,t) := perms[(code-64)/donors.size/64]?.getD (0,0)
    let dst := donors[k]?.getD []
    let ls := l.map (image r v)
    decide (k<donors.size) &&
    (List.range 6).all (fun n =>
      let i : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
      rfun t (rfun r i) == i && rfun r (rfun t i) == i) &&
    dst.all (fun x => ls.contains x)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem testSound (perms : Array (Nat × Nat)) (donors : Array (List Nat))
    (hDonors : ∀ i : Fin donors.size, Banned 6 donors[i]) (l : List Nat) (code : Nat)
    (ok : test perms donors l code = true) : Banned 6 l := by
  intro p g e dbl
  by_cases z : code=0
  · simp only [test,if_pos z] at ok
    obtain ⟨x,hx,px⟩ := List.any_eq_true.mp ok
    obtain ⟨y,hy,py⟩ := List.any_eq_true.mp px
    rw [Higher.independent g (dbl x hx) (dbl y hy)] at py
    exact Bool.noConfusion py
  by_cases small : code<64
  · simp only [test,if_neg z,if_pos small,Bool.and_eq_true_iff] at ok
    exact Higher.Family.capacity (subsetBits_sub code l)
      (odd6 ((subsetBits code l).headD 0))
      (fun y hy => beq_iff_eq.mp (List.all_eq_true.mp ok.1 y hy))
      (of_decide_eq_true ok.2) p g e dbl
  let k := (code-64)%donors.size
  let v := (code-64)/donors.size%64
  let r := (perms[(code-64)/donors.size/64]?.getD (0,0)).1
  let t := (perms[(code-64)/donors.size/64]?.getD (0,0)).2
  simp only [test,if_neg z,if_neg small,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨bound,perm⟩,hs⟩ := ok
  have bk : k < donors.size := of_decide_eq_true bound
  have back (i : Fin 6) : rfun t (rfun r i) = i := by
    have a := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
    simpa [r,t,Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).1
  have forth (i : Fin 6) : rfun r (rfun t i) = i := by
    have a := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
    simpa [r,t,Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2
  have donor := hDonors ⟨k,bk⟩
  apply donor (transformed p r v) (goodMap g r t v back forth) e
  intro x hx
  have hs' : (donors[k]).all (fun x => (l.map (image r v)).contains x) = true := by
    simpa [k,v,r,Array.getElem?_eq_getElem bk] using hs
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hs' x hx))
  rw [←eq]
  exact doubleMap (dbl y hy) r v
end TriangleCover
namespace TriangleCover
open Wedge Higher Higher.Family
def codeAt (w : Array (Array Nat)) (i j : Nat) := ((w[i]?.getD #[])[j]?.getD 0)
def values (r : List Nat) (cand : Array Nat) (i j : Nat) := r ++ [cand[i]?.getD 0,cand[j]?.getD 0]
def rowOK (perms : Array (Nat × Nat)) (donors : Array (List Nat)) (r : List Nat)
    (cand : Array Nat) (w : Array (Array Nat)) (i : Nat) : Bool :=
  (List.range cand.size).all fun j => if i=j then true else test perms donors (values r cand i j) (codeAt w i j)
theorem finish (perms : Array (Nat × Nat)) (donors : Array (List Nat))
    (hDonors : ∀ i : Fin donors.size, Banned 6 donors[i])
    (r : List Nat) (len : r.length=4) (cand : Array Nat) (witness : Array (Array Nat))
    (cover : ∀ x : Fin 64, x.val ∉ r → (∀ z ∈ r, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val)
    (checkedRows : ∀ i : Fin cand.size, rowOK perms donors r cand witness i.val = true) :
    Banned 6 r := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  obtain ⟨x,hx,nx⟩ := extra h r (by omega)
  obtain ⟨y,hy,ny⟩ := extra h (x::r) (by simp [len])
  have yn : y ∉ r := fun hy => ny (List.mem_cons_of_mem _ hy)
  have xa : ∀ z ∈ r, adjacent z x = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports x).mp hx)
  have ya : ∀ z ∈ r, adjacent z y = false :=
    fun z hz => Higher.independent g (dbl z hz) ((h.ports y).mp hy)
  obtain ⟨i,ei⟩ := cover ⟨x,validPort h x hx⟩ nx xa
  obtain ⟨j,ej⟩ := cover ⟨y,validPort h y hy⟩ yn ya
  change cand[i.val]?.getD 0 = x at ei
  change cand[j.val]?.getD 0 = y at ej
  have neq : i.val ≠ j.val := by
    intro eq
    have same : y=x := by rw [←ej,←ei,eq]
    exact ny (by simp [same])
  have ok := List.all_eq_true.mp (checkedRows i) j.val (List.mem_range.mpr j.isLt)
  have check : test perms donors (values r cand i.val j.val) (codeAt witness i.val j.val) = true := by
    simpa [neq] using ok
  apply testSound perms donors hDonors _ _ check p g e
  intro z hz
  simp only [values,ei,ej,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hz|hxz|hyz
  · exact dbl _ hz
  · subst z; exact (h.ports x).mp hx
  · subst z; exact (h.ports y).mp hy
end TriangleCover
namespace TriangleCoverDat
def donors : Array (List Nat) := #[[0, 12, 48, 7],[0, 12, 48, 21],[0, 40, 48, 7, 11, 13],[0, 40, 48, 7, 11, 19],[0, 40, 48, 7, 11, 24],[0, 40, 48, 7, 11, 31],[0, 40, 48, 7, 11, 33],[0, 40, 48, 7, 11, 35],[0, 40, 48, 7, 11, 36],[0, 40, 48, 7, 11, 47],[0, 40, 48, 7, 24, 31],[0, 40, 48, 7, 24, 59],[0, 40, 48, 7, 25, 31],[0, 40, 48, 7, 25, 33],[0, 40, 48, 7, 25, 34],[0, 40, 48, 7, 31, 33],[0, 40, 48, 7, 31, 47],[0, 40, 48, 7, 31, 59],[0, 40, 48, 7, 33, 34],[0, 40, 48, 7, 33, 38],[0, 40, 48, 7, 33, 62],[0, 40, 48, 7, 35, 37],[0, 40, 48, 7, 47, 55],[0, 40, 48, 9, 17, 24],[0, 40, 48, 9, 17, 57],[0, 40, 48, 9, 24, 55],[0, 40, 48, 9, 31, 55],[0, 40, 48, 11, 13, 14],[0, 40, 48, 11, 13, 24],[0, 40, 48, 11, 13, 31],[0, 40, 48, 11, 13, 33],[0, 40, 48, 11, 19, 24],[0, 40, 48, 11, 19, 25],[0, 40, 48, 11, 19, 33],[0, 40, 48, 11, 19, 35],[0, 40, 48, 11, 19, 59],[0, 40, 48, 11, 21, 24],[0, 40, 48, 11, 21, 31],[0, 40, 48, 11, 21, 33],[0, 40, 48, 11, 25, 26],[0, 40, 48, 11, 25, 33],[0, 40, 48, 11, 28, 31],[0, 40, 48, 11, 31, 33],[0, 40, 48, 11, 33, 34],[0, 40, 48, 11, 33, 38],[0, 40, 48, 25, 26, 28],[0, 40, 48, 25, 31, 33],[0, 40, 48, 25, 33, 38],[0, 40, 48, 33, 31, 34],[0, 40, 48, 33, 31, 38],[0, 40, 48, 33, 34, 36]]
def perms : Array (Nat × Nat) := #[(44790, 44790),(38310, 38310),(43710, 43710),(30750, 36150),(36150, 30750),(29670, 29670),(44610, 44610),(38130, 38130),(42450, 43350),(23010, 35610),(34890, 30390),(21930, 29130),(43350, 42450),(30390, 34890),(42270, 42270),(22830, 34530),(27150, 27150),(20670, 26970),(35610, 23010),(29130, 21930),(34530, 22830),(21570, 21570),(26970, 20670),(20490, 20490),(44760, 44760),(38280, 38280),(43680, 43680),(30720, 36120),(36120, 30720),(29640, 29640),(44400, 44550),(37920, 38070),(41160, 43260),(15240, 35490),(33600, 30300),(14160, 29010),(43140, 42390),(30180, 34830),(40980, 42180),(15060, 34410),(25860, 27060),(12900, 26850),(35400, 22950),(28920, 21870),(33240, 22740),(13800, 21450),(25680, 20580),(12720, 20370),(44550, 44400),(38070, 37920),(42390, 43140),(22950, 35400),(34830, 30180),(21870, 28920),(44370, 44370),(37890, 37890),(41130, 43080),(15210, 35310),(33570, 30120),(14130, 28830),(41850, 41850),(22410, 34110),(40770, 41820),(14850, 34050),(18090, 26340),(11610, 26310),(34110, 22410),(21150, 21150),(33030, 22380),(13590, 21090),(17910, 19860),(11430, 19830),(43260, 41160),(30300, 33600),(42180, 40980),(22740, 33240),(27060, 25860),(20580, 25680),(43080, 41130),(30120, 33570),(40920, 40920),(15000, 33150),(25800, 25800),(12840, 25590),(41820, 40770),(22380, 33030),(40740, 40740),(14820, 32970),(18060, 25260),(11580, 25230),(26340, 18090),(19860, 17910),(25260, 18060),(12300, 17850),(17700, 17700),(11220, 17670),(35490, 15240),(29010, 14160),(34410, 15060),(21450, 13800),(26850, 12900),(20370, 12720),(35310, 15210),(28830, 14130),(33150, 15000),(13710, 13710),(25590, 12840),(12630, 12630),(34050, 14850),(21090, 13590),(32970, 14820),(13530, 13530),(17850, 12300),(11370, 12270),(26310, 11610),(19830, 11430),(25230, 11580),(12270, 11370),(17670, 11220),(11190, 11190),(44785, 44785),(38305, 38305),(43705, 43705),(30745, 36145),(36145, 30745),(29665, 29665),(44605, 44605),(38125, 38125),(42445, 43345),(23005, 35605),(34885, 30385),(21925, 29125),(43345, 42445),(30385, 34885),(42265, 42265),(22825, 34525),(27145, 27145),(20665, 26965),(35605, 23005),(29125, 21925),(34525, 22825),(21565, 21565),(26965, 20665),(20485, 20485),(44725, 44750),(38245, 38270),(43645, 43670),(30685, 36110),(36085, 30710),(29605, 29630),(44185, 44535),(37705, 38055),(39865, 43240),(7465, 35465),(32305, 30280),(6385, 28985),(42925, 42375),(29965, 34815),(39685, 42160),(7285, 34385),(24565, 27040),(5125, 26825),(35185, 22935),(28705, 21855),(31945, 22720),(6025, 21425),(24385, 20560),(4945, 20345),(44515, 44390),(38035, 37910),(42355, 43130),(22915, 35390),(34795, 30170),(21835, 28910),(44155, 44355),(37675, 37875),(39835, 43060),(7435, 35285),(32275, 30100),(6355, 28805),(41635, 41835),(22195, 34095),(39475, 41800),(7075, 34025),(16795, 26320),(3835, 26285),(33895, 22395),(20935, 21135),(31735, 22360),(5815, 21065),(16615, 19840),(3655, 19805),(43225, 41150),(30265, 33590),(42145, 40970),(22705, 33230),(27025, 25850),(20545, 25670),(42865, 41115),(29905, 33555),(39625, 40900),(7225, 33125),(24505, 25780),(5065, 25565),(41605, 40755),(22165, 33015),(39445, 40720),(7045, 32945),(16765, 25240),(3805, 25205),(26125, 18075),(19645, 17895),(23965, 18040),(4525, 17825),(16405, 17680),(3445, 17645),(35455, 15230),(28975, 14150),(34375, 15050),(21415, 13790),(26815, 12890),(20335, 12710),(35095, 15195),(28615, 14115),(31855, 14980),(5935, 13685),(24295, 12820),(4855, 12605),(33835, 14835),(20875, 13575),(31675, 14800),(5755, 13505),(16555, 12280),(3595, 12245),(26095, 11595),(19615, 11415),(23935, 11560),(4495, 11345),(16375, 11200),(3415, 11165),(44750, 44725),(38270, 38245),(43670, 43645),(30710, 36085),(36110, 30685),(29630, 29605),(44390, 44515),(37910, 38035),(41150, 43225),(15230, 35455),(33590, 30265),(14150, 28975),(43130, 42355),(30170, 34795),(40970, 42145),(15050, 34375),(25850, 27025),(12890, 26815),(35390, 22915),(28910, 21835),(33230, 22705),(13790, 21415),(25670, 20545),(12710, 20335),(44720, 44720),(38240, 38240),(43640, 43640),(30680, 36080),(36080, 30680),(29600, 29600),(44180, 44505),(37700, 38025),(39860, 43210),(7460, 35435),(32300, 30250),(6380, 28955),(42920, 42345),(29960, 34785),(39680, 42130),(7280, 34355),(24560, 27010),(5120, 26795),(35180, 22905),(28700, 21825),(31940, 22690),(6020, 21395),(24380, 20530),(4940, 20315),(44300, 44300),(37820, 37820),(41060, 43010),(15140, 35240),(33500, 30050),(14060, 28760),(44120, 44295),(37640, 37815),(39800, 43000),(7400, 35225),(32240, 30040),(6320, 28745),(40340, 41715),(14420, 33945),(39260, 41710),(6860, 33935),(9020, 26170),(2540, 26165),(32600, 22275),(13160, 20985),(31520, 22270),(5600, 20975),(8840, 19690),(2360, 19685),(43010, 41060),(30050, 33500),(40850, 40850),(14930, 33080),(25730, 25730),(12770, 25520),(42830, 41055),(29870, 33495),(39590, 40840),(7190, 33065),(24470, 25720),(5030, 25505),(40310, 40635),(14390, 32865),(39230, 40630),(6830, 32855),(8990, 25090),(2510, 25085),(24830, 17955),(11870, 17745),(23750, 17950),(4310, 17735),(8630, 17530),(2150, 17525),(35240, 15140),(28760, 14060),(33080, 14930),(13640, 13640),(25520, 12770),(12560, 12560),(35060, 15135),(28580, 14055),(31820, 14920),(5900, 13625),(24260, 12760),(4820, 12545),(32540, 14715),(13100, 13425),(31460, 14710),(5540, 13415),(8780, 12130),(2300, 12125),(24800, 11475),(11840, 11265),(23720, 11470),(4280, 11255),(8600, 11050),(2120, 11045),(44535, 44185),(38055, 37705),(42375, 42925),(22935, 35185),(34815, 29965),(21855, 28705),(44355, 44155),(37875, 37675),(41115, 42865),(15195, 35095),(33555, 29905),(14115, 28615),(41835, 41635),(22395, 33895),(40755, 41605),(14835, 33835),(18075, 26125),(11595, 26095),(34095, 22195),(21135, 20935),(33015, 22165),(13575, 20875),(17895, 19645),(11415, 19615),(44505, 44180),(38025, 37700),(42345, 42920),(22905, 35180),(34785, 29960),(21825, 28700),(44145, 44145),(37665, 37665),(39825, 42850),(7425, 35075),(32265, 29890),(6345, 28595),(41625, 41625),(22185, 33885),(39465, 41590),(7065, 33815),(16785, 26110),(3825, 26075),(33885, 22185),(20925, 20925),(31725, 22150),(5805, 20855),(16605, 19630),(3645, 19595),(44295, 44120),(37815, 37640),(41055, 42830),(15135, 35060),(33495, 29870),(14055, 28580),(44115, 44115),(37635, 37635),(39795, 42820),(7395, 35045),(32235, 29860),(6315, 28565),(40335, 41535),(14415, 33765),(39255, 41530),(6855, 33755),(9015, 25990),(2535, 25985),(32595, 22095),(13155, 20805),(31515, 22090),(5595, 20795),(8835, 19510),(2355, 19505),(41715, 40340),(22275, 32600),(40635, 40310),(14715, 32540),(17955, 24830),(11475, 24800),(41535, 40335),(22095, 32595),(39375, 40300),(6975, 32525),(16695, 24820),(3735, 24785),(40275, 40275),(14355, 32505),(39195, 40270),(6795, 32495),(8955, 24730),(2475, 24725),(17055, 17055),(10575, 17025),(15975, 17050),(3015, 17015),(8415, 16990),(1935, 16985),(33945, 14420),(20985, 13160),(32865, 14390),(13425, 13100),(17745, 11870),(11265, 11840),(33765, 14415),(20805, 13155),(31605, 14380),(5685, 13085),(16485, 11860),(3525, 11825),(32505, 14355),(13065, 13065),(31425, 14350),(5505, 13055),(8745, 11770),(2265, 11765),(17025, 10575),(10545, 10545),(15945, 10570),(2985, 10535),(8385, 10510),(1905, 10505),(43240, 39865),(30280, 32305),(42160, 39685),(22720, 31945),(27040, 24565),(20560, 24385),(43060, 39835),(30100, 32275),(40900, 39625),(14980, 31855),(25780, 24505),(12820, 24295),(41800, 39475),(22360, 31735),(40720, 39445),(14800, 31675),(18040, 23965),(11560, 23935),(26320, 16795),(19840, 16615),(25240, 16765),(12280, 16555),(17680, 16405),(11200, 16375),(43210, 39860),(30250, 32300),(42130, 39680),(22690, 31940),(27010, 24560),(20530, 24380),(42850, 39825),(29890, 32265),(39610, 39610),(7210, 31835),(24490, 24490),(5050, 24275),(41590, 39465),(22150, 31725),(39430, 39430),(7030, 31655),(16750, 23950),(3790, 23915),(26110, 16785),(19630, 16605),(23950, 16750),(4510, 16535),(16390, 16390),(3430, 16355),(43000, 39800),(30040, 32240),(40840, 39590),(14920, 31820),(25720, 24470),(12760, 24260),(42820, 39795),(29860, 32235),(39580, 39580),(7180, 31805),(24460, 24460),(5020, 24245),(40300, 39375),(14380, 31605),(39220, 39370),(6820, 31595),(8980, 23830),(2500, 23825),(24820, 16695),(11860, 16485),(23740, 16690),(4300, 16475),(8620, 16270),(2140, 16265),(41710, 39260),(22270, 31520),(40630, 39230),(14710, 31460),(17950, 23750),(11470, 23720),(41530, 39255),(22090, 31515),(39370, 39220),(6970, 31445),(16690, 23740),(3730, 23705),(40270, 39195),(14350, 31425),(39190, 39190),(6790, 31415),(8950, 23650),(2470, 23645),(17050, 15975),(10570, 15945),(15970, 15970),(3010, 15935),(8410, 15910),(1930, 15905),(26170, 9020),(19690, 8840),(25090, 8990),(12130, 8780),(17530, 8630),(11050, 8600),(25990, 9015),(19510, 8835),(23830, 8980),(4390, 8765),(16270, 8620),(3310, 8585),(24730, 8955),(11770, 8745),(23650, 8950),(4210, 8735),(8530, 8530),(2050, 8525),(16990, 8415),(10510, 8385),(15910, 8410),(2950, 8375),(8350, 8350),(1870, 8345),(35465, 7465),(28985, 6385),(34385, 7285),(21425, 6025),(26825, 5125),(20345, 4945),(35285, 7435),(28805, 6355),(33125, 7225),(13685, 5935),(25565, 5065),(12605, 4855),(34025, 7075),(21065, 5815),(32945, 7045),(13505, 5755),(17825, 4525),(11345, 4495),(26285, 3835),(19805, 3655),(25205, 3805),(12245, 3595),(17645, 3445),(11165, 3415),(35435, 7460),(28955, 6380),(34355, 7280),(21395, 6020),(26795, 5120),(20315, 4940),(35075, 7425),(28595, 6345),(31835, 7210),(5915, 5915),(24275, 5050),(4835, 4835),(33815, 7065),(20855, 5805),(31655, 7030),(5735, 5735),(16535, 4510),(3575, 4475),(26075, 3825),(19595, 3645),(23915, 3790),(4475, 3575),(16355, 3430),(3395, 3395),(35225, 7400),(28745, 6320),(33065, 7190),(13625, 5900),(25505, 5030),(12545, 4820),(35045, 7395),(28565, 6315),(31805, 7180),(5885, 5885),(24245, 5020),(4805, 4805),(32525, 6975),(13085, 5685),(31445, 6970),(5525, 5675),(8765, 4390),(2285, 4385),(24785, 3735),(11825, 3525),(23705, 3730),(4265, 3515),(8585, 3310),(2105, 3305),(33935, 6860),(20975, 5600),(32855, 6830),(13415, 5540),(17735, 4310),(11255, 4280),(33755, 6855),(20795, 5595),(31595, 6820),(5675, 5525),(16475, 4300),(3515, 4265),(32495, 6795),(13055, 5505),(31415, 6790),(5495, 5495),(8735, 4210),(2255, 4205),(17015, 3015),(10535, 2985),(15935, 3010),(2975, 2975),(8375, 2950),(1895, 2945),(26165, 2540),(19685, 2360),(25085, 2510),(12125, 2300),(17525, 2150),(11045, 2120),(25985, 2535),(19505, 2355),(23825, 2500),(4385, 2285),(16265, 2140),(3305, 2105),(24725, 2475),(11765, 2265),(23645, 2470),(4205, 2255),(8525, 2050),(2045, 2045),(16985, 1935),(10505, 1905),(15905, 1930),(2945, 1895),(8345, 1870),(1865, 1865)]
end TriangleCoverDat
namespace TriangleCoverG7
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 7]
def cand : Array Nat := #[9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,27,28,29,30,31,33,34,35,36,37,38,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]
def witness : Array (Array Nat) := #[
#[0,470080,0,470080,0,489664,497212,1103297,470081,711617,861761,522304,470080,0,489665,1135121,881345,743441,470080,470080,536380,1024961,473345,633281,865025,541888,1056785,665105,470080,484360,470080,470080,470080,470080,490276,470080,488441,470080,880121,517816,470080],
#[470080,0,0,78400,97984,0,1109825,105532,78401,319937,130624,783425,78400,97985,0,1115537,803009,78400,351761,78400,1031489,144700,81665,241601,150208,786689,1037201,78400,273425,92680,78400,78400,78400,78400,78400,98596,96761,78400,126136,801785,78400],
#[0,0,0,19648,66,391746,476609,84929,67,32704,327536,719216,68,330800,722480,0,56,35,35,69,70,391750,71,72,249200,640880,0,632465,240785,73,35,35,35,421,482321,90641,20005,65956,56,56,35],
#[470080,78400,19648,0,0,0,718145,326465,52288,27196,65,391745,64,19649,411329,64,0,723857,332177,64,639809,248129,71872,66364,3329,395009,64,645521,253841,14344,64,64,64,64,64,64,47800,20260,18425,410105,64],
#[0,97984,66,0,0,783426,868289,111040,321008,6593,78403,1110896,78404,350384,56,35,1114160,0,35,78405,78406,78408,242672,783430,78407,1032560,1024145,0,260369,78409,35,35,35,78757,874001,144292,56,12305,98341,56,35],
#[489664,0,391746,0,783426,0,502720,789953,712688,398273,1104368,470083,470084,56,742064,35,1133744,35,0,470085,470088,470086,634352,861766,1026032,470087,1043729,652049,0,470089,35,35,35,470437,535972,795665,56,403985,56,490021,35],
#[497212,1109825,476609,718145,868289,502720,0,476608,0,476608,0,509248,476608,0,505985,1128593,897665,736913,476608,476608,542908,946625,479873,554945,871553,535360,476608,476608,476608,476608,978449,586769,476608,485176,509860,476608,485177,476608,876857,498232,476608],
#[1103297,105532,84929,326465,111040,789953,476608,0,0,84928,117568,0,84928,114305,0,1109009,819329,84928,345233,84928,953153,151228,88193,163265,143680,793217,84928,84928,84928,84928,958865,84928,195089,93496,84928,118180,93497,84928,106552,798521,84928],
#[470081,78401,67,52288,321008,712688,0,0,0,39232,6594,398274,6596,324272,715952,0,56,35,35,6597,6598,398278,6599,6600,170864,562544,37,37,37,6949,0,554129,162449,6601,475793,84113,39589,72484,56,56,35],
#[711617,319937,32704,27196,6593,398273,476608,84928,39232,0,0,0,6592,35969,427649,6592,0,717329,325649,6592,561473,169793,65344,72892,9857,401537,6592,6592,6592,6592,6592,567185,175505,15160,6592,6592,28216,39844,15161,406841,6592],
#[861761,130624,327536,65,78403,1104368,0,117568,6594,0,0,789954,84932,343856,56,35,1107632,0,35,84933,84934,84936,164336,789958,84935,954224,37,37,37,85285,945809,0,182033,84937,867473,150820,56,5777,117925,56,35],
#[522304,783425,719216,391745,1110896,470083,509248,0,398274,0,789954,0,476612,56,735536,35,1127216,35,0,476613,476616,476614,556016,868294,947696,476615,37,37,37,476965,965393,573713,0,476617,542500,789137,56,397457,56,509605,35],
#[470080,78400,68,64,78404,470084,476608,84928,6596,6592,84932,476612,0,0,0,35,0,35,35,74,483136,91456,13124,13120,91460,483140,49,49,49,3338,49,49,49,9866,2537,394217,75,785897,78411,470091,49],
#[0,97985,330800,19649,350384,56,0,114305,324272,35969,343856,56,0,0,56,0,56,0,35,76,77,78,56,78414,56,56,1729169,1650833,307492,56,1337489,1259153,229156,56,0,123281,56,44945,56,56,35],
#[489665,0,722480,411329,56,742064,505985,0,715952,427649,56,735536,0,56,0,0,56,35,0,391756,391758,391757,56,470094,56,56,1748753,699172,1572497,56,1357073,620836,1180817,56,514961,0,56,436625,56,56,35],
#[1135121,1115537,0,64,19,19,1128593,1109009,0,6592,19,19,19,0,0,0,19,49,49,0,49,49,19,49,19,19,1014658,49,49,19,1092994,49,49,19,49,49,0,49,19,19,49],
#[881345,803009,56,0,1114160,1133744,897665,819329,56,0,1107632,1127216,0,56,56,35,0,0,0,783436,783438,861774,56,783437,56,56,1090852,1670417,1592081,56,1012516,1278737,1200401,56,906641,828305,56,0,56,56,35],
#[743441,78400,19,723857,0,19,736913,84928,19,717329,0,19,19,0,19,49,0,0,49,0,49,49,19,49,19,19,49,622978,49,19,49,701314,49,19,49,49,19,49,0,19,49],
#[470080,351761,19,332177,19,0,476608,345233,19,325649,19,0,19,19,0,49,0,49,0,0,49,49,19,49,19,19,49,49,231298,19,49,49,309634,19,49,49,19,49,19,0,49],
#[470080,78400,69,64,78405,470085,476608,84928,6597,6592,84933,476613,74,76,391756,0,783436,0,0,0,79,391759,13477,783439,91813,483493,37,37,37,80,35,35,35,9005,5802,397482,81,789162,78417,470097,0],
#[536380,1031489,70,639809,78406,470088,542908,953153,6598,561473,84934,476616,483136,77,391758,49,783438,49,49,79,0,82,0,78418,0,83,1050257,658577,49,508032,971921,580241,49,527616,529444,49,736212,49,1127892,84,49],
#[1024961,144700,391750,248129,78408,470086,946625,151228,398278,169793,84936,476614,91456,78,391757,49,861774,49,49,391759,82,0,0,470098,391763,0,1030673,49,266897,116352,952337,49,188561,135936,49,137764,344532,49,391764,1108308,49],
#[473345,81665,71,71872,242672,634352,479873,88193,6599,65344,164336,556016,13124,56,56,35,56,35,35,13477,0,0,0,783443,85,391765,0,629201,237521,49996,0,550865,159185,30412,479057,87377,59173,33316,56,56,35],
#[633281,241601,72,66364,783430,861766,554945,163265,6600,72892,789958,868294,13120,78414,470094,49,783437,49,49,783439,78418,470098,783443,0,0,0,49,638993,247313,38016,49,560657,168977,57600,49,49,783444,59428,324948,716628,49],
#[865025,150208,249200,3329,78407,1026032,871553,143680,170864,9857,84935,947696,91460,56,56,35,56,35,35,91813,0,391763,85,0,0,783445,1020881,0,257105,128332,942545,0,178769,108748,870737,111652,56,9041,137509,56,35],
#[541888,786689,640880,395009,1032560,470087,535360,793217,562544,401537,954224,476615,483140,56,56,35,56,35,35,483493,83,0,391765,0,783445,0,1040465,648785,0,520012,962129,570449,0,500428,503332,792401,56,400721,56,529189,35],
#[1056785,1037201,0,64,1024145,1043729,476608,84928,21,6592,21,21,49,1729169,1748753,1014658,1090852,49,49,21,1050257,1030673,0,49,1020881,1040465,0,49,49,0,1151746,49,49,21,49,49,0,49,1020880,1040464,1543273],
#[665105,78400,632465,645521,0,652049,476608,84928,21,6592,21,21,49,1650833,699172,49,1670417,622978,49,21,658577,49,629201,638993,0,648785,49,0,49,0,49,760066,49,21,49,49,629200,49,0,648784,1523689],
#[470080,273425,240785,253841,260369,0,476608,84928,21,6592,21,21,49,307492,1572497,49,1592081,49,231298,21,49,266897,237521,247313,257105,0,49,49,0,0,49,49,368386,21,49,49,237520,49,257104,0,1504105],
#[484360,92680,73,14344,78409,470089,476608,84928,6949,6592,85285,476965,3338,56,56,35,56,35,35,80,508032,116352,49996,38016,128332,520012,0,0,0,0,35,35,35,86,479056,87376,9397,9040,87733,479413,0],
#[470080,78400,19,64,19,19,978449,958865,0,6592,945809,965393,49,1337489,1357073,1092994,1012516,49,49,19,971921,952337,0,49,942545,962129,1151746,49,49,19,0,49,49,0,49,49,0,49,942544,962128,1934953],
#[470080,78400,19,64,19,19,586769,84928,554129,567185,0,573713,49,1259153,620836,49,1278737,701314,49,19,580241,49,550865,560657,0,570449,49,760066,49,19,49,0,49,0,49,49,550864,49,0,570448,1915369],
#[470080,78400,19,64,19,19,476608,195089,162449,175505,182033,0,49,229156,1180817,49,1200401,49,309634,19,49,188561,159185,168977,178769,0,49,49,368386,19,49,49,0,0,49,49,159184,49,178768,0,1895785],
#[470080,78400,421,64,78757,470437,485176,93496,6601,15160,84937,476617,9866,56,56,35,56,35,35,9005,527616,135936,30412,57600,108748,500428,37,37,37,86,0,0,0,0,472528,80848,2869,2512,81205,472885,0],
#[490276,78400,482321,64,874001,535972,509860,84928,475793,6592,867473,542500,2537,0,514961,49,906641,49,49,5802,529444,49,479057,49,870737,503332,49,49,49,479056,49,49,49,472528,0,49,0,49,0,511696,49],
#[470080,98596,90641,64,144292,795665,476608,118180,84113,6592,150820,789137,394217,123281,0,49,828305,49,49,397482,49,137764,87377,49,111652,792401,49,49,49,87376,49,49,49,80848,49,0,0,49,120016,0,49],
#[488441,96761,20005,47800,56,56,485177,93497,39589,28216,56,56,75,56,56,0,56,35,35,81,736212,344532,59173,783444,56,56,0,629200,237520,9397,0,550864,159184,2869,0,0,0,41680,56,56,0],
#[470080,78400,65956,20260,12305,403985,476608,84928,72484,39844,5777,397457,785897,44945,436625,49,0,49,49,789162,49,49,33316,59428,9041,400721,49,49,49,9040,49,49,49,2512,49,49,41680,0,0,0,49],
#[880121,126136,56,18425,98341,56,876857,106552,56,15161,117925,56,78411,56,56,35,56,0,35,78417,1127892,391764,56,324948,137509,56,1020880,0,257104,87733,942544,0,178768,81205,0,120016,56,0,0,56,0],
#[517816,801785,56,410105,56,490021,498232,798521,56,406841,56,509605,470091,56,56,35,56,35,0,470097,84,1108308,56,716628,56,529189,1040464,648784,0,479413,962128,570448,0,472885,511696,0,56,0,56,0,0],
#[470080,78400,19,64,19,19,476608,84928,19,6592,19,19,49,19,19,49,19,49,49,0,49,49,19,49,19,19,1543273,1523689,1504105,0,1934953,1915369,1895785,0,49,49,0,49,0,0,0]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
end TriangleCoverG7
namespace TriangleCoverG9
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 9]
def cand : Array Nat := #[3,5,6,7,10,12,14,15,17,18,19,20,21,22,23,24,26,27,28,29,30,31,33,34,35,36,37,38,39,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]
def witness : Array (Array Nat) := #[
#[0,50,50,0,52,50,1038017,50,50,50,0,50,1018432,1038016,50,50,1743041,50,1070656,49,49,1045768,22,22,0,50,1021697,1041281,50,52,49,49,1049849,50,49,49,22,49,49,1754873,49,1079224,517816,49],
#[50,0,50,0,50,52,646337,50,50,50,626752,50,0,646336,50,50,678976,49,1664705,50,49,654088,22,50,630017,22,0,649601,50,49,52,49,658169,49,50,49,22,49,49,687544,49,1676537,517816,49],
#[50,50,0,0,52,52,0,50,50,50,235072,50,254656,0,50,50,1566785,49,1586369,49,50,22,50,56,238337,56,257921,0,50,49,49,52,484360,49,49,50,22,49,49,488441,49,880121,517816,49],
#[0,0,0,0,78400,64,470080,0,476608,84928,470080,6592,470080,470080,0,470080,470080,1135121,470080,743441,470080,470080,536380,1024961,470080,633281,470080,470080,0,1056785,665105,470080,470080,470080,470080,470080,470080,490276,470080,470080,470080,470080,470080,470080],
#[52,50,52,78400,0,52,0,52,50,28,78401,50,130624,783425,49,28,0,52,803009,49,52,28,52,28,81665,52,150208,786689,49,52,49,52,92680,49,49,49,28,49,28,96761,49,126136,801785,49],
#[50,52,52,64,52,0,0,52,50,50,52288,28,65,391745,49,28,411329,49,0,52,52,28,52,52,71872,28,3329,395009,49,49,52,52,14344,49,49,49,28,49,49,47800,28,18425,410105,49],
#[1038017,646337,0,470080,0,0,0,0,502720,789953,489664,398273,489664,489664,489664,510268,489664,1103909,489664,712229,0,489664,489664,1054337,489664,662657,489664,489664,489664,1043729,652049,0,489664,489664,489664,489664,489664,535972,795665,489664,403985,489664,489664,489664],
#[50,50,50,0,52,52,0,0,49,49,1911953,49,1931537,522304,49,49,1893797,49,1897061,49,49,0,49,49,2303633,49,2323217,541888,49,49,49,49,0,49,49,49,19,49,49,1908688,49,1928272,517816,49],
#[50,50,50,476608,50,50,502720,49,0,50,0,50,0,509248,50,87,505985,50,897665,50,49,517000,1277535,50,479873,50,871553,535360,49,49,49,49,530056,50,50,49,485176,88,49,485177,49,876857,498232,49],
#[50,50,50,84928,44,50,789953,49,50,0,0,50,117568,0,50,26,0,50,819329,49,50,26,50,56,88193,50,143680,793217,49,49,49,49,484360,50,49,50,93496,49,56,93497,49,106552,798521,49],
#[0,626752,235072,470080,78401,52288,489664,1911953,0,0,0,39232,470081,470081,0,477833,470081,0,470081,748133,470081,470081,513737,1729985,470081,633280,470081,470081,470081,1761809,666532,470081,470081,0,554129,162449,470081,475793,84113,470081,72484,470081,470081,470081],
#[50,50,50,6592,50,44,398273,49,50,50,39232,0,0,0,50,26,427649,49,0,50,50,26,50,50,65344,56,9857,401537,49,49,49,49,484360,49,50,50,15160,49,49,28216,56,15161,406841,49],
#[1018432,0,254656,470080,130624,65,489664,1931537,0,117568,470081,0,0,861761,0,869513,861761,1139813,861761,0,861761,861761,905417,1024960,861761,1651649,861761,861761,861761,1058212,1683473,861761,861761,945809,0,182033,861761,867473,150820,861761,5777,861761,861761,861761],
#[1038016,646336,0,470080,783425,391745,489664,522304,509248,0,470081,0,861761,0,0,504556,522304,522304,522304,522304,0,522304,522304,1051072,522304,659392,522304,522304,522304,522304,522304,522304,522304,965393,573713,0,522304,542500,789137,522304,397457,522304,522304,522304],
#[50,50,50,0,49,49,489664,49,50,50,0,50,0,0,0,49,489665,49,881345,49,49,0,49,49,473345,49,865025,541888,49,49,49,49,484360,49,49,49,0,49,49,488441,49,880121,517816,49],
#[50,50,50,470080,44,44,510268,49,87,42,477833,42,869513,504556,49,0,0,35,0,35,35,477832,3351,56,473345,56,865025,541888,49,49,49,49,484360,49,49,49,89,11919,41,481913,41,873593,537400,49],
#[1743041,678976,1566785,470080,0,411329,489664,1893797,505985,0,470081,427649,861761,522304,489665,0,0,0,489665,715493,0,489665,489665,1759361,489665,665920,489665,489665,489665,1748753,699172,1572497,489665,1357073,620836,1180817,489665,514961,0,489665,436625,489665,489665,489665],
#[50,49,49,1135121,52,49,1103909,49,50,50,0,49,1139813,522304,49,19,0,0,1107173,49,49,0,49,49,2153489,49,1136548,541888,49,49,49,49,1131856,49,49,49,19,49,49,0,49,1164496,517816,49],
#[1070656,1664705,1586369,470080,803009,0,489664,1897061,897665,819329,470081,0,861761,522304,881345,0,489665,1107173,0,0,0,881345,881345,1057600,881345,1681025,881345,881345,881345,1090852,1670417,1592081,881345,1012516,1278737,1200401,881345,906641,828305,881345,0,881345,881345,881345],
#[49,50,49,743441,49,52,712229,49,50,49,748133,50,0,522304,49,19,715493,49,0,0,49,0,49,49,744868,49,2075153,541888,49,49,49,49,740176,49,49,49,19,49,49,772816,49,0,517816,49],
#[49,49,50,470080,52,52,0,49,49,50,470081,50,861761,0,49,19,0,49,0,49,0,0,49,49,473345,49,865025,541888,49,49,49,49,484360,49,49,49,19,49,49,488441,49,880121,0,49],
#[1045768,654088,38,470080,44,44,489664,0,517000,42,470081,42,861761,522304,0,477832,489665,0,881345,0,0,0,1666769,44,473345,44,865025,541888,35,1053520,661840,37,484360,35,35,35,90,524752,41,488441,41,880121,517816,0],
#[38,38,50,536380,52,52,489664,49,1277535,50,513737,50,905417,522304,49,3351,489665,49,881345,49,49,1666769,0,44,0,44,0,478444,35,37,37,49,503944,35,35,49,511288,1666767,49,508025,49,899705,517816,49],
#[38,50,56,1024961,44,52,1054337,49,50,56,1729985,50,1024960,1051072,49,56,1759361,49,1057600,49,49,28,28,0,0,56,1028225,0,56,28,49,56,1033529,56,49,56,28,49,56,1738553,49,1033528,1046584,49],
#[0,630017,238337,470080,81665,71872,489664,2303633,479873,88193,470081,65344,861761,522304,473345,473345,489665,2153489,881345,744868,473345,473345,0,0,0,636545,473345,473345,0,0,629201,237521,473345,0,550865,159185,473345,479057,87377,473345,33316,473345,473345,473345],
#[50,38,56,633281,52,44,662657,49,50,50,633280,56,1651649,659392,49,56,665920,49,1681025,49,49,28,28,56,636545,0,0,0,56,49,28,56,641849,49,56,56,28,49,49,641848,56,1660217,654904,49],
#[1021697,0,257921,470080,150208,3329,489664,2323217,871553,143680,470081,9857,861761,522304,865025,865025,489665,1136548,881345,2075153,865025,865025,0,1028225,473345,0,0,865025,0,1020881,0,257105,865025,942545,0,178769,865025,870737,111652,865025,9041,865025,865025,865025],
#[1041281,649601,0,470080,786689,395009,489664,541888,535360,793217,470081,401537,861761,522304,541888,541888,489665,541888,881345,541888,541888,541888,478444,0,473345,0,865025,0,0,1040465,648785,0,541888,962129,570449,0,541888,503332,792401,541888,400721,541888,541888,541888],
#[50,50,50,0,49,49,489664,49,49,49,470081,49,861761,522304,49,49,489665,49,881345,49,49,19,19,56,0,56,0,0,0,49,49,49,0,49,49,49,0,49,49,488441,49,880121,517816,49],
#[52,49,49,1056785,52,49,1043729,49,49,49,1761809,49,1058212,522304,49,49,1748753,49,1090852,49,49,1053520,21,44,0,49,1020881,1040465,49,0,49,49,0,49,49,49,21,49,49,0,49,1020880,1040464,49],
#[49,52,49,665105,49,52,652049,49,49,49,666532,49,1683473,522304,49,49,699172,49,1670417,49,49,661840,21,49,629201,44,0,648785,49,49,0,49,0,49,49,49,21,49,49,629200,49,0,648784,49],
#[49,49,52,470080,52,52,0,49,49,49,470081,49,861761,522304,49,49,1572497,49,1592081,49,49,21,49,56,237521,56,257105,0,49,49,49,0,0,49,49,49,21,49,49,237520,49,257104,0,49],
#[1049849,658169,484360,470080,92680,14344,489664,0,530056,484360,470081,484360,861761,522304,484360,484360,489665,1131856,881345,740176,484360,484360,503944,1033529,473345,641849,865025,541888,0,0,0,0,0,484360,484360,484360,484360,479056,87376,484360,9040,484360,484360,0],
#[50,49,49,470080,49,49,489664,49,50,50,0,49,945809,965393,49,49,1357073,49,1012516,49,49,19,19,56,0,49,942545,962129,49,49,49,49,484360,0,49,49,0,49,49,0,49,942544,962128,49],
#[49,50,49,470080,49,49,489664,49,50,49,554129,50,0,573713,49,49,620836,49,1278737,49,49,19,19,49,550865,56,0,570449,49,49,49,49,484360,49,0,49,0,49,49,550864,49,0,570448,49],
#[49,49,50,470080,49,49,489664,49,49,50,162449,50,182033,0,49,49,1180817,49,1200401,49,49,19,49,56,159185,56,178769,0,49,49,49,49,484360,49,49,0,0,49,49,159184,49,178768,0,49],
#[38,38,38,470080,44,44,489664,35,485176,93496,470081,15160,861761,522304,0,89,489665,35,881345,35,35,90,511288,44,473345,44,865025,541888,0,37,37,37,484360,0,0,0,0,472528,80848,488441,2512,880121,517816,0],
#[49,49,49,490276,49,49,535972,49,88,49,475793,49,867473,542500,49,11919,514961,49,906641,49,49,524752,1666767,49,479057,49,870737,503332,49,49,49,49,479056,49,49,49,472528,0,49,0,49,0,511696,49],
#[49,49,49,470080,44,49,795665,49,49,56,84113,49,150820,789137,49,25,0,49,828305,49,49,25,49,56,87377,49,111652,792401,49,49,49,49,87376,49,49,49,80848,49,0,0,49,120016,0,49],
#[1754873,687544,488441,470080,96761,47800,489664,1908688,485177,93497,470081,28216,861761,522304,488441,481913,489665,0,881345,772816,488441,488441,508025,1738553,473345,641848,865025,541888,488441,0,629200,237520,484360,0,550864,159184,488441,0,0,0,41680,488441,488441,0],
#[49,49,49,470080,49,44,403985,49,49,49,72484,56,5777,397457,49,25,436625,49,0,49,49,25,49,49,33316,56,9041,400721,49,49,49,49,9040,49,49,49,2512,49,49,41680,0,0,0,49],
#[1079224,1676537,880121,470080,126136,18425,489664,1928272,876857,106552,470081,15161,861761,522304,880121,873593,489665,1164496,881345,0,880121,880121,899705,1033528,473345,1660217,865025,541888,880121,1020880,0,257104,484360,942544,0,178768,880121,0,120016,488441,0,0,880121,0],
#[517816,517816,517816,470080,801785,410105,489664,517816,498232,798521,470081,406841,861761,522304,517816,537400,489665,517816,881345,517816,0,517816,517816,1046584,473345,654904,865025,541888,517816,1040464,648784,0,484360,962128,570448,0,517816,511696,0,488441,0,880121,0,0],
#[49,49,49,470080,49,49,489664,49,49,49,470081,49,861761,522304,49,49,489665,49,881345,49,49,0,49,49,473345,49,865025,541888,49,49,49,49,0,49,49,49,0,49,49,0,49,0,0,0]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
end TriangleCoverG9
namespace TriangleCoverG11
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 11]
def cand : Array Nat := #[5,6,7,12,13,14,17,18,19,20,21,22,23,24,25,26,28,29,30,31,33,34,35,36,37,38,39,45,46,47,51,53,54,55,57,58,59,60,61,62,63]
def witness : Array (Array Nat) := #[
#[0,626753,0,634505,0,646337,595132,1494977,626752,626753,0,646336,1526801,705089,1645121,678976,1664705,725285,626753,626753,670409,1416641,630017,626753,0,649601,1448465,646949,626753,626753,626753,568612,626753,626753,626753,626753,626753,626753,626753,626753,626753],
#[626753,0,0,242825,254657,0,1501505,203452,235072,235073,254656,0,1507217,313409,287296,1566785,1586369,235073,333605,235073,1423169,278729,238337,235073,257921,0,1428881,235073,255269,235073,235073,235073,176932,235073,235073,235073,235073,235073,235073,235073,235073],
#[0,0,0,64,66,391746,476608,84928,67,6592,327536,719216,0,68,330800,722480,56,35,35,69,70,391750,71,72,249200,640880,0,632465,240785,73,35,35,35,421,482321,90641,20005,65956,56,56,35],
#[634505,242825,64,0,0,0,721409,329729,52288,14140,65,391745,19648,40252,19649,411329,0,720593,328913,19648,643073,251393,71872,19648,3329,395009,19648,642257,250577,14344,19648,19648,19648,19648,559127,167447,47800,676,18425,410105,19648],
#[0,254657,66,0,0,91,868289,111040,314480,6593,334064,56,35,92,217294,1502576,1505840,0,35,93,94,1194694,236144,1175110,255728,56,35,0,260369,18426,35,35,35,56,874001,144292,157093,12305,176677,56,35],
#[646337,0,391746,0,91,0,502720,789953,706160,398273,56,725744,35,391772,1496048,608974,1525424,35,0,391773,1273030,391774,627824,1253446,56,647408,35,652049,0,410106,35,35,35,56,535972,795665,548773,403985,56,568357,35],
#[595132,1501505,476608,721409,868289,502720,0,476609,0,476609,0,509248,1520273,471305,0,505985,897665,756497,476609,476609,494153,1338305,479873,554944,871553,535360,476609,476609,476609,476609,1370129,588196,476609,485176,508433,476609,485177,476609,876857,498232,476609],
#[1494977,203452,84928,329729,111040,789953,476609,0,0,84929,117568,0,1500689,79625,114305,0,819329,84929,364817,84929,1344833,102473,88193,163264,143680,793217,84929,84929,84929,84929,1350545,84929,196516,93496,84929,116753,93497,84929,106552,798521,84929],
#[626752,235072,67,52288,314480,706160,0,0,0,39232,317744,709424,0,95,96,391776,56,35,35,65914,97,391777,98,26184,56,56,35,632465,240785,26533,0,554129,162449,46117,475793,84113,99,72484,56,56,35],
#[626753,235073,6592,14140,6593,398273,476609,84929,39232,0,0,0,32704,54124,35969,427649,0,32704,32704,32704,561472,169792,65344,32704,9857,401537,32704,32704,32704,32704,32704,32704,32704,15160,32704,32704,28216,32704,15161,406841,32704],
#[0,254656,327536,65,334064,56,0,117568,317744,0,0,56,0,100,363440,56,56,0,35,101,102,254670,56,156750,56,56,35,632465,240785,56,945809,0,182033,56,867473,150820,56,5777,56,56,35],
#[646336,0,719216,391745,56,725744,509248,0,709424,0,56,0,0,391780,56,755120,56,35,0,391781,646350,391782,56,548430,56,56,35,632465,240785,56,965393,573713,0,56,542500,789137,56,397457,56,56,35],
#[1526801,1507217,0,19648,19,19,1520273,1500689,0,32704,0,0,0,49,19,19,19,49,49,0,49,49,19,49,19,19,49,632465,240785,19,1484674,49,49,0,482321,90641,19,65956,19,19,49],
#[705089,313409,68,40252,92,391772,471305,79625,95,54124,100,391780,49,0,0,0,0,710801,319121,7820,483137,91457,3359,26176,3364,395044,49,552599,160919,14348,49,49,49,2523,488849,97169,11927,46372,11932,403612,49],
#[1645121,287296,330800,19649,217294,1496048,0,114305,96,35969,363440,56,35,0,0,103,1499312,0,35,232371,104,1194721,86000,1181638,56,56,35,1650833,307492,163621,1337489,1259153,229156,56,0,123281,12336,44945,196261,56,35],
#[678976,1566785,722480,411329,1502576,608974,505985,0,391776,427649,56,755120,35,0,103,0,1518896,35,0,624051,1273057,391784,477680,1259974,56,56,35,699172,1572497,555301,1357073,620836,1180817,56,514961,0,404016,436625,56,587941,35],
#[1664705,1586369,56,0,1505840,1525424,897665,819329,56,0,56,56,35,0,1499312,1518896,0,0,0,105,1273062,1194726,56,1175117,56,56,35,1670417,1592081,56,1012516,1278737,1200401,56,906641,828305,56,0,56,56,35],
#[725285,235073,19,720593,0,19,756497,84929,19,32704,0,19,49,710801,0,19,0,0,49,0,49,49,19,49,19,19,49,572795,240785,19,49,49,49,19,592379,90641,19,65956,0,19,49],
#[626753,333605,19,328913,19,0,476609,364817,19,32704,19,0,49,319121,19,0,0,49,0,0,49,49,19,49,19,19,49,632465,181115,19,49,49,49,19,482321,200699,19,65956,19,0,49],
#[626753,235073,69,19648,93,391773,476609,84929,65914,32704,101,391781,0,7820,232371,624051,105,0,0,0,106,391786,33061,1175119,56,56,35,632465,240785,18429,35,35,35,5793,482321,90641,28582,65956,18461,410141,0],
#[670409,1423169,70,643073,94,1273030,494153,1344833,97,561472,102,646350,49,483137,104,1273057,1273062,49,49,106,0,107,0,156754,0,108,1441937,678161,2285324,18430,1363601,607780,49,658590,501905,2122124,12337,712126,18462,652062,49],
#[1416641,278729,391750,251393,1194694,391774,1338305,102473,391777,169792,254670,391782,49,91457,1194721,391784,1194726,49,49,391786,107,0,0,548434,391788,0,1422353,2280020,286481,410110,1344017,49,216100,266910,2129876,110225,404017,320446,260382,410142,49],
#[630017,238337,71,71872,236144,627824,479873,88193,98,65344,56,56,35,3359,86000,477680,56,35,35,33061,0,0,0,1175123,239408,631088,0,629201,237521,18431,0,550865,159185,65701,479057,87377,10859,33316,56,56,35],
#[626753,235073,72,19648,1175110,1253446,554944,163264,26184,32704,156750,548430,49,26176,1181638,1259974,1175117,49,49,1175119,156754,548434,1175123,0,0,0,35,632465,240785,18432,49,35,35,789156,719878,328198,54336,65956,318420,710100,49],
#[0,257921,249200,3329,255728,56,871553,143680,56,9857,56,56,35,3364,56,56,56,35,35,56,0,391788,239408,0,0,56,0,0,257105,244712,942545,0,178769,56,870737,111652,56,9041,56,56,35],
#[649601,0,640880,395009,56,647408,535360,793217,56,401537,56,56,35,395044,56,56,56,35,35,56,108,0,631088,0,56,0,0,648785,0,636392,962129,570449,0,56,503332,792401,56,400721,56,56,35],
#[1448465,1428881,0,19648,19,19,476609,84929,19,32704,19,19,49,49,19,19,19,49,49,19,1441937,1422353,0,19,0,0,0,2310620,2291036,0,1563010,49,49,0,482321,90641,19,65956,19,19,49],
#[646949,235073,632465,642257,0,652049,476609,84929,632465,32704,632465,632465,632465,552599,1650833,699172,1670417,572795,632465,632465,678161,2280020,629201,632465,0,648785,2310620,0,632465,0,632465,726202,632465,632465,773122,2200154,629200,632465,0,648784,2231978],
#[626753,255269,240785,250577,260369,0,476609,84929,240785,32704,240785,240785,240785,160919,307492,1572497,1592081,240785,181115,240785,2285324,286481,237521,240785,257105,0,2291036,632465,0,0,240785,240785,334522,240785,2206682,381442,237520,240785,257104,0,2212394],
#[626753,235073,73,14344,18426,410106,476609,84929,26533,32704,56,56,35,14348,163621,555301,56,35,35,18429,18430,410110,18431,18432,244712,636392,0,0,0,0,35,35,35,14701,479056,87376,12307,9040,166070,557750,0],
#[626753,235073,19,19648,19,19,1370129,1350545,0,32704,945809,965393,1484674,49,1337489,1357073,1012516,49,49,19,1363601,1344017,0,49,942545,962129,1563010,632465,240785,19,0,49,49,0,2147420,2127836,0,65956,942544,962128,1954537],
#[568612,235073,19,19648,19,19,588196,84929,554129,32704,0,573713,49,49,1259153,620836,1278737,49,49,19,607780,49,550865,19,0,570449,49,726202,240785,19,49,0,49,0,766186,90641,550864,65956,0,570448,49],
#[626753,176932,19,19648,19,19,476609,196516,162449,32704,182033,0,49,49,229156,1180817,1200401,49,49,19,49,216100,159185,19,178769,0,49,632465,334522,19,49,49,0,0,482321,374506,159184,65956,178768,0,49],
#[626753,235073,421,19648,56,56,485176,93496,46117,15160,56,56,0,2523,56,56,56,35,35,5793,658590,266910,65701,789156,56,56,0,632465,240785,14701,0,0,0,0,472528,80848,54685,2512,56,56,0],
#[626753,235073,482321,559127,874001,535972,508433,84929,475793,32704,867473,542500,482321,488849,0,514961,906641,592379,482321,482321,501905,2129876,479057,719878,870737,503332,482321,773122,2206682,479056,2147420,766186,482321,472528,0,482321,0,482321,0,511696,2225450],
#[626753,235073,90641,167447,144292,795665,476609,116753,84113,32704,150820,789137,90641,97169,123281,0,828305,90641,200699,90641,2122124,110225,87377,328198,111652,792401,90641,2200154,381442,87376,2127836,90641,374506,80848,482321,0,0,90641,120016,0,2205866],
#[626753,235073,20005,47800,157093,548773,485177,93497,99,28216,56,56,35,11927,12336,404016,56,35,35,28582,12337,404017,10859,54336,56,56,35,629200,237520,12307,0,550864,159184,54685,0,0,0,41680,159542,551222,0],
#[626753,235073,65956,676,12305,403985,476609,84929,72484,32704,5777,397457,65956,46372,44945,436625,0,65956,65956,65956,712126,320446,33316,65956,9041,400721,65956,632465,240785,9040,65956,65956,65956,2512,482321,90641,41680,0,0,0,65956],
#[626753,235073,56,18425,176677,56,876857,106552,56,15161,56,56,35,11932,196261,56,56,0,35,18461,18462,260382,56,318420,56,56,35,0,257104,166070,942544,0,178768,56,0,120016,159542,0,0,56,0],
#[626753,235073,56,410105,56,568357,498232,798521,56,406841,56,56,35,403612,56,587941,56,35,0,410141,652062,410142,56,710100,56,56,35,648784,0,557750,962128,570448,0,56,511696,0,551222,0,56,0,0],
#[626753,235073,19,19648,19,19,476609,84929,19,32704,19,19,49,49,19,19,19,49,49,0,49,49,19,49,19,19,49,2231978,2212394,0,1954537,49,49,0,2225450,2205866,0,65956,0,0,0]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
end TriangleCoverG11
namespace TriangleCoverG25
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 25]
def cand : Array Nat := #[3,5,6,7,10,11,12,13,14,15,18,19,20,21,22,23,26,28,30,31,33,34,35,36,37,38,39,43,45,46,47,51,53,54,55,58,59,60,61,62,63]
def witness : Array (Array Nat) := #[
#[0,1723457,1723457,0,1731209,0,1883393,1018433,1038017,1903589,1339529,0,1491713,1018432,1038016,1511909,1743041,1070656,1723457,1723457,1767113,1723457,0,1410112,1021697,1041281,1430308,1743653,1723457,1723457,1723457,1351973,1723457,1723457,1723457,1723457,1723457,1723457,1723457,1723457,1723457],
#[1723457,0,1645121,0,1889921,626753,1652873,0,646337,1923173,1498241,626752,1261193,0,646336,1531493,678976,1664705,1645121,1645121,1688777,1416640,630017,1645121,0,649601,1449892,1645121,1665317,1645121,1645121,1645121,1273637,1645121,1645121,1645121,1645121,1645121,1645121,1645121,1645121],
#[1723457,1645121,0,0,249964,235073,269548,254657,0,287296,171628,235072,191212,254656,0,287296,1566785,1586369,287296,287296,1423168,287296,238337,287296,257921,0,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296,287296],
#[0,0,0,0,78400,330800,64,350384,56,0,84928,324272,6592,343856,56,0,56,56,35,76,77,78,56,78414,56,56,0,1729169,1650833,307492,56,1337489,1259153,229156,56,123281,56,44945,56,56,35],
#[1731209,1889921,249964,78400,0,0,97985,97984,0,1889105,96557,78401,355841,130624,783425,97985,0,803009,323813,97985,1739777,97985,81665,274240,150208,786689,97985,1738961,1812503,242212,92680,97985,97985,97985,97985,79013,96761,206615,126136,801785,97985],
#[0,626753,235073,330800,0,0,19648,217294,1496048,0,84929,96,32704,363440,56,35,103,1499312,35,232371,104,1194721,86000,1181638,56,56,35,0,632465,240785,163621,1337489,1259153,229156,56,90641,12336,65956,196261,56,35],
#[1883393,1652873,269548,64,97985,19648,0,0,0,1882577,362369,52288,18221,65,391745,19649,411329,0,343397,19649,1661441,280768,71872,19649,3329,395009,19649,1805975,1660625,261796,14344,19649,19649,19649,19649,200087,47800,677,18425,410105,19649],
#[1018433,0,254657,350384,97984,217294,0,0,1489520,0,111040,356912,6593,78432,56,35,1492784,78439,35,229107,78440,1201222,56,1175137,7664,56,35,1024145,0,260369,183205,1337489,1259153,229156,56,144292,202789,12305,90672,56,35],
#[1038017,646337,0,56,0,1496048,0,1489520,0,0,789953,56,398273,56,56,35,1512368,1531952,0,470121,1273037,1201254,56,1181670,56,56,35,1043729,652049,0,56,1337489,1259153,229156,56,795665,56,403985,56,56,35],
#[1903589,1923173,287296,0,1889105,0,1882577,0,0,0,114305,19,35969,19,19,49,19,19,49,0,49,49,19,49,19,19,49,1826171,1845755,307492,0,1337489,1259153,229156,19,123281,19,44945,19,19,49],
#[1339529,1498241,171628,84928,96557,84929,362369,111040,789953,114305,0,0,114305,117568,0,1497425,0,819329,330341,114305,1348097,114305,88193,195904,143680,793217,114305,114305,114305,114305,114305,1347281,1420823,163876,93496,85541,93497,284951,106552,798521,114305],
#[0,626752,235072,324272,78401,96,52288,356912,56,35,0,0,39232,295630,1887728,0,6631,1890992,35,310707,6632,1586401,79472,1573318,56,56,35,1729169,1650833,307492,56,0,554129,162449,241957,84113,5808,72484,274597,56,35],
#[1491713,1261193,191212,6592,355841,32704,18221,6593,398273,35969,114305,39232,0,0,0,1490897,427649,0,349925,35969,1269761,202432,65344,35969,9857,401537,35969,35969,35969,35969,35969,1414295,1268945,183460,15160,278423,28216,7205,15161,406841,35969],
#[1018432,0,254656,343856,130624,363440,65,78432,56,35,117568,295630,0,0,1881200,0,1884464,84967,35,307443,84968,1592902,56,1566817,1136,56,35,1729169,1650833,307492,56,945809,0,182033,261541,150820,281125,5777,84144,56,35],
#[1038016,646336,0,56,783425,56,391745,56,56,35,0,1887728,0,1881200,0,0,1904048,1923632,0,476649,1664717,1592934,56,1573350,56,56,35,1729169,1650833,307492,56,965393,573713,0,56,789137,56,397457,56,56,35],
#[1511909,1531493,287296,0,97985,19,19649,19,19,49,1497425,0,1490897,0,0,0,19,19,49,0,49,49,19,49,19,19,49,1729169,1650833,307492,19,1434491,1454075,229156,0,123281,19,44945,19,19,49],
#[1743041,678976,1566785,56,0,103,411329,1492784,1512368,35,0,6631,427649,1884464,1904048,35,0,109,0,1472716,1279592,1201256,56,1181662,56,56,35,1748753,699172,1572497,56,1357073,620836,1180817,56,0,5815,436625,1410469,1430053,35],
#[1070656,1664705,1586369,56,803009,1499312,0,78439,1531952,35,819329,1890992,0,84967,1923632,35,109,0,0,1469452,1357928,1201246,56,1181672,56,56,35,1090852,1670417,1592081,56,1012516,1278737,1200401,56,828305,1416997,0,84151,1449637,35],
#[1723457,1645121,287296,19,323813,19,343397,19,0,49,330341,19,349925,19,0,49,0,0,0,0,49,49,19,49,19,19,49,1729169,1650833,307492,19,1337489,1259153,229156,19,168059,19,187643,19,0,49],
#[1723457,1645121,287296,76,97985,232371,19649,229107,470121,0,114305,310707,35969,307443,476649,0,1472716,1469452,0,0,110,1201258,56,1181674,56,56,35,1729169,1650833,307492,12316,1337489,1259153,229156,5788,123281,212583,44945,209319,475833,0],
#[1767113,1688777,1423168,77,1739777,104,1661441,78440,1273037,49,1348097,6632,1269761,84968,1664717,49,1279592,1357928,49,110,0,182891,0,163307,0,111,1469476,1774865,1696529,1893694,12317,1383185,1304849,1502014,5789,2125388,5816,2047052,84152,1278749,49],
#[1723457,1416640,287296,78,97985,1194721,280768,1201222,1201254,49,114305,1586401,202432,1592902,1592934,49,1201256,1201246,49,1201258,182891,0,0,1410130,1201260,0,35,1729169,1888390,307492,12318,1337489,1496710,229156,5790,123281,1200433,380422,1209790,1209822,49],
#[0,630017,238337,56,81665,86000,71872,56,56,35,88193,79472,65344,56,56,35,56,56,35,56,0,0,0,1181676,56,56,0,0,629201,237521,56,0,550865,159185,56,87377,97832,33316,56,56,35],
#[1410112,1645121,287296,78414,274240,1181638,19649,1175137,1181670,49,195904,1573318,35969,1566817,1573350,49,1181662,1181672,49,1181674,163307,1410130,1181676,0,0,0,35,1881862,1650833,307492,90654,1490182,1259153,229156,84126,373894,1190206,44945,1180849,1190238,49],
#[1021697,0,257921,56,150208,56,3329,7664,56,35,143680,56,9857,1136,56,35,56,56,35,56,0,1201260,56,0,0,56,0,1020881,0,257105,56,942545,0,178769,56,111652,56,9041,19496,56,35],
#[1041281,649601,0,56,786689,56,395009,56,56,35,793217,56,401537,56,56,35,56,56,35,56,111,0,56,0,56,0,0,1040465,648785,0,56,962129,570449,0,56,792401,56,400721,56,56,35],
#[1430308,1449892,287296,0,97985,19,19649,19,19,49,114305,19,35969,19,19,49,19,19,49,19,1469476,19,0,19,0,0,0,1902058,1921642,307492,0,1510378,1529962,229156,0,123281,19,44945,19,19,49],
#[1743653,1645121,287296,1729169,1738961,0,1805975,1024145,1043729,1826171,114305,1729169,35969,1729169,1729169,1729169,1748753,1090852,1729169,1729169,1774865,1729169,0,1881862,1020881,1040465,1902058,0,1729169,1729169,0,2140280,1729169,1729169,1729169,2131100,0,2196890,1020880,1040464,2217086],
#[1723457,1665317,287296,1650833,1812503,632465,1660625,0,652049,1845755,114305,1650833,35969,1650833,1650833,1650833,699172,1670417,1650833,1650833,1696529,1888390,629201,1650833,0,648785,1921642,1729169,0,1650833,0,1650833,2061944,1650833,1650833,2203418,629200,2052764,0,648784,2236670],
#[1723457,1645121,287296,307492,242212,240785,261796,260369,0,307492,114305,307492,35969,307492,307492,307492,1572497,1592081,307492,307492,1893694,307492,237521,307492,257105,0,307492,1729169,1650833,0,0,307492,307492,307492,307492,322282,237520,341866,257104,0,307492],
#[1723457,1645121,287296,56,92680,163621,14344,183205,56,0,114305,56,35969,56,56,35,56,56,35,12316,12317,12318,56,90654,56,56,0,0,0,0,0,1337489,1259153,229156,56,87376,174638,9040,194222,56,0],
#[1351973,1645121,287296,1337489,97985,1337489,19649,1337489,1337489,1337489,1347281,0,1414295,945809,965393,1434491,1357073,1012516,1337489,1337489,1383185,1337489,0,1490182,942545,962129,1510378,2140280,1650833,307492,1337489,0,1337489,1337489,0,2124572,0,2275226,942544,962128,2295422],
#[1723457,1273637,287296,1259153,97985,1259153,19649,1259153,1259153,1259153,1420823,554129,1268945,0,573713,1454075,620836,1278737,1259153,1259153,1304849,1496710,550865,1259153,0,570449,1529962,1729169,2061944,307492,1259153,1337489,0,1259153,0,2281754,550864,2046236,0,570448,2315006],
#[1723457,1645121,287296,229156,97985,229156,19649,229156,229156,229156,163876,162449,183460,182033,0,229156,1180817,1200401,229156,229156,1502014,229156,159185,229156,178769,0,229156,1729169,1650833,307492,229156,1337489,1259153,0,0,328810,159184,348394,178768,0,229156],
#[1723457,1645121,287296,56,97985,56,19649,56,56,35,93496,241957,15160,261541,56,0,56,56,35,5788,5789,5790,56,84126,56,56,0,1729169,1650833,307492,56,0,0,0,0,80848,250525,2512,270109,56,0],
#[1723457,1645121,287296,123281,79013,90641,200087,144292,795665,123281,85541,84113,278423,150820,789137,123281,0,828305,168059,123281,2125388,123281,87377,373894,111652,792401,123281,2131100,2203418,322282,87376,2124572,2281754,328810,80848,0,0,123281,120016,0,2202602],
#[1723457,1645121,287296,56,96761,12336,47800,202789,56,35,93497,5808,28216,281125,56,35,5815,1416997,35,212583,5816,1200433,97832,1190206,56,56,35,0,629200,237520,174638,0,550864,159184,250525,0,0,41680,196282,1811126,0],
#[1723457,1645121,287296,44945,206615,65956,677,12305,403985,44945,284951,72484,7205,5777,397457,44945,436625,0,187643,44945,2047052,380422,33316,44945,9041,400721,44945,2196890,2052764,341866,9040,2275226,2046236,348394,2512,123281,41680,0,0,0,2196074],
#[1723457,1645121,287296,56,126136,196261,18425,90672,56,35,106552,274597,15161,84144,56,35,1410469,84151,35,209319,84152,1209790,56,1180849,19496,56,35,1020880,0,257104,194222,942544,0,178768,270109,120016,196282,0,0,1804598,0],
#[1723457,1645121,287296,56,801785,56,410105,56,56,35,798521,56,406841,56,56,35,1430053,1449637,0,475833,1278749,1209822,56,1190238,56,56,35,1040464,648784,0,56,962128,570448,0,56,0,1811126,0,1804598,0,0],
#[1723457,1645121,287296,19,97985,19,19649,19,19,49,114305,19,35969,19,19,49,19,19,49,0,49,49,19,49,19,19,49,2217086,2236670,307492,0,2295422,2315006,229156,0,2202602,0,2196074,0,0,0]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
end TriangleCoverG25
namespace TriangleCoverG33
open Wedge Higher TriangleCover TriangleCoverDat
def root : List Nat := [0, 40, 48, 33]
def cand : Array Nat := #[3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,34,36,38,39,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]
def witness : Array (Array Nat) := #[
#[0,50,50,0,52,52,0,50,1018433,1038017,50,50,50,0,50,1018432,1038016,50,50,1723457,1743041,50,1070656,49,49,22,22,50,1041281,50,52,49,49,1056377,50,49,49,1052296,49,49,1761401,49,1059640,22,49],
#[50,0,50,0,52,50,626753,52,0,646337,50,50,50,626752,50,0,646336,50,50,1645121,678976,49,1664705,50,49,22,50,22,649601,50,49,52,49,664697,49,50,49,660616,49,49,667960,49,1683065,22,49],
#[50,50,0,0,50,52,235073,52,254657,0,50,50,50,235072,50,254656,0,50,50,287296,1566785,49,1586369,49,50,22,22,22,0,50,49,49,52,22,49,49,50,22,49,49,22,49,22,22,49],
#[0,0,0,0,470080,78400,70,64,78406,470088,0,476608,84928,6598,6592,84934,476616,0,483136,77,391758,35,783438,35,35,79,82,78418,83,0,1050257,658577,37,508032,971921,580241,35,527616,529444,41,736212,41,1127892,84,35],
#[52,52,50,470080,0,52,0,52,0,489664,52,1276311,50,470081,50,861761,522304,49,3351,0,489665,52,881345,52,49,1666769,52,52,541888,49,52,52,49,484360,49,49,49,511288,1667175,49,488441,49,880121,517816,49],
#[52,50,52,78400,52,0,0,52,97984,0,52,50,56,78401,50,130624,783425,49,56,97985,0,52,803009,49,52,28,28,52,786689,49,52,49,52,92680,49,49,49,28,49,56,96761,49,126136,801785,49],
#[0,626753,235073,70,0,0,0,19648,94,1273030,0,476609,84929,97,32704,102,646350,35,483137,104,1273057,0,1273062,35,35,106,107,156754,108,1441937,0,632465,240785,18430,1363601,607780,35,658590,482321,90641,12337,65956,18462,652062,35],
#[50,52,52,64,52,52,19648,0,0,0,52,50,50,52288,56,65,391745,49,56,19649,411329,49,0,52,52,28,52,28,395009,49,49,52,52,14344,49,49,49,28,49,49,47800,56,18425,410105,49],
#[1018433,0,254657,78406,0,97984,94,0,0,1351366,0,868289,111040,6630,6593,78433,1038030,35,874817,78440,1279590,35,1351393,0,35,78442,176338,78443,78444,1461521,1024145,0,260369,96766,999460,1285265,35,1050270,874001,144292,12342,12305,90673,1043742,35],
#[1038017,646337,0,470088,489664,0,1273030,0,1351366,0,0,502720,789953,568014,398273,959694,496200,35,496192,1273037,1279558,35,1357894,35,0,1273039,568018,959698,1273043,35,1043729,652049,0,488448,35,35,35,5796,535972,795665,729684,403985,1121364,524352,35],
#[50,50,50,0,52,52,0,52,0,0,0,49,49,19,49,19,19,49,49,19,19,49,19,49,49,0,49,49,19,49,49,49,49,0,49,49,49,19,49,49,19,49,19,19,49],
#[50,50,50,476608,1276311,50,476609,50,868289,502720,49,0,50,0,50,0,509248,50,9879,0,505985,50,897665,50,49,1275089,50,50,535360,49,49,49,49,491704,50,50,49,485176,1275495,49,485177,49,876857,498232,49],
#[50,50,50,84928,50,56,84929,50,111040,789953,49,50,0,0,50,117568,0,50,56,114305,0,50,819329,49,50,26,26,50,793217,49,49,49,49,26,50,49,50,93496,49,56,93497,49,106552,798521,49],
#[0,626752,235072,6598,470081,78401,97,52288,6630,568014,35,0,0,0,39232,6622,1664710,0,486401,6632,1664737,0,1664742,35,35,6634,6635,235090,6636,1833617,1755281,686116,37,580254,0,554129,162449,15166,475793,84113,5809,72484,15198,573726,35],
#[50,50,50,6592,50,50,32704,56,6593,398273,49,50,50,39232,0,0,0,50,56,35969,427649,49,0,50,50,26,50,26,401537,49,49,49,49,26,49,50,50,15160,49,49,28216,56,15161,406841,49],
#[1018432,0,254656,84934,861761,130624,102,65,78433,959694,35,0,117568,6622,0,0,1743046,0,878081,84968,1671270,35,1743073,0,35,84970,254674,84971,84972,1853201,1077796,1676945,37,971934,945809,0,182033,93502,867473,150820,5814,5777,84145,965406,35],
#[1038016,646336,0,476616,522304,783425,646350,391745,1038030,496200,35,509248,0,1664710,0,1743046,0,0,515776,1664717,1671238,35,1749574,35,0,1664719,646354,1038034,1664723,35,37,37,37,12324,965393,573713,0,485184,542500,789137,726420,397457,1118100,504768,35],
#[50,50,50,0,49,49,19,49,19,19,49,50,50,0,50,0,0,0,49,19,19,49,19,49,49,0,49,49,19,49,49,49,49,19,49,49,49,0,49,49,19,49,19,19,49],
#[50,50,50,483136,3351,56,483137,56,874817,496192,49,9879,56,486401,56,878081,515776,49,0,0,0,56,0,56,56,2129,56,56,528832,49,49,49,49,472120,49,49,49,478648,2127,56,472121,56,863801,524344,49],
#[1723457,1645121,287296,77,0,97985,104,19649,78440,1273037,35,0,114305,6632,35969,84968,1664717,35,0,0,1279592,0,1357928,0,35,110,182891,163307,111,1469476,1729169,1650833,307492,12317,1337489,1259153,229156,5789,0,123281,5816,44945,84152,1278749,35],
#[1743041,678976,1566785,391758,489665,0,1273057,411329,1279590,1279558,35,505985,0,1664737,427649,1671270,1671238,35,0,1279592,0,0,1279582,35,0,1279594,574571,1429714,1279596,35,1748753,699172,1572497,403998,1357073,620836,1180817,397470,514961,0,1278769,436625,1288158,1288126,35],
#[50,49,49,19,52,52,0,49,19,19,49,50,50,0,49,19,19,49,56,0,0,0,19,49,49,0,49,49,19,49,49,49,49,19,49,49,49,19,49,49,0,49,19,19,49],
#[1070656,1664705,1586369,783438,881345,803009,1273062,0,1351393,1357894,35,897665,819329,1664742,0,1743073,1749574,35,0,1357928,1279582,35,0,0,0,1357930,1449298,966251,1357932,35,1090852,1670417,1592081,795678,1012516,1278737,1200401,789150,906641,828305,1278774,0,1357105,1366462,35],
#[49,50,49,19,52,49,19,52,0,19,49,50,49,19,50,0,19,49,56,0,19,49,0,0,49,0,49,49,19,49,49,49,49,19,49,49,49,19,49,49,19,49,0,19,49],
#[49,49,50,19,49,52,19,52,19,0,49,49,50,19,50,19,0,49,56,19,0,49,0,49,0,0,49,49,19,49,49,49,49,19,49,49,49,19,49,49,19,49,19,0,49],
#[38,38,38,79,1666769,44,106,44,78442,1273039,0,1275089,42,6634,42,84970,1664719,0,2129,110,1279594,0,1357930,0,0,0,112,78448,113,35,37,37,37,12319,35,35,35,5791,2056868,41,5818,41,84154,1278751,0],
#[38,50,38,82,52,44,107,52,176338,568018,49,50,42,6635,50,254674,646354,49,56,182891,574571,49,1449298,49,49,112,0,114,0,35,37,49,37,12322,35,49,35,5794,49,41,5819,49,182050,573730,49],
#[50,38,38,78418,52,52,156754,44,78443,959698,49,50,50,235090,42,84971,1038034,49,56,163307,1429714,49,966251,49,49,78448,114,0,0,35,49,37,37,90658,49,35,35,84130,49,49,162466,41,84155,965410,49],
#[1041281,649601,0,83,541888,786689,108,395009,78444,1273043,35,535360,793217,6636,401537,84972,1664723,35,528832,111,1279596,35,1357932,35,35,113,0,0,0,0,1040465,648785,0,12323,962129,570449,0,5795,503332,792401,5820,400721,84156,1278755,35],
#[50,50,50,0,49,49,1441937,49,1461521,19,49,49,49,1833617,49,1853201,19,49,49,1469476,19,49,19,49,49,19,19,19,0,0,49,49,49,0,49,49,49,0,49,49,1438672,49,1458256,19,49],
#[52,49,49,1050257,52,52,0,49,1024145,1043729,49,49,49,1755281,49,1077796,21,49,49,1729169,1748753,49,1090852,49,49,21,21,49,1040465,49,0,49,49,0,49,49,49,1046992,49,49,0,49,1020880,1040464,49],
#[49,52,49,658577,52,49,632465,52,0,652049,49,49,49,686116,49,1676945,21,49,49,1650833,699172,49,1670417,49,49,21,49,21,648785,49,49,0,49,0,49,49,49,655312,49,49,629200,49,0,648784,49],
#[49,49,52,21,49,52,240785,52,260369,0,49,49,49,21,49,21,21,49,49,307492,1572497,49,1592081,49,49,21,21,21,0,49,49,49,0,0,49,49,49,21,49,49,237520,49,257104,0,49],
#[1056377,664697,38,508032,484360,92680,18430,14344,96766,488448,0,491704,42,580254,42,971934,12324,35,472120,12317,403998,35,795678,35,35,12319,12322,90658,12323,0,0,0,0,0,968656,576976,35,501912,479056,87376,12310,9040,90646,482328,0],
#[50,49,49,971921,49,49,1363601,49,999460,19,49,50,50,0,49,945809,965393,49,49,1337489,1357073,49,1012516,49,49,19,19,49,962129,49,49,49,49,968656,0,49,49,0,49,49,0,49,942544,962128,49],
#[49,50,49,580241,49,49,607780,49,1285265,19,49,50,49,554129,50,0,573713,49,49,1259153,620836,49,1278737,49,49,19,49,19,570449,49,49,49,49,576976,49,0,49,0,49,49,550864,49,0,570448,49],
#[49,49,50,19,49,49,19,49,19,19,49,49,50,162449,50,182033,0,49,49,229156,1180817,49,1200401,49,49,19,19,19,0,49,49,49,49,19,49,49,0,0,49,49,159184,49,178768,0,49],
#[1052296,660616,38,527616,511288,44,658590,44,1050270,5796,35,485176,93496,15166,15160,93502,485184,0,478648,5789,397470,35,789150,35,35,5791,5794,84130,5795,0,1046992,655312,37,501912,0,0,0,0,472528,80848,5782,2512,84118,475800,0],
#[49,49,49,529444,1667175,49,482321,49,874001,535972,49,1275495,49,475793,49,867473,542500,49,2127,0,514961,49,906641,49,49,2056868,49,49,503332,49,49,49,49,479056,49,49,49,472528,0,49,0,49,0,511696,49],
#[49,49,49,25,49,56,90641,49,144292,795665,49,49,56,84113,49,150820,789137,49,56,123281,0,49,828305,49,49,25,25,49,792401,49,49,49,49,87376,49,49,49,80848,49,0,0,49,120016,0,49],
#[1761401,667960,38,736212,488441,96761,12337,47800,12342,729684,35,485177,93497,5809,28216,5814,726420,35,472121,5816,1278769,0,1278774,35,35,5818,5819,162466,5820,1438672,0,629200,237520,12310,0,550864,159184,5782,0,0,0,41680,5806,1278742,0],
#[49,49,49,25,49,49,65956,56,12305,403985,49,49,49,72484,56,5777,397457,49,56,44945,436625,49,0,49,49,25,49,25,400721,49,49,49,49,9040,49,49,49,2512,49,49,41680,0,0,0,49],
#[1059640,1683065,38,1127892,880121,126136,18462,18425,90673,1121364,35,876857,106552,15198,15161,84145,1118100,35,863801,84152,1288158,35,1357105,0,35,84154,182050,84155,84156,1458256,1020880,0,257104,90646,942544,0,178768,84118,0,120016,5806,0,0,1357078,0],
#[38,38,38,84,517816,801785,652062,410105,1043742,524352,35,498232,798521,573726,406841,965406,504768,35,524344,1278749,1288126,35,1366462,35,0,1278751,573730,965410,1278755,35,1040464,648784,0,482328,962128,570448,0,475800,511696,0,1278742,0,1357078,0,0],
#[49,49,49,19,49,49,19,49,19,19,49,49,49,19,49,19,19,49,49,19,19,49,19,49,49,0,49,49,19,49,49,49,49,0,49,49,49,0,49,49,0,49,0,0,0]
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem coverage : ∀ x : Fin 64, x.val ∉ root → (∀ z ∈ root, adjacent z x.val = false) →
       ∃ i : Fin cand.size, cand[i]?.getD 0 = x.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ i : Fin cand.size, rowOK perms donors root cand witness i.val = true := by decide +kernel
theorem cover (h : ∀ i : Fin donors.size, Higher.Banned 6 donors[i]) : Higher.Banned 6 root :=
  TriangleCover.finish perms donors h root rfl cand witness coverage checkedRows
end TriangleCoverG33

namespace TriangleCompact
open Wedge Higher Higher.Family
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem witness {p : Path} {w d : List Nat} (hs : Sheet p 6 w d) (c : crossings p=6) :
    ∃ z, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.physicalCore) z w d := by
  let z : Fin 52 → Bool × Fin 64 := fun i => ((p i).1,⟨Wedge.pack (p i).2,by simpa using Wedge.pack_lt (p i).2⟩)
  have zeq (i j : Fin 52) : (z i).2=(z j).2 ↔ (p i).2=(p j).2 := by
    constructor
    · intro h
      exact Wedge.pack_injective (congrArg Fin.val h)
    · intro h
      apply Fin.ext
      exact congrArg Wedge.pack h
  have inj : Function.Injective z := by
    intro i j h
    apply hs.good.1
    have hside : (z i).1 = (z j).1 := congrArg Prod.fst h
    have hword : (z i).2 = (z j).2 := congrArg Prod.snd h
    change (p i).1 = (p j).1 at hside
    exact Prod.ext hside ((zeq i j).mp hword)
  have adj (i j : Fin 52) : ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
    ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    rw [zeq]
    change (((p i).1=(p j).1 ∧ Wedge.adjacent (Wedge.pack (p i).2) (Wedge.pack (p j).2)) ∨
      ((p i).1≠(p j).1 ∧ (p i).2=(p j).2)) ↔ _
    rw [Wedge.adj_pack]
    exact hs.good.2 i j
  have ends : (z 0).1=(z 51).1 := by
    by_contra h
    have e := (Higher.sideIff p).mpr h
    rw [c] at e
    omega
  have wl : w.length=46 := by have t := hs.area; omega
  have seen : ∀ x,x∈w ↔ ∃ i,(z i).2.val=x := hs.seen
  have ports : ∀ x,x∈d ↔ ∃ i j : Fin 52,i.val+1=j.val∧ (z i).2.val=x∧ (z j).2.val=x∧ (z i).1≠(z j).1 := hs.ports
  have degree : ∀ x∈d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y))≤2 := hs.degree
  have cap : ∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
      (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9 := by
    intro b
    obtain ⟨lo,hi⟩ := hs.capacity.2 b
    change 9 ≤ _ at lo
    change _ ≤ 9 at hi
    exact Nat.le_antisymm hi lo
  refine ⟨z,?_⟩
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.physicalCore]
  exact ⟨inj,adj,ends,hs.nd,hs.distinct,wl,hs.size,seen,ports,degree,cap⟩
end TriangleCompact
open Wedge Higher Higher.Family TriangleCoverDat
namespace Triangle6
def candidates : Array Nat := #[3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]
def singleCodes : Array Nat := #[14, 14, 14, 64, 65, 2305, 66, 4225, 1346, 3266, 11, 705, 2945, 706, 4865, 1986, 3906, 11, 1, 67, 2307, 11, 4227, 11, 11, 1, 68, 2308, 1, 4228, 1, 1, 11, 13, 13, 13, 1264, 11, 11, 11, 624, 625, 2865, 626, 4785, 1906, 3826, 11]
def remainder : Array Nat := #[24, 31, 35, 37, 38]
def permutations : Array (Nat × Nat) := #[
(44790,44790),
(38310,38310),
(43710,43710),
(30750,36150),
(44760,44760),
(38280,38280),
(43680,43680),
(44785,44785),
(38305,38305),
(43705,43705),
(44725,44750),
(38245,38270),
(43645,43670),
(44750,44725),
(38270,38245),
(43670,43645),
(17015,3015)
]
def witnesses : Array (Array (Array Nat)) := #[
#[#[584, 584, 584], #[266, 266], #[1546], #[]],
#[#[56, 56], #[56], #[]],
#[#[5312], #[]],
#[#[]],
#[]
]
end Triangle6
namespace Triangle6
open Wedge

def getCand (i : Nat) : Nat := candidates[i]?.getD 0

def witness (a b c : Nat) : Nat :=
  (((witnesses[a]?.getD #[])[b-a-1]?.getD #[])[c-b-1]?).getD 0

def getRem (i : Nat) : Nat := remainder[i]?.getD 0
def vals (a b c : Nat) : List Nat := [0,40,48,getRem a,getRem b,getRem c]

def rfun (p : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(p / 6^i.val) % 6, Nat.mod_lt _ (by decide)⟩

def image (p v x : Nat) : Nat :=
  pack (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val)

def subsetBits (code : Nat) (l : List Nat) : List Nat :=
  l.zipIdx |>.filter (fun t => code.testBit t.2) |>.map Prod.fst

def permData (code : Nat) := permutations[(code-64)/5/64]?.getD (0,0)
def shiftData (code : Nat) := (code-64)/5%64
def destData (code : Nat) := ([7,9,11,25,33] : List Nat)[(code-64)%5]?.getD 0

def test (l : List Nat) (code : Nat) : Bool :=
  if code=0 then l.any (fun x => l.any (fun y => adjacent x y))
  else if code < 64 then
    let t := subsetBits code l
    let b := odd6 (t.headD 0)
    t.all (fun x => odd6 x == b) &&
      decide (2*t.length+9 < cube.countP (near t))
  else
    let (p,t) := permData code
    let v := shiftData code
    let dest := destData code
    let ls := l.map (image p v)
    (List.range 6).all (fun n =>
      let i : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩
      rfun t (rfun p i) == i && rfun p (rfun t i) == i) &&
    ls.contains 0 && ls.contains 40 && ls.contains 48 &&
    ls.contains dest && [7,9,11,25,33].contains dest

def rowOK (a : Nat) : Bool :=
  (List.range 5).all fun b =>
    (List.range 5).all fun c =>
      if a<b ∧ b<c then test (vals a b c) (witness a b c) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checkedRows : ∀ a : Fin 5, rowOK a.val = true := by decide +kernel

theorem checked (a b c : Fin 5) (ab : a.val < b.val) (bc : b.val < c.val) :
    test (vals a.val b.val c.val) (witness a.val b.val c.val) = true := by
  have H := List.all_eq_true.mp (checkedRows a) b.val (List.mem_range.mpr b.isLt)
  have H' := List.all_eq_true.mp H c.val (List.mem_range.mpr c.isLt)
  simpa [ab,bc] using H'

def singleCode (i : Nat) := singleCodes[i]?.getD 1
theorem checkedSingle : ∀ i : Fin 48, singleCode i.val = 1 ∨
    test [0,40,48,getCand i.val] (singleCode i.val) = true := by decide +kernel
theorem remCoverage : ∀ i : Fin 48, singleCode i.val = 1 →
    ∃ j : Fin 5, getRem j.val = getCand i.val := by decide +kernel
end Triangle6
namespace Triangle6
open Wedge

theorem extra {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (l : List Nat) (small : l.length < k) :
    ∃ x ∈ d, x ∉ l := by
  apply Classical.byContradiction
  intro no
  have sub : d ⊆ l := by
    intro x hx
    exact Classical.byContradiction (fun bad => no ⟨x,hx,bad⟩)
  have le := h.distinct.length_le_of_subset sub
  rw [h.size] at le
  omega

theorem fromPort {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    (x : Nat) (hx : x ∈ d) : x < 64 ∧ Carries s q x := by
  obtain ⟨u,⟨i,j,ne,ei,ej⟩,ep⟩ := h.port x hx
  have eq : u = bits x := by
    funext a
    rw [← ep]
    exact (pack_bit u a).symm
  exact ⟨ep ▸ pack_lt u,⟨i,j,ne,ei.trans eq,ej.trans eq⟩⟩

theorem noAdjacent {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    {x y : Nat} (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false := by
  obtain ⟨u,pu,hu⟩ := h.port x hx
  obtain ⟨v,pv,hv⟩ := h.port y hy
  cases a : adjacent x y
  · rfl
  · exact False.elim (separate s q h.good.2 u v pu pv ((adj_pack u v).mp (by simpa [hu,hv] using a)))

set_option maxRecDepth 4096 in
theorem candidateCoverage : ∀ x : Fin 64, x.val ∉ [0,40,48] →
    ([0,40,48].all fun z => !adjacent z x.val) = true →
    ∃ i : Fin 48, getCand i.val = x.val := by decide +kernel

theorem subsetBits_sub (code : Nat) (l : List Nat) : subsetBits code l ⊆ l := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact List.fst_mem_of_mem_zipIdx ((List.mem_filter.mp hp).1)

theorem hasIndex {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    (h0 : 0 ∈ d) (h40 : 40 ∈ d) (h48 : 48 ∈ d)
    (x : Nat) (hx : x ∈ d) (hn : x ∉ [0,40,48]) :
    ∃ i : Fin 48, getCand i.val = x := by
  apply candidateCoverage ⟨x,(fromPort h x hx).1⟩ hn
  apply List.all_eq_true.mpr
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · simp [noAdjacent h h0 hx]
  · simp [noAdjacent h h40 hx]
  · simp [noAdjacent h h48 hx]

theorem mappedPort {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    (p v : Nat) (l : List Nat) (sub : l ⊆ d) (z : Nat)
    (hz : z ∈ l.map (image p v)) :
    Carries s (fun i j => v.testBit j.val != q i (rfun p j)) z := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨i,j,ne,ei,ej⟩ := (fromPort h x (sub hx)).2
  refine ⟨i,j,ne,?_,?_⟩
  · funext a
    change (v.testBit a.val != q i (rfun p a)) = _
    rw [ei]
    exact (pack_bit (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val) a).symm
  · funext a
    change (v.testBit a.val != q j (rfun p a)) = _
    rw [ej]
    exact (pack_bit (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val) a).symm

theorem solveCode {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {w d : List Nat} (h : Sheet (fun i => (s i,q i)) 6 w d)
    (l : List Nat) (code : Nat) (sub : l ⊆ d) (ok : test l code = true) :
    ∃ p v t : Nat,
      (∀ i : Fin 6, rfun t (rfun p i) = i) ∧
      (∀ i : Fin 6, rfun p (rfun t i) = i) ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 0 ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 40 ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 48 ∧
      ∃ n ∈ [7,9,11,25,33], Carries s (fun i j => v.testBit j.val != q i (rfun p j)) n := by
  by_cases z : code = 0
  · simp only [test,if_pos z] at ok
    obtain ⟨x,hx,px⟩ := List.any_eq_true.mp ok
    obtain ⟨y,hy,py⟩ := List.any_eq_true.mp px
    simp [noAdjacent h (sub hx) (sub hy)] at py
  by_cases small : code < 64
  · simp only [test,if_neg z,if_pos small,Bool.and_eq_true_iff] at ok
    have le := h.cut (subsetBits code l) (fun x hx => sub (subsetBits_sub code l hx))
       (odd6 ((subsetBits code l).headD 0)) (by
         intro y hy
         exact beq_iff_eq.mp (List.all_eq_true.mp ok.1 y hy))
    have gt := of_decide_eq_true ok.2
    simp [cap] at le
    omega
  let p := (permData code).1
  let t := (permData code).2
  let v := shiftData code
  let dest := destData code
  simp only [test,if_neg z,if_neg small,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨⟨perm,p0⟩,p40⟩,p48⟩,pd⟩,hd⟩ := ok
  refine ⟨p,v,t,?_,?_,mappedPort h p v l sub 0 (by simpa using p0),mappedPort h p v l sub 40 (by simpa using p40),mappedPort h p v l sub 48 (by simpa using p48),dest,by simpa using hd,mappedPort h p v l sub dest (by simpa using pd)⟩
  · intro i
    have e := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
    have e' := (Bool.and_eq_true_iff.mp e).1
    simpa [Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp e'
  · intro i
    have e := List.all_eq_true.mp perm i.val (List.mem_range.mpr i.isLt)
    have e' := (Bool.and_eq_true_iff.mp e).2
    simpa [Nat.mod_eq_of_lt i.isLt] using beq_iff_eq.mp e'

end Triangle6
namespace Triangle6
open Wedge

def Mapped (s : Fin 52 → Bool) (q : Fin 52 → Word 6) :=
    ∃ p v t : Nat,
      (∀ i : Fin 6, rfun t (rfun p i) = i) ∧
      (∀ i : Fin 6, rfun p (rfun t i) = i) ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 0 ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 40 ∧
      Carries s (fun i j => v.testBit j.val != q i (rfun p j)) 48 ∧
      ∃ n ∈ [7,9,11,25,33], Carries s (fun i j => v.testBit j.val != q i (rfun p j)) n

theorem classify {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {w d : List Nat} (h : Sheet (fun i => (s i,q i)) 6 w d)
    (h0 : 0 ∈ d) (h40 : 40 ∈ d) (h48 : 48 ∈ d)
    (x : Nat) (hx : x ∈ d) (hn : x ∉ [0,40,48]) :
    Mapped s q ∨ ∃ i : Fin 5, getRem i.val = x := by
  obtain ⟨i,eq⟩ := hasIndex h h0 h40 h48 x hx hn
  rcases checkedSingle i with e|e
  · obtain ⟨j,hj⟩ := remCoverage i e
    exact Or.inr ⟨j,hj.trans eq⟩
  · apply Or.inl
    exact solveCode h [0,40,48,getCand i.val] (singleCode i.val) (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact h0
      · exact h40
      · exact h48
      · simpa [eq] using hx) e

theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) = 6) (p0 : Carries s q 0)
    (p40 : Carries s q 40) (p48 : Carries s q 48) :
    ∃ q' : Fin 52 → Word 6,
      (∀ i j, s i=s j → q' i=q' j → i=j) ∧
      (∀ i j, ((s i=s j ∧ wordAdj (q' i) (q' j)) ∨ (s i≠s j ∧ q' i=q' j)) ↔
        i.val+1=j.val ∨ j.val+1=i.val) ∧
      Carries s q' 0 ∧ Carries s q' 40 ∧ Carries s q' 48 ∧
      ∃ n ∈ [7,9,11,25,33], Carries s q' n := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  rw [count] at h
  have h0 := p0.port (by decide) h
  have h40 := p40.port (by decide) h
  have h48 := p48.port (by decide) h
  have sorted : Mapped s q := by
    obtain ⟨x,hx,nx⟩ := extra h [0,40,48] (by decide)
    obtain ⟨y,hy,ny⟩ := extra h [x,0,40,48] (by simp)
    obtain ⟨z,hz,nz⟩ := extra h [y,x,0,40,48] (by simp)
    have ny' : y ∉ [0,40,48] := fun f => ny (List.mem_cons_of_mem _ f)
    have nz' : z ∉ [0,40,48] := fun f => nz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ f))
    rcases classify h h0 h40 h48 x hx nx with done|⟨a,ea⟩
    · exact done
    rcases classify h h0 h40 h48 y hy ny' with done|⟨b,eb⟩
    · exact done
    rcases classify h h0 h40 h48 z hz nz' with done|⟨c,ec⟩
    · exact done
    have ab : a.val ≠ b.val := by
      intro e
      have e' : x = y := by rw [← ea,← eb,e]
      exact ny (by simp [e'])
    have ac : a.val ≠ c.val := by
      intro e
      have e' : x = z := by rw [← ea,← ec,e]
      exact nz (by simp [e'])
    have bc : b.val ≠ c.val := by
      intro e
      have e' : y = z := by rw [← eb,← ec,e]
      exact nz (by simp [e'])
    have get (a b c : Fin 5) (ab : a.val < b.val) (bc : b.val < c.val)
        (ha : getRem a.val ∈ d) (hb : getRem b.val ∈ d) (hc : getRem c.val ∈ d) : Mapped s q :=
      solveCode h (vals a.val b.val c.val) (witness a.val b.val c.val) (by
        intro t ht
        simp only [vals,List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
        all_goals assumption) (checked a b c ab bc)
    have ha : getRem a.val ∈ d := by simpa [ea] using hx
    have hb : getRem b.val ∈ d := by simpa [eb] using hy
    have hc : getRem c.val ∈ d := by simpa [ec] using hz
    by_cases hab : a.val < b.val
    · by_cases hbc : b.val < c.val
      · exact get a b c hab hbc ha hb hc
      by_cases hac : a.val < c.val
      · exact get a c b hac (by omega) ha hc hb
      · exact get c a b (by omega) hab hc ha hb
    · by_cases hac : a.val < c.val
      · exact get b a c (by omega) hac hb ha hc
      by_cases hbc : b.val < c.val
      · exact get b c a hbc (by omega) hb hc ha
      · exact get c b a (by omega) (by omega) hc hb ha
  obtain ⟨r,v,t,back,forth,hp0,hp40,hp48,hn⟩ := sorted
  let u := fun i : Fin 6 => v.testBit (rfun t i).val
  let q' := fun (i : Fin 52) (j : Fin 6) => v.testBit j.val != q i (rfun r j)
  obtain ⟨inj',adj',_,_⟩ := transport s q inj adj u (rfun r) (rfun t) back forth
  refine ⟨q',?_,?_,hp0,hp40,hp48,hn⟩
  · simpa [u,q',back] using inj'
  · simpa [u,q',back,wordAdj,FlipAt] using adj'

end Triangle6
def TriH1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33], has n → False

def TriH2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 35, 39], has n → False

theorem triReuse : TriH1 → TriH2 := by
  intro known
  unfold TriH2
  intro edge s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  have count : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  obtain ⟨q',inj',adj',p0',p40',p48',m,hm,pm⟩ := Triangle6.normalized s q inj adj count p0 p40 p48
  exact known s q' inj' adj' a b c d e f g sum hb hc hd he hf shape p0' p40' p48' m hm pm

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem triH1OfNoDonor (no : ¬ (∃ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.physicalCore) z w d ∧ ∃ j : Fin 51, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.donorSet)[j.val]?.getD []) ⊆ d)) : TriH1 := by
  intro s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  have hDonors : ∀ i : Fin donors.size, Banned 6 donors[i] := by
    intro i p good count dbl
    obtain ⟨w,d,h⟩ := Higher.sheetOf good
    rw [count] at h
    obtain ⟨z,hz⟩ := TriangleCompact.witness h count
    apply no
    refine ⟨z,w,d,hz,⟨⟨i.val,by simpa [donors] using i.isLt⟩,?_⟩⟩
    rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.donorSet]
    change donors[i.val]?.getD [] ⊆ d
    have e : donors[i.val]?.getD [] = donors[i] := by simp [Array.getElem?_eq_getElem i.isLt]
    rw [e]
    exact fun x hx => (h.ports x).mpr (dbl x hx)
  let p : Path := fun i => (s i,q i)
  have good : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨w,ds,h⟩ := Higher.sheetOf good
  have eq : jumps (List.ofFn s) = crossings p := by
    unfold crossings
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  have count : crossings p = 6 := by
    rw [←eq,shape]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  rw [count] at h
  have d0 : 0∈ds := Carries.port p0 (by decide) h
  have d40 : 40∈ds := Carries.port p40 (by decide) h
  have d48 : 48∈ds := Carries.port p48 (by decide) h
  have bound : n<64 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have dn : n∈ds := Carries.port pn bound h
  have four : ∀ x ∈ [0,40,48,n], Double p x := by
    intro x hx
    apply (h.ports x).mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have hd := hDonors
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact TriangleCoverG7.cover hd p good count four
  · exact TriangleCoverG9.cover hd p good count four
  · exact TriangleCoverG11.cover hd p good count four
  · exact TriangleCoverG25.cover hd p good count four
  · exact TriangleCoverG33.cover hd p good count four

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f g sum hb hc hd he hf shape has p0 p40 p48 n hn pn
  by_contra no
  exact triReuse (triH1OfNoDonor no) s q inj adj a b c d e f g sum hb hc hd he hf shape p0 p40 p48 n hn pn
