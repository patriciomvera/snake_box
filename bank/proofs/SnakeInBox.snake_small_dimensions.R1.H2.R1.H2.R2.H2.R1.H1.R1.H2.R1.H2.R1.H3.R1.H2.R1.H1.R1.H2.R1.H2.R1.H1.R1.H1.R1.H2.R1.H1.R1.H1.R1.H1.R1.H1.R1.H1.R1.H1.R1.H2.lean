import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 13087334531)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 94018647187587))) (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))))) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46730922074117) (leaf 83418980840616371454885892)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (.fork (leaf 126945623549545180858433668) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490088539141456018) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 65424633159703) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558553)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 8657575997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 127008023044231)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 1695823)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 132505178595529)) (.fork (leaf 132505178595473) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461)))))) (.fork (.fork (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232641470535)) (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 65427317907527))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 65427317907479)) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804653084887)) (.fork (leaf 135804250415255) (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297)))) (.fork (.fork (leaf 53332690051153) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (leaf 15772442819))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 141303956300009)))) (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4325663)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4211015))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4276585)) (.fork (leaf 4227437) (leaf 4243821))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4407767))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 14698266670) (leaf 11677818926)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 116560447045686) (leaf 12214689846))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (leaf 1532011))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (leaf 1925187))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (.fork (leaf 136353133035596) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 131955757547606) (leaf 14362239062)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (leaf 1990747))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7d067e823543fbd3fc987418394a5f930d19056c4df2618020b710be8820c41812223091e4c39b43fd21edd0f744d726173631d092e4cdac43f7539c985418290c3f8e0e5b06438361c2eaa32c89364c300413420ba106ec4cb263e5a08349164c2b1c2d8e0d5b0bad82e1c1d0e1755051a4c3264e621eea9064c394c15060c4297a4cac841a4d374984398266c63a13b49843982fcc1ce1334986a48351413253d4985b882d243e920da492a4cc74414d9394986098248c14462d0090a4c2dc41b120b8906d24d92618261fe30bf18d084144609330b638394c6893175b0553491264b120d270b9387c9c1cb6175b0fad8331c184e1fbb070c8d9841c7a171d06ae8d626156a0e4292c4c2c8c3fc5398986008d22468420cc7072d8376c1b761fc7070c8d9843f420ab5046887e641c853489869387c9c1cb61f5b052d8331c76113f0985b88304c129a0b4d0fba4ec263f7620309584c240c1aba0e189184c36ec1a4e3a09070c8d9842fc60d3d12804c4263f660e730439825cc17960b9b10784e826178e1fc706938210c3fc6092304814d02673a20c269204c2c9410e60bca9404c5e0410e61fb29004c229c154e0e5b0bad8349c2d8e207095f8c7f8c2fc63e2104918229c2e3a0e5b069e836ec6cc131f1873687eac1bd61eb50ff68285464813af1874187c0c15d132f184c98a28415d53cf185da82bd259e3178b0425821cc12e6099b0fe5883c663a20b249fb8c2ad414852f718fff85d5c1afa09b69db8cf8041c852b718bad85b1a66e31f7706b18203a7ae30ce10ba04b5c614e617f29ab8c20041cc20b610bc04a5c61c060b85072c485c618da0d2d14384b9c618260cc70b638d7041cb6175b069382a9c2fc61fe306318b50270e30abd11584a1c614da32e10636481c62fc63bb10ff14bec614e6170b074449ec668420a429dd8c248c576309630b8e4cec63f8e0c27072d85d6c114e17271f104e6c61c76173b072d8336c1a4e1ea71d904dac63eb61f269358c7f8c3d722ab185938cac61ab609fa9158c7cf43fd93cb186b88204c3e0a088519b04e2c63e0a0b249458c35c410260c05050282c925e630cb518184dcc6179a0bd29398c25cc3fe53b3187368204c11fa0cfd0fea4f4c618c61f329698c30043dc20ae10ba04e4c614860935141887f1a42630d71040982924165a0e7104c98a28417e532318fad87eea44630a470fa38958258630d7115e88204a48630d5b05bd4e0c6186a2831872d8361a60630b15072a480c66cc22ed1070c4bf4653a20c269be8c20041cda0c6504da4af46199a0acd19b048f4612aa216104f285d026ba3087305f949746136217809ce8c5d6c2e0d29d18bad85eea63a30813065982acc13252ed1860087aa42d523ad18b8e823a42e8132d186008d9841c32176904d485d0249a30e6d0fff85cac18361f9506ca82a741379375187368204c11da0ced04c94cd4610020e6d0fff82e942f4a09e705f382f5c3fae09f7067787e7c14be0e5f05af87d7c11be1ec91df08f2446b220a6d06368ae441b2a2051869587cac10e60d7305058202c78212b91857c87be4149e0d7d0b6f4b64653220c009ac8c7bac12e6172b06ca4a6466e0209c7066d87b8415c208db0ba049a4614b60e5b0b6d4aa4618e20971067c82ec279230c01069c836541a56172b0f95821cc12e60d73050587bac10160a6d06368f04415f21ef9052785b7c2dc20ce10bd985d0414b60b5b046d8396c2eb60cdb0fe382a9c138e27e09e08c35c412e20e7104448e04614921ff09408c35c410260d2d04968bf863fe209cd04c949f86156a23809df0c204c19660ab304c98266c10e60d2b06ca4978614b60b5b046d8396c2eb60cdb0fe382a9c138e23809d70c21f41b7a171c9970c24b46ec122e1846d8c40414b60b5b072d85d6c1a4e0aa71f10483861c5a0a2d1bb04bd8612720a4e9bb0c35c410261ecd0b668cd863fe20993058585dcc3f3535618448834224ac30c130f568a08252c30b5318b0c20cc13252161872a825542e2a21209b30c24e414312661872a8255414860e43051e825742e392c61872d87f1a68c30c2d1dd08b60418d928618fe38309c1cb6175b06638229c2e4e3fc09dd0c30b417a92ba186b88204c1a56172b0439825cc1416099b0f758aa8414da0c6d1750c2b34199a26a18ff882cb413252aa186b882b242d921ff09e50c24b413252ca18466829b411aa2f810b754a28610e6099a9850c7cac41430d730b4d4fc861cd60a730b754dc86165627218539839aa76432d2106094ac861cb608a69990c7f8c2fc6092310604b4863fc617e306318398c1ca60c230b8e484863dca171c9f10c304c3fc617e305118248c5443294107294c88618260a230f6987bd258432fc106094d0863fc617e304918cd02504308f5057a82b4c3f993fc19fa08304a5f831fc706138396c2eb608a70b9388f063fc617e305118c3026b830c13066385b1c1cb6175b0fe38349c154e08430ff185f8c144637409960c304c3f8e0c27072d85d6c198e08a70b9388d0261830c630729483061cc6171c9fa0c5f8c4e82374184998394a4e831fe30bf18308c66830c3d0b8e48d063fc6354116a0c334c1ca535418ff185f8c1cba2941843185c7262831ecd0ff8485061c760d3b072d85d6c3f8e16c712c08390a6483081306b58266c141a344185168264a48830da504c28394a50830a730735825d240830d19050185c725f030a7304d54de0610e61eaa93c0c7cd42fa93b8187218da041485338184288342247030e4312c08290a5b030aeb0439836aa4b030883060985c741806218185418394a7d030845043487d626d030c13064183a0c2e3a0c03072948a061c860a4305018320c2e39248185b882f6c1a760ad10b688394415220d089b80c31f4177a171c9d80c304c1c860a4305018380c5a03171d0f818394a4a030c010b5487aa470013101866d8271a4203097304854f806182609b305d98394a4c030b71060983614170a172506848394c1ca20e8306ec4e0062e3a174104e38336c11b5) (ReplayFast.packedGroup 6 0xde105f987d0450113e358bd982294154a3e0105c187e0c2f5e08a7065385a9c1cb60d5b0fad87dec12f60dd9136485b642ea22265068c4ef5616e23f5504538329c154e16a7072d8356c2eb61f5b0f7d87fec3ef616c704bd85c7414ba085d043e85ebc157e176f11e285d141a120da5072882a145f913f5585b8896542e4a2655066285d141a12176f053782cc410fa0b230b8e8331c3d8e0e5b0fad87bec2df63428932ac300416e20c130bd782abc2e5e087d0fa2823141646171d06848394c198e0bcd05988396c3e7616bb0f7d85e241b721fc1054885ea24b2b0c0105b88304c6a2a17af0b97821f42e3a0cc705638396c1ab616db06ed87fec17f617a706d283a14130a0d0907298298c3ef217b10ba4823241bc21f330fe085e0c19a1351585b8897942e3a0a5d042e87e7410fa0abf180a836943ff60807072d8356c2ef609fb11e2834241ca2098306ec4c05616e20c130742826141a120e53072883a0c1bb2177b072d87f1c156a0c4292f2c2dc418260cc7056385b1c1cb60d5b0bad87fec3ef60e7b06d2898041a320ad90b6c839441d060d090bc28394a41cb0c0105b887f0415220de1068482e84198a260106d24f5963d9a0d1107444d5961a120e530631832b43e65316585b8833441ca20d0906c28369419b20c589532c9b14100132659f008369244cb0c010b6d835ec1bc20c2104ac4e1961cb60dda9432c35c41cda0813045a88964594a17f10b788344c3e2631a5067182b8c17ba08230fca8a69647d2171a98d2c226c1536169b0439825cc1ae608eb0f7587cac18da2d250b964b2961ae208131d928cc94149a0e4d069b87eb45e4b0aeb105c89c9610e60dea9d92c35c417e22f849992c22d4668923258400837042dc92d258f9a820543f2925258b7285e52724b080104e08370417d217951712c292c2ee608aa9312c20042fe6080b0539835cc1d160c4b0f9585fa417d21795041c82f0419513fc5869587cac10e60d7304f98202c678b0bb1073848f161d0a0b3106dc4b71618263e01106449716438a08009ce2c20041336087310e2c2fcc1516178b04b889b162fd20be904e0820e4195122c59e08831b2798b089b1e5c82a6a698b0ce305718e316194628c586e18264a618b3e0111c0483162e562ba104b987bac14da0c6d0b668a912668b080106b8839b43df222d90fca8215417ba1f6506718f3643d3609d11322c5dcc181609709522c204c1a560b2b0f95821cc14e60d7304cd85c6c2d36099304118b9e25f0b080106b8839b43ffe0a81074082f842fc21fe104088304414ce0ae706f382c5c192e1e9705cb85c0415e23939069c827d4460a0c6d057587bac10e6097306f585cac153623590ff685cf43f2a0bdd0f7c8338a460b0e6d0409820b47bf2173d065e87fb41bd617eb0439825cc15d60b1b044d82e6c14da08cd0b668264c10661ef904118238a500b0c010b708f5c2400b0a5b05ad8236c1cb6175b066d87f1c154e09c71d804f7e61cda08131b3c893e446b21f950ff6837ac17d617eb0439829cc12e60aeb049582e6c14da0d150b668f28249f30e6d0409834ac1656172b0f95821cc14e6097306b9837ac133609ab0f7585a6c3fda0a6d0bb285b3415aa09930f4e8b9e610661f629b3cc237454f21ef9116c4a9e61cda0813060987e542fca1fdd05ee82774102a0ab50f7c8338c113608730ba5823ac2e5a17d305198236411ce098306a8824d445920d8705c385c741cb60d5b0fe38329c7c020e5306018310a7973087304b987bac14da0c6d145cc7b342d9a2338905cc20041cda0aeb0f75821cc12e61fb30b958fd6246730d7104098282c133626a0929cc7c8c1b7139398400839b419020a8107408385c6fb2243911ac87fb45ab2173d1e1cc2d9410a92c3984698264a68730a150fca490e610260deb0bf5821cc12e60aeb05cd8b7626fb30813069585cac10e6097304cd87bac5bb30a6d063685b34688139d98400839b42f4a1fa506cf836542e5609730f758ab6614da20e1063648b66543208129e6cc20041cda091505ee85e0451b30ce30fd9821cc11353f5991ac87fb42e7a27598fca82154122a1f650bc048d662eca0cbd042a4b5661cda1fed0b9e828543d461f95069585cac10e6097318f887bac2d9a0a6c992cc5d945c312259850a87a8c3f2a30a106714916610020e6d046682d9459420a6d043282d5415d63b998439832aa57330ac70b638356c2eb61f7b073d899a24b330ca7055385a9c1ab6175b0fad87dec2d8e097b102087b62553309730b954ca661ae2081306f585fac10e6097305758242c173620998536831b43d9a16cd135049c6610020bf3069582bac1ce20d9510b8829b418da16a11e08834541c163e198539824aa5c3308130b59832f410aa2a19869585cac3e56087304b9835cc13361eeb0b4d829b418da0ce30b668c5826fd331090bc049fa662520c009df4c300410420a210f7a48fa614e60b2a9ef4c2dc418260e03072982b141b4a0d8505cc8342416a209d89b74cb8a43f8d26e99a248f80275d30bc50fe28249463a2310904cd87e6c10e6177305f98c3a6161633689074c2bac3dd6087304b987ecc14161ff319b4c20041ae209710738838c4126236a89cb4c331c2d8e0e5b0bad8349c154e32289b34c39742e39266986008304c174209a1136487b64158a3e29068c491a63d4217e89c34c396c1a4d2869855085fa260d30cad07418f4c27f531ff104c9832141a8a0b249dd4c7ab42ff20b230ff182c9c1ab609fb052387d1c1b7232210f7a83a143f992ea9931485e2a6d531781065887fc275530e6d1d1487fa26553174506628f2a61a121739059887ae249530801073687f24665130a9873685fa43dd2169d06544dca61a6209709394c304c3da60cd30fba4cca610020e6d0be487ba414ed3529872985c7456e20aa69494c260c4d91312985d08268415b13e2987018394a5c530e5b0bbd4d8a61ab60bfa9314c21cc14153a2991e482af43fd93229860987f8c2fc60e2318604d0a62e721eb89214c39b41026)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x813067182b8c17860dc30ff6837ac2fd6087304b982bac1736316104364df0e189625c306b98370c2d360ae291e1c39b42fd236430bee8a3624b8708130bc58312c10e60d7304cd85a6c13260ca306714eb0e182a1f949561c2d94594132c38f57839142eb13cc3854187cca59870e5b045389f82498708cd045a829b251870da5072d87fea41870a5b046d8396c19b61fc704e38dc041c853343873685e2c1896087306b9837ac2d362a9d0ff64c50e178617291f21c2b8c4b7a1fe89b21cd10c100126438bc58312c10e60d730fd98282c101633689a21c7fa42fd20b2904b485e0260870bdd0bca4810e19da2f029fc1c39b4183e171f145882f2c3f9633838439825cc1bd6084b054d8960e3fda28830bf44a60e1ae208130526839341a7e086d05e18def43dd52a8385e182b8c4507089b0f4d821cc2ee61fb305058f3f2510717dd06714c20e10da1fed1f81c9c9415d52f0387368c40c10e60bf3044d8aa743fda17eb040d825cc2ee6090b05b98cda262070e6d0fd98282c1bd633690ff68302c553a17730f4d4880e11d60ceb0439829cc17e60c7307058cda260070801073685f243f9208f706078343c151e0d8f0bfb82fa42f16084b0625821cc12e60d730f758202c2d3609710571838c41b860a75119c821b279fb0c0b19b44b3f61026099b062d838cc132528fd84b9839ca61fb0af905a7483f65f6217f29fbec28b46ea12f7d869187ae26efb0c8704c38396c3eb61fc70b538edc27afb08c507294b5f615f21ef904e7495f61ae20e6d052482cb41ce20c0b0bb987a6c553a08e3057182b743f45227d84c18276278fb0c3104b84b1f6420217ea9a3ec39c46ba20cca9c3ec304c150608831a94481f61bd6366d0bf54bef6114e0e529bdec25cc15360ae29ddec7d842f012bbd86098201c104e0da505998210a6b7b0b3306d2496f641420c4a9cdec5d6c2d8e3b0098dec2ad42da121bd8f6489af27d7b0b3504418290a6d7b2d3d0ba049af61cda081304708caf67cda22bd928e85fcc3fe6080b0605829cc12e60d730bb985c6c3dd61f2b0f4d829b410aa0ae305a98367410452d3d8668826842da1253d9402880c2727b365d0b5c4a4f6114e0aa7072d85d6c1b760b5b1e2e498f615720da5046285ce2647b365d1a1e8396c3f8e29dc9a1ec2dc418260a5b071d833ec114e280519568394c1c3217bb0bad8301c1b4a08c50b6285ce41a120b31055c4a7761b760d7b060c8386416d20e3d14028290c16b61f510bad831641cf60b189a6ec209c48620a589c6ec94e42e3928dd8736825c417e6080b0605821cc1ae6177306f587cac3d361fed0b9e87e5417ba0ce29caec331c138e0e5b066d836ec11b63c5c9b2ec7bec13f60e5b06ad8296c17763c5d94028386258bb0e6d040987df419fa0ad4942ec35c4185a0d2d18568aa425f3b0e6d040985d0c13693b9d85c68b9c2573b0d7104b8839c4146208490ff84d67610023e6d13b6839c2533b0a6d06368ab6451720873138c4da7614da2c9d06364ea7618ea0a6c954ec39b410260d4305a18238a593b0acd066688ce2493b088906984e276101a0bb0944ec2e8c1c19309d8bb282152413b1fc704138309c1cb60d5b0bad833ec13f617270f5c8378c12c61738928ecc474723b1f95107682152623b0d2b0b95821cc12e60a0b0f758bab2743b0cc70b638396c2eb61fc705538f8041885241d86fd827e43ef1281d8400835c41cda1fed06f582fac2fd6081b0439829cc12e6177305f9830ac1a56092b048582dcc12e20e7119b4886b4116a1f35119285e542d421781068a828c449db16b10ff84e3b61cda095f066f87fb241db080104b8839c41b82276d8b5085e0276db08b51f36882b446db0d2b0b9587cac10e6097306b98282c3dd6080b17564f9b63f660e731b36c21cc12e6090b10d64a9b6134a32ad071d834ec1cb6175b0fe385b1c50db083f0f4f838fc2e3a0ab504c18280c18853bad86008376c3f8e0ad105218310c495a1f9d05d085c744b322b9890d6c2fcc15d62ead9162829b26d5b0d71041c8c0b47b9a1ff09956c2dc413920dc906844b2b61416087312e2492b618021741134883782615b0a310ff8482b6100208b513ac4bcb61bb617db072d87d6c114e0a07193248cb61ae208130bf48c0b43f16084b062587fc414e6097306b987b2c3f961eeb040582c941ce20c85052487d4c10d9242d8424839c2705b1fd9041c8373a605b0d710bf48212c1896097306b987f2c10160b250f84825c27b9b0d71041c85fa43f16084b0625829cc12e60d730fb587f2c3dd6080b0592839c466d208850524831b410da08b506e64a33610020d7107368971410e61fb305058316c2f021ff10518825c43fe6080b1312825cc1ae60bdd04ee87bac1896086d0bf4827341b8a0e331ba84893614621eb10bc04b13610e6344d85f9825c2489b0ab506a88260c188636e906ec4fe361cda1fa9053485f7412d21fdd07348304c3ffe1ec9163a827fc3d2e1eb7068f821fc1bfe1f3f04b7826bc2e8a2f0d0f59836cc3dc60e5304538329c1cb60d5b0b6d82fec43ea1f789786cf034114e0ca705538396c1ab6175b0b6d87fec188e0dc705fd8211c43ea0da505be835e43ef20c5d042e87ce413c60d631e784f03616e20c13177a82a141d0a098506848394c1ca20a6316fa87de443ea16db072d831ec2ef62fc896fac2fec2ff60d5b0bad829ec11f62fc890fac20046a6a0c00977ac300416e20c130fff836943ff6080706038396c1ab6175b063d85dec1bf60cc705bd87b6c2e3a0a5d0fce8f1d41a3209590fe082a441bc20d09061f836843f1208b50fbc87e5414c60d2b1fe28394c10e6095318f84f1d61aa20ad8963acb4d418020b7106098230c19860ac30b61832fc2ffe0b6f05d785ecc2e8a0b7906fd82fec2ff60e5b06ad85d6c2db60ddb06bd87fec188e0a7b047d836947e6a0d1913f482b641bc20e510410828841a1221490b7a4fcd616e20d8506848394415b20dd904cc836642f063164969acf8d477a935358458836841ce2) (ReplayFast.packedGroup 6 0x1fe90b6082d5419a93abb8736884ec10e61fb30fd5837ac6fa23b3b0ff6822f4415a0b2b0539839ac2e36273b8be1839d276770e6d0b5e82154165608ab053985dcc1cd60a4b073a82e743fd1213b8400839b41a561eab053582bac1b2a08550fd685b742d7a1fed05f587fac10360a7306b985dcc19d60c6b05b985cb46fa20c1504ea825d42f020ac1066a4976e5d36279b16984a76e119a0e7498edc39b43f660b73043985dcc1a56081b156dcf36c3fda16bd184e4f36e117a3438966dc5fa45c4a1f94926dc816c7ed60a431d808bd246c913f5b8b5e822f43fd9375b84668e96a4eb7080104b8839c4126225d091adc36c43f713d5b860082dc4655a16d105688294412a235610ba04f96e13121f30972dc34242d8a0e52932dc93ac6cc13a5b8b9a830b43f59325b85ff8c42463a2099b0fcd821cc2ee60bf3058588faa40b7269b06094fe6e1a1e0a8f1678892a24f370a5b046d8830c1cb60cdb0fe38349c138e0a430ff18fa6c2fc5319b85218390c7d370c3d1b344ba6e1826209b134dc331c2d8e0e5b0bad87f1c1a4e0aa71a4dc290c1c861fe30bf18334c6e81209b930d8396c114e2d1b0b9387c9c2eb61f5b061387c1c4cc12d1b8ff185f8c7f82311b1a048290a62370955160d839527c370c130ff18906c2fc5261b86838349c12aa0e550ff185f8c58370b5d049e85c7248370d2307118a88250370a4319758390a40373f6b052189fac6c9137eb86ae85ea24fd70d27072d8331c114e238091f5c20041ae20e7104b8827e42ede1eb105588c2b42f013eeb8b58839c25dd723d106004dbae1c5a0e0c9375c331c1cb60d2712c44cbae1c060a031c3e4f3ae1b4a1eb90fa285ce249d70e191c75c300413520da91d68483ae10d20b589fb5ccb04676228611d0e49dae109e0ce714588c6ac12e61fca9eb5c39b410260b5304e18c20a72d7080106b88226c3d3608730bb987ecc14160c0b0ff8825c41ce23c6b85188974258d70e6d040985e2c1896087306b9837ac1336169b04c982b8c19c609c30f5187fb24757081304c98266c6b570873058d8226c5357082305714c6ae1ce6084b0bf587fa42e520e6d1b2187fb2555716bb0f7d85ea41b713cab86008296c190e0d87066385d042eaa171d05288225411060a349395c20041cda08130fff8f4cc6286273312e585f2410520c670680892a42f161f8b04258312c10e60a7304b9835cc133608f305a58386c3f961eeb0b4d8338c15c60dc304c9830cc10660b25043687c14119a17fd0f88832624b97080106b8839b471960d8104e88d13410e60deb0ff68df0c2fd217dd1db98338a59970e6d05758ce0c3dd538cb8400839b410262d730bd287e9418ca09e7044082bb456e60dc314058f22c5f162a4b043682bac3dd6087304b98266c1536099306198338a54970d710409828cc1326099b0fcd821cc2ee60a6b0585825d41c621ff097c5c204c7d16086d1ac58338c106609931e58890241335358b844d82a6c10e60973119c87f2c71613e8b86b882bac13d608730bb98282c105638b10ff84f22e1ae208130bb88f02c6416087306c585d2c1336233904c9821b43dd609eb04b985dcc3fe6084b054d820ac3fd217e9067182c943fa616a30f8c839c41ad208490bac4c82e15d6213104364f02e1ae2081304a48351465e2086c9405c204c159a0a751df98264c589a099a93f9c39141ad13bf386b88204c76e60ce3061987f4c2d4631f30ff88b134141531f39f798dbcc2fd13ef3957987fa46de70c4b06b98202c12e12af396268362c2e960d69187982c943f9609730ff9825c261e70d710f8c85d6410923773873889dce46e6080a9db9c99143d352b73857185a6c46e70d730f9585e525ae7080106b8839b410261fff1a598df0c2fd223c30bee839a41bba0a6904b485f8410220af106718226c19360a9b0f4d821cc14e609730bb9827cc1b96099b062d82d2c1c361fcb0f758302c75660a131e59823342ffa0a990f628b2cc1c653ab384098264c168a088505924f2ce10da2cb385168cf1269670e6d0ff6837ac10e60bf3044d82b8c74460a7504b849cce1cda0bed0bf68365c1b6e20429e99cb84c72660d9706db8ef8a7267080106b8839b4406609d105e88240474a60c9b0b4d829cc1ae60e8b07358312c3fd2265305ba85e74195120338400835c41cda0813192983a041c02170104788e94c11360c9b054d85a6c3d3608730539825cc1ae6177306c587eac1bd6099b074587b2c1cd61fcb0f758312c18161fe90bf48994c5aa60ccd04c98d94c190a0b2504a2829141ad12d538736821b45ca61fed0bce839d4136a0bf507384b94e1cda365384b6832a24ca70bc306544e94e15c60bc316314c94e1cda39631029821cc2f16089b0bf48338c2fba27229029c204c3f660a0b0fd58266c7e263d9305718844c51893d9384008326c1536169b0539825cc1ae60e6b0f758312c10da1fe90bf48f24c2f0209691b914f24e1002081304e082f0412ea177504da8370c68813f1386b88204c159a0ccd0ff88264c1a8a2113064d82a6c14e609730f6587f2c190a0b249089c338c194627229709c204c151e24a90bc587e2c10960c4b0439829cc12e60d7304cd87b2c3f961eeb0b4d8338c15c60dc315514ef8e10020e6d1cb18828c19da37c30ff485fa42fba096906ee8338c11360c9b054d821cc14e609730fd98282c3f56099b073587bac2f0209c105e08ad8c10da09750bba826d41b863f7c95b1c35c4159a0ccd164e87fc46ea20d45167e4e58e10020e6d0faf82c042eda2c63064d85a6c14e60d7307458312c78c70ca90ff44b18e10260ce305718370c6b460ca90ff485e2c3f16084b0439829cc12e6099b0f6587f2c3dd62aa29ad1c204c15160e8b04c5821cc14e6097304cd85f2c2dd609cb1551c264c186608330592821b4159a0c849251c5e743e5228a38bca87a842f0120a387368dc8c16da2f029b91c8a0c4e470d7107368204c15c63a2305e18370c159a1fed06f585fac10e609730b6582f2c12160b9b1fd44e88e1cda))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3aef987782bfc2d6616f90f5e829b449861ecd12f08d6ac775d30ef8bb1820041ae225e114578eebc10e616f305f987aac14d60b1b057c8b1bc3fe2090b04b9839cc10d617810be1825c41ce209b106988df4478df0b6514ed4b1be5f5e286f046a823346e51286f86b887d543f5a0a4907384bebe58ba0b65057c8dca2775f08010600835c43f660a0b0ba585e043fe20b210fc485d0465863eaf85b88260c1aa20a430fe38389c1cb60cdb071d87f6c1a1232ad044883342515f1ecd0fd6829b4105a0bc505128f8bc10e6174b0bac87abc13060d51052187f1c1cb60c8706c385d541c693e2f86b882fcc3d5616d50b84825c2545f08010600835c414021f410fb28fe5c15fe274f1267897842e820a51057c8c73c539e0873050587fc41a220a311313825c4739f2d7104d54a73e6d9e080098e7c200415f232cf04398db3e17e61eab04b88ab3e15820ad49967c7c2c2e962d0f1a4782f1418d924cf840085bac3dd60a7304b9826ac3fe625d7056a49d3e10020d711d2782bac2dd61eeb0439829cc12e60a0b04d587fcc15aa0ac1068887fc410920c709d27c35c453ae3a8f10c78392410920c6d0fd682894119a0e7105f98202c10e60d73067985d2c1c561fab06b587c6c3e5617910f5a83654401e289d068a4863e1ae20b910ff882bcc14e60e0a9d47c35c42ee20d1105c88989c6f020cf29a47c5d641a921eaf045882ac42d620983073787afc14860d630ba2833a43f8e0e5b120e4b43e1ae2082d0724825241c5a17590f5f87abc3e2a09831c984983e1002084b0b9585fa43d421f949e07c31d42dc92c0f857c839c2681f08010b7c87af410aa0bc10ff44803e108a20ea9ffbceddc690e39f719fb8282c5bee287699fbcbddc65ee099b16fbc7d9410e60d2b042a4e7de1cda0aeb0f75821cc12e61fb30b9589bde415a08550bb287fb265ef080117bb8266c1736087304b985e2c18560d2b07398b5dc2f012f7786b88204c63a220989dbbc5fac6532337784b98d72246ef0d7117508204a5aef080106b8839b4102608550fca824543d4217e906f4828942f3a0c6d053687fb42fd6329904b985b9417362ea0943bc20041cda0a0b0485821cc12e6178b0695839cc2fd617811a43821543f2a09150f508909a536f0801121b88c9c416e2ab7119b8282c796e090a955bc200413360b9b1e5bc21cc12e60d2b073985fac2f0234871d61482de7c6e233704cd82e6c10e60973069585fac5a6d233798e88e4dc14d92d379a438c4dc15ca08549c9bcc74450220c6c989bc39b4690e2c869f1bc39b41416090b0439825cc1a5617eb1a43821545a4a0ae50ff6490de10020e6d057587bac10e609730fd9837ac2e563487042a87e545a4a0c1516ebc7fb415ca178092ebc2b0473af0af904b84a75e10020d7118ab85b0415820d11057c825c417e6080b0439835cc14160d8b04658332c1b561f1b062587cac3fe21ee906ca834b43fca0c6d1d988368c178a0d910424835a416721fb898abc989c3d5609ab0439829cc13e60a0b06d585fcc58ae285d0fd64b15e1ae21ecd0ff8834b418da3b3105128ae727f2f16f90f5e8c49c10aa206713134ae5e10020d7112f38e25c2f021fb30639839cc10e60a7304b982fcc3d560aeb05d58242c2daa1ecd0ff8834b418da3b310512890b2712f0801060a8ff9c7a2e3a1705058382c10e60a7305f982eac15f236169e8bc20042daa0a6d0f55826ac144a08730539836ac2fe636178bea822841ce13a1786b887b343fe20d2d04c8831b417aa0bc50bd5832c41a920d7306454ff9e1ae20aeb0b75821cc14e60a0b06d5826ac2faa16d504c88c5024bcf080106b88a69c182a38e7057587bac10e609730505836ac3fe617d504c8822843fe2170906384e39e1ae2256711b387d5419120d950ff8834ac1a5a087306d582f5246cf0d710fd6834b458ce1ff092b3c200414160e0b0439829cc17e60d2b05d5836542faa1f550450829b4144a0e709633c35c4191217090b88829b4144a3fa69033cbe0416553fa78400825c417e617f30405821cc14e60d7306d583a2c189617d506508c2a2534f080106b885e043f660c730739821cc14e6097305f982bac1be60bab04858fc9c1a5a0c2d0ff885c2455213f2786b887eb418da3b31064482894485a1ff09193c35c410260a4d072687eb24a4f0bc104b985cac10a93127840085b043d821fe91712821524c4f1f65162e4e89e1ae20813052683934177e1fad1f818d21a484f1fed0bce837a2504f0d71040985fc4100a0c050502838142dae08f70fb787fbc183e0a1f0b8f87c7c19e216f1068987c4c528d3ec7840087e5410aa1ea1067285e02558f277304b84cb1e10021ea105508ddca598f0e7104b882a84138217809463c2fcc18560d2b04b888c9410a9374786258292c1ae617730405822ac72393d47873685e2c1a5625478ff485e7410a929478b77834e44f0e08b30bd98327c2df20b2505e587f2c10e6097306f58212c15363aa91023836347f0d20479c38839b27f0f0e6d1fc182e7415c52787845a8263415f2238699c3cd21c10a9238798c385acc3d7a0b251fc187f2c5532235898c3c327c2ff228fb04f78921c17de3a8785c68b0845ce2332116618349a590f2d250ff64d21e7eb60e6c9243c39b463b62ffb1003821cc1bd62e070ff685d9410aa0b2b0f95822ac14e60d730bb987bcc10160a4b04b887fa43e520d309703c2004415a0a150f95822ac59b60d730bb9825a410160a4b0bc0825c413821fe89003c2fcc1a56391c97fdc20041cda1fff045e85af43fda0deb0bf5821cc12e60bf306a5834ac3d560a1b0555839c412e209b10bc083704158209c106ca822643fca1ffd05aa82b5251f708cd05b28eaec63b6397b0439834ac14d60aeb058d8365410aa1fad0b5e837d44e75397b8736832ac1bd63fbb0ff685af410aa0b2b0b95822ac14e609730bb9826ac3dd60a4b1bad87fa416aa099d046a4feee100208bd1056828541656172b04558b36c14e609730bb9825a413561eeb052585e046eb6) (ReplayFast.packedGroup 6 0x172b0f95829cc12e60d730b8d87bac2d3624c314d55684610aa1f950fb29c84610023e6d1ba3891a42f017c118400839b4f3c22d7d340885e943f4a0bd70bcf9604646da0d94b408d80441a6e0c0f11af88c9ac023080107369df8414ae0d010fb696a82efc3080106b8839b470fe09010fb8821dc3d7a272b28b0975841a561f2b0455821cc1ae6177306f585a6c14962582bcf0d87842df20d7f0b6f821dc1b1e3ff6b0f0c20041cda46e10bd287e942f3e16df06ca87af445b146e1b570834dc181e2f9eb570c2004b9c242e1052b83404b54142e19ffb97d8410ed5ce1873687db464b208771ffb5538610020d712bd0826041b0209d1045b836dca8c150e192618233416ca28410b7557d861cda08130f5e8b32c14da0c6d0b668cd143fda0deb0bf5821cc12e6089b05cd8c58419c55d618736821543f2a16e50615828ac10e60a7306f587e2c3fda1fdd0bf4545861cda6a6104b987bac14da5261057185a6c1ae60c4b0f958951af4c3178b0695880fad4c30e6d042585cac4a8d526187368204c1b3a0b53042a8373416560a730fb5551861cda0af904b882fcc1016087306b9837ac18961f2b1a4387fa42fd208550fca85e7477bd57a18400839b4cb4217a50fd285e7c14be1f5f06ca834ac2e56087304b98282c13361eeb17bb85a7acb4360a106078343c151e0af928d05268610260d530be1546864952178b04258312c10e6097306b98282c13361eeb04058c7445d595aa186c785acc2df21ebd1395892a42f161f8b04258292c10e60a7304b985dcc1416099b051587bac11562f770b7282152c1436f2104a1839fc11fe387eb790c39b41026317f06a182d0c2e861f4304498324c2f2e17b7044f825fc19fe0b6d067682c4cdd820af91f36834e4d2420bff2c90d670497816921840091884fc4217813d809ef041b7d7e218518825c43fe609730f75829b43d9a0a3ea310c2004c04217810bfc94884147d7221be40835c2a4430d7122e087d94117e442104398282c1ad61ff111bf91c0288430bf3069582bac1ce20d950636820348e016021840082804f60217f906df834e4147e45c11d43822fa8f83359d06ca5ef0663fe08bf35e0c5fe4750d4bc1840087af415c63343044d85a6c10e60d730fd987cac681e1780b2e0c5cb418d945c192618fc8478dd59c1840087af415c633430bf485a6c3d427ec186b997b063e561f94b760c5acc178a1fc5051282ffc1a72080106b8828fcf1025f4105009ec041b7e40c106b7837e4750e08bf04668f1bc440620e90fd6839ac4dfe0a49053985fcc1ce140c18f588d1f4d6015f418bfc82004e68217810fd9821cc2de60bf30535825c478de0d30b9a0c200418020d7105b887ffc3d5a1f410fb28f5fc117e4a810fa69d60410e60bf30bc5834ac12e20e7106ca827042fca1ee91d43836fc2d621fe506d887fc4431e0e0b068582ad414e60d7312f082e2c3e960d1b04a585aac2e820d69058182d5414a2175914e78246413fa171907218ddf43f8e0827071385d541cb60d5b066d838ec1b0e08c704ed87f6c655a0a35061a8334415061691040485ab2eb030d7105b88282c1ad61ff10fc488dfc1b7e0b8d17388cc8473620b2706848356c13f60907052382c8c166223c50f7a87d741bc94a8186b88ea1c1b7e4c8104399f20614160d6b11bf87fc299030bf3069582bac1ce2337f06ca5e2061ae21771058487b3463fe08bf0bfc9dc04da020d110518883f412e17701840082804f60247019d43836faf6033f7f04d88ed22d6031eb10fdc52c0618261ead061882c8c3dea1fcd06e98f3aada03080106b882dc42f021fb30639839cc10e60a7304b982fcc3d560aeb06f982b2c16d60ceb0555825c41ce21fad0b84822c4105a17f928008a3fc1b7e0bb105c68b9c4736233210bdc821a41a1232ad0693836bc198a0e5b0728832ec1991500185b882d542e5a0ab50b6a836c413fa0d6f072187f1c1cb60e3b065d83424655a1f4514ffc2544199131ff9cbf838c41cd62d7104b84dbfe2eb61726937fc2d941cea0e6b053982cac2dd60d950fd683854182a172c947fc7f94185a0a0c907fc22241b993f7f840087ecc1ad6178104d8838541219337f840687eb246ff16b11b754f5fe1262097105ba89c842fe5397f8566838c41ae9317f855a8ce7c54be387e973fc28946cff0bc50fe28c74459e2099b05cd821cc12e60d2b0bf5880fa70ff0af9135f4a1fe10020a010672821541b2a08bd1a43834547c320bea99dfc7ecc1ce6087304b982bac4b7f0b9b1cdfc29b446ee0c6c98dfc266c3dd62ebe9f5fc2e6c5d7f0a6d125f831b24d7f235f1d1f882fc6bbe08730bc5834ac57be203e925fc35c410260a2d07168bf82417f0801143b85e04727e348706f585fac10e6303e919fc356c164d3d3f8ff1833d4164e0d5b05234e4fe4c1e097305cd8c74414da0c6d1028890fc10013a3f8fd982dcc10e617730bc5834ac1036203e921fc7e543d4237470bf44c0fe12e63dde901fc39b4690e3d470bf487e5477bf1fdd0ff64af7e2fd6097304858f77e173631d110d64d77e10020d7104098282c1bd6099b1a438c74414da0c6d1a6f87fc4139a0a8904c9828cc5ebd34df8400835c41026177104a488ce43ea62f5f85928b3c43f9625270ff44ad7e1ae20e4905c848d7e10020aeb0f75821cc12e61fb306f58212c2e563487042a8983c3fd23a5f85e085e0254bf3a27119382bac3dd6087304b987ecc3fe6172b0fca8215415f220ec97cfcffdc744e2327057589c9473ed339f87368204c2efa1f7d047e833f415fa1693054b82adc1c3e1fbf06b6823b4122617130fef834e410022a2f188f82bac2dd61eeb0439829cc12e61fb304d587fcc2f0225e106b88e47c775e1ecd0b6a85c2473ad391f840082284581d311f9d778200418020d7115cb82be44bc22fef0fc4821241ce20bf3043987ecc2f020b210f4885d047d5e1eae97f7c200463de1ecd1f17829b410e60bc50fd9833cc2e9617810fc88328416b131ef8400835c43fe2218f0505822847691)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24ad067489b24489a177b042c8a30a97530ddb0bed87f6c5e5a0e5b0fad8336c170a0e3b0bbd8229c140e0e271ef48b712b353080106b89f2a41ce2097106d887ac415621ff105058382c121608730539825cc1136092b07398338c2f0209a305dc8345472497ca9840982fcc181608730bb98266c3d360ae3067185a8c1346099304e18a072a1531ec9057c934a281530e230b5c5fca61bc6087d15555bca616e20c13071d8229cf65252c906845eca6182608a705d38394c14c63cc2a994c35c4fa520812a194c348c1b717d298516838b466c16d299b1485de29a53169f3a94c7f7ccc515529860082dc4182617a106d0828d4170e178706ad87d6c12760ca7055d834241ca60aad0b6283322cc5316ef061b98f24178a1fc505ef8fe6c147e31d116788c42413360b9b0bcd821cc12e60d730545834ac2fd634870ff485fa43fce602987368c6ac9f921fed2864832a29f9308011251839b2af9317eb1a438c6aa8f930bf30bc59bb22b7930db30f598394a97930da50f5c821e42e7163c98ff397722879316f305f98dca2bb930d7104099db24149a0e4d0607829fc10da0aeb0f75821cc12e61fb306f587fcc109634873764c5fa4be221fe8bb64d5cc42ec654c8b364c304c3f8e209d072d8388c5f794ac984b985fac690d52c985568394ac5931fc704138396c1ab60cc704fd8bdf42e3954c9bdd895d22c993238105218331c42820e5b06ed8f56ae1930dbd1f5e5432610020e6d062587cac2fd21fe90fee82f042f2957498400839b410261fff320497e24140262312c2485fa43fd209c10f9482f04165216c104b882fcc2fe61ff30405821cc14e6097306b9833cc1b160e4b0ba58332c1c56091b0b8587bac3e560919043685e5456be1fdd140e83454168617430fa182c4ce4420b03074487b142eb2235b06b456126c092798906b882fcc15d67830b024c242c12e617eb2e4457e2610020813364498a242f02458905058382c121608730539825cc17e60aeb067585fac1ce2086d1a43832c413620b130b9651626d31279898439837acb911698986b88204c2de60bf305e582bac12e20e7119b4821b4196209b1069887c24164a0a330b96833ac14e60beb2e4458a2616e61773040d97226147e3486b644c20041ae20e6d04099d4242f021fb30639839cc10e60a7304b982fcc2f160bcb0615834ac15d60ceb0485825c41ce21fe90436829243fe20e310f8482c941466172d040685e542f3a16e4ba84c39b4ef6208730fd98282c11d60deb3f0485fa4a8120969051f87fb2fc13080106b88204c3f16084b0625829cc12e60d730f7987bac1016086d04b8839c466d20a490550826c41a626cd10b9655026dfe20e6cb204c39b4135a7cf104b685af4e3e257f13bd8821cc3f660a0b30389bfc62fd21fe90bce8cb1aafe3080106b8839b42f021fb30639839cc10e60a7304b982fcc2f160d2b04958242c12e20e710ff4822242f3a1ff10bca85ac41a2971f18400835c414021f29057287fa42f161f8b0625925c410e60a7306b98282c1c561f73040583454b5a224ed07385f3c610026c710500828fc10020d7104099b5c4117a348706f582fac2fd6081b0439829cc12e6177305f985e2c1796176b05c58242c16e6097119b48270411121ee90ff883734f5a21f5305925b5c610020e6d140e9d9c43fba49710ff482f0413822ac6a4b8c200418960a4b06b985dcc101608ab04b8837042f29767186b885fa4738a2cad0bc58312c10e60d73146687ecc10160e7106248dab446596c71ade8828fc690e0e6d0ff69c0c4cba20969043985fa4595a1fb33038c7e2c18960a7306b987bcc10164dd0bbd8c200417e6178b1434839c2f763080106b8839b410261fff0be487f2410520a8f0fb685bb46652178b0fc58212c189608730539825cc1ae60a0b0ba58246c3e36099b05a58386c2e36085b0fe587bac101609710738912c4135a08890ff885ac418920849055885e8c7f360d590fa985c0c59f944b186b88204c3ffe086d052487fc41c621f090b8487f0c164a089905198200c587157318400839b4102672310fe482a3c1a021f010fb685bb466520d8f0bc587e2c10960c4b052587af44e5608730539825cc1ae6177307158266c14561eeb0b4d822ac2dca0ae3067185e541a2a0aa30ffa8264c16a6086cb918d0a4499a2093eb118c35c42f16084b0625821cc12e60d73050587bac101678318436825c41ce20a311c085c0c610020e6d0bc087ecc10e60bf30bc5830ac1a5609710bf487f74781e1794ade8c37ac2fd6081b0439825cc2ee616f305f98242c16e64dd186b8825c466d2249cb2e8c20041cda178b0615834ac2fd20969055083284c1221fed05f585fac14e6097304458242c173672d0bd68c31144fe55ad186b882224191217c0b968c35c4102609ad05668333466921ff0b668c28cc60594cd18400839b43d7a272b3f2894544aea21fe90bf482e743e520ae3044d85a6c10e60d730fd987cac5145575186b88204c2f161f8b04258312c10e60a7304b9835cc13361f6b0fe587bac2d360ae306718270c132608330619821b4164a0a8906e6545461cda179d06ce8f90afca30e6d16659fe442fd278513528825a4c1221fed1392830aad4a308010736956442f021fb305b9821cc2ee60c2b044d8206c2dca0ce3182187fb2f0a30e6d069587cac10e60d7306f585a6c51061fecbfc8c35c41026178b04258312c6686087304b9835cc4b8608eb0fe585a6c14260ae3163585d4c16a60b250436825242e5955918736946443fd20c4b19a1835cc2fba169b06715464610020e6d05e085e543fba1fed06f582fac10e60a73058d8226c12560ae306718345410461ff51eb550a461cda0b6d067682ffc66861ebd154e87fa42fd2089b0f4d821cc2ee61fb3060597c42c1230801050087a844a495f11966382002de230e6d040995384116617b32e8882fb42fda0d430449836dc16da0ced05ff85be4b2415d1187368204cf82209ed06f685a4c116e0d6d048982bfc2df21ebd0fef968441656) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a60a822c2ad4f5096045940297e141b066784afc2cd7046762244904215de1611c216ceabc2c2384109d6785b1c295a141cb60cc715f887c9c3eb61fbb132d58e1618020c131a448380c2fc62bf1066382b1c2d8e0e5b06ad85d6c1b76230905c383a1c154e0a19043087e842eaa0e530699834d2ad0b0d272d4291a1614461fe2bd42de0e4e5095a8586dd82f1c56114a858fdd82862e50b0c01348292c14dbb20805057387b5c19ee0cef040f8387c113e1eef38428313c500a6538b842c2be43d92608584c682384be097f0584c697c161cda08b52eac8eddc124a34871db68e7dc3fda176514ce52c1618020b710609835342e9a0a5329ec9fce4164617310ff185d041a4e09a10bd08e0c2d20b67f9308287d3c500a7a78b082ddfe4ac0a0c4f137582c8c4cb625c90ff15581640b63f6b07218290c6c920d27059385c9c3e4e0e5b06ad85d6c3eb60e3b04538276c3d7609fb05ed87eec655a39490b688996c18026ff90690824842e623ba8b7fcc5a446fd623c4bbfcca014189e201ab3fcc5ba48cf20a611698925e4a7f24479069754fe69bf2382d041c85f3c7ed609830521537e61cda61f93f7c827b41bda0897045b826343d921fdf045a8c5fac3f30ce70f648a09afdf346f906338295c181e1ec9057c82634d7b146f98400835c493725579074087f8417e20ae7070085c0411e20af1102d8fdac3d920af904c687f9c1c860a4321e4822d41a0636490439951846cfe0d2704f985d2c1bd60d31072d8d21c3de608a705398da042fe60b2b0b758239c1ce21f9506368fa04713955798f648806c19de0af904c696f6462fd4979858b82cdc141e1fef0fcf87efc12fe0a2f041c87b2415f2098d3dec519e698f27a79859187f8c1a4e17270f938396c2eb61f5b06638309c3f7672b8a63cde1e4113e0d2f23ec911e610724038bc3cda1e415ce62d8b43cd41e4107217cf316c541e61ae2081321dc85fc4100a0c050502838142dae08f70fb78307c19e216f1068987c4c3d9208e114a350ee6bb720e1f316c576e6d3720a570607837dc3d920af904c682384116a51a0b4dcddae49373080106b88360413a20c370f648263411c208b52a305dae6c5b20cef26ec82be43d920c3104c682384817172b9858b82cdc141e1fef0fcf87efc12fe53d90517978e44cb60c310b5787d3c2fb20af9047087b24131a40b9adec95182fe7324db29ec82c8c2e621fe3069382c9c2e4e1f27072d8356c2eb61f5b06638241c148e0c270f838bbac7e120e4304ae83792ca7334890ff185f8c94720cc71cae8396c2d521fc70ba08e62414855e3987218290c190634210b8e82c9c1cba095d06ad8291c7e114a3998cd8bf444061523986ed87f6c1cb60cdb06638389c45014c399cfb8801c14da0c6d04398a2e2f0730a5b046d8396c19b61fc706938271c4f614039840982a4c1b2e0a3f045a87b2411c2098d378851f662f2e73d8bdecd5384b7b35d5934ec5af66a34208b506fb5cf661a7225daa9ecc2dc41826094d05a682c8c7a7d6dd9851c8936a9bb30b71060982414160a0b2313585e766bab2387f34ecc7cd4ea5149d9858382f941ab60906b0eccaac42d7141d984b8830c4bdb30b230ff18aac4137176d98400825c4449a0e70a36ccb4c4c5b17ad986098390c1486272910c05cb662fd60a9b386c58b66d1b25cd933ac8f56ab9b30e3b069d85cec1cb6175b066d87f1c2d8e1ea718625a36616b626e912f05c366408e0ae2a86cc2d6c4dd22004a06cc26943e4a0ca50b528cab4d4b239bd069d59d661bb61fdb072d8336c14b608a707138f804c99163598600829941cca0a54aeacc22d45f3d6d59844282ff411a5755984008358477796559841c87f64a0317959861085d02b2b31e9f232c5a566115a0c34a4acc35c412e23369107f5856610020e6d05f982a2c1a9609710f4c827042d3a08a8a32cc205cf4b3405904a756966184217a8b52cc229c3d4e0e5b066d87fec2e767c59995683692b8b30e6d0409825b41946099311d58266c17361f9b0439825cc2ee60bf307398c3a280b30a373bcc5fe665e060cbd15415be66130a0e230f5c5de661c7e5b98abccc7a6cf732177306055ee667dd6396aadccd1664cd32659918628229c70ca7e98a1ccc5ecc1afa0de2aeccc264c19461feca6ccc39b4197a173d0ff6596662f7a6298a2ccc331c2d8e09c7072d85d6c19b60ddb069d8236ca5317e99855387a9c2eb60cdb05ad85ceca53166998fe38389c1cb60cdb052d838ec3fb6529994028f56ac5330a7d0b8e50a662dd250a905ec83894124a0825041c87f643fbe0bf70f7785f7c107e0817051b87f9c3ffe761904d287c94655a0e3b049d834ec1676173b072d8356c2eb61f5b066d87f1c3ef616c704bd87a9cf232092f06e7834648a330d51113e5e4663ffe5119060e827fc54da0baea88cd38643d3e0caf13f083544130677e8a70cc7ffc187d76198fff91864187d6619ade48304a8c330e3f280c82c24983208a5055287a945e5a082f0548833441aa20caea60cc20bc15220c3705ef832bcded20d510f5e83344b4d2093ea80cd2ba4105e1e9f065783544130667e936f45dfa650da083d06ec59fa616e20c13066282b141a120e3b0b9d8396c19b61fc70f538f8a418856de9b0f48376c3fb60e5b066d85dec198e08a707138376450da083d11c0587a618020cd1056887f04495a0ba11494891343ef60e0306ad954a4150e1754a574c300416e208a5055287a947c022f2d04538329c3d4e0e5b06ad8336c2db61f7b0b9d8342412a20cd1056887f041bc2292906575bda6147e169f06fb87a7c2dde082f06578354413065169045282a943d4a17b31f008bcb4127e0ca7066882b44b3520d5b0648831bc3ef624ad067483762a2d30b712834824fcb4d20cd1064882a4490d27c69072d833141c760d08ad34c376c3fb60e5b066d8331c1c4e70c914365f1a618024869072d8296c2ef60c8706c385d041bb217550430828d290d31fc738648eeb2a0d359a9063785d1413f24ba9066882b441922) (ReplayFast.packedGroup 6 0x1fe9040582ca41ae672112f60569d61ae2547505f0837c43f4e0a6705738379c3fce08b526f285fe4e0495475adda87a7c146e16ef0b4f837dc105e0bf70f778205cd5aa77b5059a9bed63e6a4fb5a14c9e192ef6b4c6506ef94cd4129e08391c3f56ed61ae208132f5a82014180a0a05070285b9c13ae08f7057b87dbc11de0cf10b788344c3e260bcf39f29c6d6afca16e9041c89e1c167a276aaf5ad92d4100246b5067b833bc116a7e64a35adcad4174a0be70feb827dc8dc972b58400822d411c2176104b0939942f020bc907338255ca1c964b58400839b48e6a0bc90be487f241cce0957067b87bdc12ee08b52b9a9839410721ee8ab9ac5e2ca4aa084aa39ac20041cda43350bd287e94116a5810a99ac35f43ff262a4a19ac3004182608b52f829319476ee3e6d261c82cf4e46a0c29051485bdc1cee080f055a87fe4171a0c191610836ec3f760a43072d87d6c150608a70f9391a141ca57235860082dc4986a0941070482d9c806a0916a61ada0d41bae0aef062785fbc156a58358ffc94292d06b0c013fea835042eae0937201ac7fe4750d7fd586009b75414ca0965072782fe4173e0b23055a82e343fc62c21069382c9c1cb60d5b04538291cf5b16dd5ade29af04169d75d584c69cb54116a1e9f051b85bbc127e0bdf061b85a7c1bee1fdf051f87f9c105e0bf70f778205c3df216b30f9a9cd54d5ab5bc504708253ae5ab67e5398a90d543d3e0a37049f82f7c186e169f06fb87f7c147e1fe7041782fdc3dde08170f7c85acc7cda735533aa821cc400e21ad163e93662ceab0a0b06f58266c9b322337186489472e6ab5bc504a7820e499a143558400835c4e2aa098106c08274413e208b706db821dc2d661ef924aacc96451b9715584099b15419260d9705ff85acc3df22a9d044d82a6c3d36087304b985dcc14161eeb06058bab2a4ab087304b98282c13361eeb17bb5b1561ae2785505f88225c10ae16b317c25e15610026a652dca82e0417920e6704ab833dc3dee0d0f06c7825dc2d661ef92de2829dc10726ae0adcac20041cda6d950bd287e942dbe0d950b5987be446d96d95a0ca82a5c156e170f070f8257c15fe16b30f7c96f14119e51958f5e886f2c32b1f6514e75065676ee4715063b82a7c3dbe0c5705c7917949e29469590b882bac2dd61eeb1cfb821cc14e6097304cd82d2c2e36085b2c4a825b41bfa169d126895c543d315895873687fb43f860add066e9fc542d9a6d58bf8ac204c1326092d167e53c56fe0a7715ade28273aae2b0c15058885e028e2b16b30f7c9366464b23b6d140e5cc561ae20e6d040982014180a0e05067385b9c2dae09d7047b82bdc3ede08ef060f85c7c19e20d13064f82f3c2dde16b30f7c9bf9410e61fb306f593664c42a169b06b987cac46b25215905687fb2c42b0ae30736980541bfa235905ce82cac3e560a7306b987bcc1696080b0b4c825c416220d30b00ac39b43fda082314d2882b2dfcb0bcb1458820e4afcb5bc5042759f96a7ca08050b738275c15ee4be584779cf96b78a5784a9f2de79417c21fa7053382b9cdbcb0de726f2c2384ebcb5bc506b3557962eca0dfd056a51796b78a2d7cbcf2de594bdca1ed104338395c3dae17d720f2c2384fdcb5bc505ab57b96b5ca0ba505f387f5c13ee0cef2372c2384f5cb5bc5052756b9610021761047082584c9ca16b305e287f14144a092505ff8363c15fe37e8b272c200481ca178105e48399c12ae0cf72872c7bdcc1cb5bc5053b503963f660e730439825cc15d6089b048582e6c96ca5d6505ff87be455394b65854b82adc2e1e0e1f04af9f596b78a08ceaeb2cbddc3d3e0a3705fb87bbc102e4565ade28253af2cb0801069b8303c2f3e2327057585d8412c22808bf32c5d8412c217812732c7ecc1ce6087304b982bac12160b9b17bb5a9962f3e7264a532c5e146e617265869b8303c177e0a7f06bf88c9c5e4a0bdea632d5294d0c974658400839b43f4a179f19a85e196166a08b53d2c5a19610023e6d188e839c412e266a504d88282c2f02087306e082bac1b2a080d06365ee9616460da915d88378a974b0e6d061687f9418da0aeb0f75821cc12e61fab06b585cac49a21eb5147f82b743f2969a585e287f14144a092518e88c42413361f9b043985dcc17e60b0b3352c39c4b94a0970bd52c23042f015aa5867c836c41ce14aa5991e8e5746cba38dcb152c2e34f50a22e130225729610020d711f758f1ac3fe154a585f987fcc894b087304b98282c637d68a5a29282dca914b0cc71c3482f8aa14b0b8d3d4258296166a3d5aa052cd5c42d1a0e731884825cc178a090b19df59c9618260ca504c2910941ca60c633992c7c0c1bc60d230b8e50c96156a62d8be92c309c4fc15d2585c694112da4b098537945349614c60b78ba92c7f8c2fc60d231060514962ee6081b0ff65649610d217e8b492ccab4c249492585b885b14118a3ca8b092c2dc418267a250b9282b14198a0e5306848288c1c063730bd12c2dc418260da506c282e141a12306907295089618260b232a1283694884a09851fe45509616e2172519545109616e20c1306d283a14130a3564b812c20041ae20a81074082f842fc20c1105f88379c112e170105789af14b78b0ab52dcc5af161ace45c5054694f163fce08cd05b2833543d5609ab0439829cc1bd60b2b19c351716182e76c5044682e341c2e0af920e28d9fcfd8941c584929fb163fce0e6d1bec890e455b576c5860094114167a087d06de85c74198e0ac70b638271c1cb60d5b0bad8336c2db60ddb06bd87fec1c0e0c470fbd82e1c1a760e8705538236c3fce175539a287f64107208e70bb38cab4156a248110728334462ca0c513cac5cd169a8a099b05cd821cc12e617eb04c69c1129a8b31d104c682ad47ab632ad057c9518418624e450536949143e9a387d05118efa41bca1ef4a722c39b415d61eeb0439825cc1bd6084b353085fa47f1a1feca922c204c14da0c6d0b66820b413260835071a828b42fca0d510fca8b36c11ce08691fe25c11615f2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c5cabeec35742f320902a3eec378c6dfe0c06adeecf86cce4a084ca5eeca0144cb573dd87368399c152e0a17276e82894574208173aeec930c76ee0b6505758e7dc1b2a69dd843985b743f561fed30eec2274193a245922e087f945f394edd90748eba449860816b36ec300416e217b527ae8250414220e11073382a5c99ba0b67057c97c14102d4cdd86be87fe4feba0a850554831641af60b7b246ec396c1ab60cc704538209c4fc17f5dbd669a694c1196f5db4d2931929ebb0c01364e829941cca09650f7b8257ce6ba0d7d29ae5cd76faba535d872782be4be0a1e9ebeaec5ba43ff2465d3cae82094144a09c50be290132f2bb6f4d18e89a69413360b9f043982e3416460bf30ff1825c4164e0c3106ad8291c15e9465d8f4f9399476ee705d322e8c744d34a099b05cf821cc171a0b23054282aa417e6445cb22ed3674ffa9445d84b887f8c18620b271958836e2e0bb0a25067c821bc16460a85055493674173e0b8d06b187f8c1a4e0b270f938396c1ab61f5b0723827ec3f76170d0b5c831e418314d9d8400835c41cda4ba52a528ab646fb20aeb0b7587bac73ee08730539825cc14160cab0fd5826ac16aa1eb53e0687d941b2a16dd1c768227415aa0d11056087fc42d620c70b64ed8ab4b3da08f9041282894138a17c5067c82be4c03a64ed2de287e3c1646404d0600839b4150a094f27328eddce43a0b4f25d28ab646fb20aeb0b7587bac73ee0ab5316c9736410e60a7304b994364655a0cab0fd5826ac16aa1eb53e0687d043eca174106ca826842dba1fed0f8e8227479560ad5072d824441bb60cd0b90ec2dc418260b8d1dce8e6c43fc6200919568349c164e1727072d8356c2eb60cfb04fd8369c180e4decb00ec2dc418260d7d1d7087e3c198e16c70f6382c8c1cb6175b0fad87bec3ff609a7069d82a9c2df632ad202682a149bdb0da5249287d141ca60d09070192992b3db0e6d04099e5b419660ab305e287f14124a4ced059e835f4f1da4d6d0fbe833f415fa0d6d04679edb43f66087306a58a31cc32a0a990b8890f2299db64ed1b3f9a694dba964edade2913b6af4208cebc76c39b410260b3d06be935b43efa0cfd06b68233cf6da1fb3043982a2c2f1628c730ca8f18af6db08011ba387fa42fd25f110405835cc3e561f95042a87a8474bd4d6d84098264c6212099b04398801af2db3e6d273691594fcda0b3d06be8233c76ee4c38bf36d6f14119e4c6536ea539b62dd26f4d39d69e9b43fbd466d8ff28d182f4db0ab5363695384b9b21fd9195687abca472098306a895cb2d8db0b3d1d7089474158e16c70ff98202c1ab6175b04b9835cc170e0e870f7587cac2eaa0c6d0fca82154105a17e50fb2820d4e42209830fec87abae75b5f051c3f82ad43fb246ad059e8eb844a3a0ac70b6387fcc10160d5b0bad825cc1ae60b87074387bac3e560c6d0fca820b42fca0caf0baa83544186946ad865783544b9b2523919568334415226558b156c20041cda17c90fe48343cc1ca16e9057c9468410721fd904bb82ddc1bee573505f482cf4156a7f2d84c183544b9b25239195695cb619a20a9133f4987a2f65b0b8d1dce8e6c4664232ad069382c9c2e4e0e5b06ad85d6c114e0ba706d38301cc249452d87368204c17da17ed05a185d0c15260d970bcb836dc2f6e1e8f044f8337c1a5e7f4d0b7495e84167a3ae1066382b1c2d8e1ec7072d8356c2eb61f5b0f7d87fec188e174705fd85e9c1a760aa70b7d8cab42ff2080105b89c7343f6608730b7982fcc2f160d2b04b8839c43fd217e9042a830c4138208b1069487ea41aca0d31059182c2413720db9068485ce42e4a4b0104f187de2e39b08011ba391f243fd217e9043982ca47efe178106df831a4844a0daebd66c39b410266f4d05f685fb419260a9306cb85e5c1b6e17b70f478227c19be0d2f051f822d4be9a7f4d0b7482be4107257a11f36979d2fe9b5bc50b6757d36b78a7784b7a6c2004fdea08f90412827142f8a6e4d040282b9c3dce1ed706eb833dc2dee0cef05778207c1c3e1eef0be7822d415f23b7727328313c1afa414d28a6c5d8412c21780a0a6d0234921a5e4dae9285fbadc9b0c01202682f2418520a2905338395c15ee09f7070785c3c1aee0bf7067c82be4e56a08b5073b8eddc9cca0b2306be902341832490d0fdd8cdc43eb61f2721cc50136901a640d2fc6c20041ae2738d04c0836043da209d1043385f5c116e7cf50fab5ce3618020cf9057c906341a821fa704ab8275c3fae1737055b8235c146e2f711dbb93994811a490d1d43824da831b5f0d274685c5c10be6b74a746d7234174a17e70f7b823bc12be0e4f0fe787a7c76ee0d7d273290234921a7fd4ae46d3c341cce16e705f382a5c3ece081705b38eddc9cca0d7d204692434c11b3a87048b5023610024695073657c361ae20df1381253c368aca5b0d0fb78297c149e53351cec56c36afca7d650400839b476ee4e652de285e3c14ee1f8f059191a54921a30fd3fea82e341ac648a51d70524361cda2ad91bec8e7dc15d616eb0f75821cc14e60973065587eac13560b550f5a9f03416221f652af283654841b16dd0ff65f03610020e6d0bc08fdfc1c2a0add126859036166a08b50f9a87a7c102e4fb4a406dc7d4c7ea5ff5045a87a7c102e6ad4affade7d415f247f525b296fd417c26de4a3fac2e9417ce75f4adfad4fd4e56a1e9f040b9d7d2a7eb16e725f258fd63f4e09d70feb85cdc156e72b5051b5d7d615f279f525b2967d48ac979f5868b9e592b3eb7ae539f293794e56971f58f688219c2fae0af93f725fbd610020d71267a826041b021ed104e88219c1cae1ed70beb822dc186e1f57045a90794f9eb5bc505ab820e4a8c14cf586b88204c96ea0a4d07268345c2e2e173706078383c103e179f042f82efc17be086d045a82bacf2ca087306f58e7dc690e6b75ade285d3a96eb0e6d0409969d413da0ded0f498225c152e0ab70b878387c12be0e2f0fef822d4e2ea08e125b25c5d67cda5bc50467820e4a9c25e75859e8dd1c4a3a) (ReplayFast.packedGroup 6 0x9cf043982fcc962672d4b389c81f4690e4d990f6f8315cee294b13854282aa412e2365d0618836e42e464aa4b689dc84caa267e233c895544e3df22d7d062b96f12f22743a31f3689474400e1ff30439825cc1416099b0f7594e8c2dd25d64bb09c39b410260b3d39099104c1cce0a972e098315ae4270e6d040987bdc12be1edf2e09c5acc3df23e6d3f1188af2a827573505f49839288270e6d04099b78c1bda0d6d048982bfc2d661ef91f3697f8e4a3a17f30ff98202c18160a7304b9835cc2ee6171b0f7587cac3d360a6d042a82b8c10ea0822b6f1c20041cda0c1324b19238c2f921fc90fb68363c84c617770b5987be42f6a72d506fb82a14ae6a3cc505f48338c15c60a770b5187b0ccb320bf911d58331c2d8e1ec72a318254c1cb6175b0fad87bec1a760aa70b7d924941ca548e3b0718b5f4fc4653a2b071d966417f20cc70b6387b1c1cb6175b0fad87bec1a760aa70b7d85ce4a6c643233f1154d8e16e20c133cb19518ce5aa1725055482ae42d720b310b918b96af2c709df055f8eddc8e29496384fc9f68ca8c64263353199664198e16c7072d85d6c3ff60d3b195683694150a7722b531cb5f4fc4643a3055f89af41a9d426386c785fdc2d662ba1042a82d941bed54638400839b42f6a4fa30be487f241b1e1ef906fb9d754ae6a0a8505f499e8c14ed4fa3baea82a14a74667a3b2cc8331c2d8e0e5b0bad87fec1a767c58a9d1cb5f4d34643a385e29ea8afb471f85046285d143e8a74a316be9ca8c2f6a5ea33d519a68e7cda20070439837ac9872093f135e8253abd4708010736834043eda0a7705bb87f64b5417aa3865982acc3f8a092526b65ca8eb9467e2306a782abc3fb2387eae51c363c14ee16b318015d28e16e20c1332cc8331c2d8e0e5b0bad835ec1a760e7b05538342416320e5324619d48cee470e6d2691994f4864658230fb68363c1bee16b305b28831410a94323851287be457423c39049f5348ef0aa09deba91c5ed4eba955238bb199b749c454523845c8206416f15923860987ab414c60d630729821341c461fe2bf11d94f4b0455e2386ca9a77415d54e2387369cf74ff861ef704af8267cca7a582305128ae843d3e0b651dbb8930c73ee0d95057585b7410e638ed0fd598772f0470d2d16185608e41d23ae904b88ae8414da0931063a91f02ff876543059e835f410fa3ae1066385b1c3d8e0e5b0bad87d6c1bb61f3b0b5d835ec3df61ffb0ba382f1c3f8e0d27069d839ec154e16fb195693b0c18620c130bfc9750c1b4a70c307298388ca5854ec3b96185cfc119e1fdf057c82d94119a09711ce7890a2e587767d293e54b0e18020b7106dc87ae4979217390ba287d1416320d0924619fca4aa86092118de5230e15222970b861c2dc4118a16c50562958f42e720d09241e9ad0cca7a0971061882ae4d7061eb8b5a1c39b41bda08cf073787abc4c861fd92c925750e130a0a85048182ad45b895543ad2c83002ca875bc50bfc8304cb3fa5e7d3b3e921f4ca7a0e7104b8822c418620e31222182614d8860e533fbe838ec1a760e5b0bad82f1c3f8e0d270b6395f7494fa0842b621c229c1cb60bc70fe395f746b11444386099e20cb7060cc70b6387b1c1cb6175b0fad87bec3ff60d27069d82a9c2df632ad07298388cf3f95b83855a9760ad7071ead0bae8388c2f9a17890548822442f515d8386009320ced060e5b06ed82f1c3f8e0a430721835742e3a0c3d06f18388c120640d905d487e64a1b236bcbb41c304c1c760cfb04538cab41ca60e2306f189f84104e0a2706ad87d6c13f60a0725e45320e1a4e1727072d85d6c114e7d24bc41c304c1b267ffd210182ad4ae060d270b938396c2eb60e3b06038309ccbf95703860082dc418261ead253e8290c3f8e082706138289c1cb60d5b0bad87d6c14b60e3b067d87e1c1c8e08a7045d827ec3e8e0d4705038cab42e720db51f0d87ae42f9a084d06d298b242dc616c50b99834243e1a1789064a822442e814203853182314b0060e5b071d837ec655a177906d2822e48fb958038ffd8349c1b4a0de31956822e4da52093abffec2dc43d5a0cc7056385b1c1cb60d5b0bad87cec3ff6174705e3834ec2f9a32ad06d28aef42d8a0d5d0481834243f321788b2fec290c655a35bcbcfed2f241bc559fdab7e8349c164e1727072d8356c2eb60e3b067d8229c13f60c072e7e55bf686fa0cc70b6387b1c1cb6175b0fad87bec3ff60d3b055385becb9fb32ad0609979f4ecfa487d329e825c418620e313fbe8369415720db90b9c903f61c463d7cbfbec35c416e20c1304c283a141ca60d090be987e243fe22c31050582c2c10e61773259e50df6d0fa5e7d373e85c9494fa3f710f5687f1c184e0a27072d85d6c3eb60e3b045382e9c1a8e0a072dee579f6cf7a173eb73edd9f494fa667cbb3ec2be4c97a0d4eb33ed21f4ca7a09710618909f47ee14a7d8609824cce649527da43e994f412e1427d8fe38209c144e0e5b06ad87d6c1c760cfb04fd8281c655a263cb43edc2f4df79487d86a785fdc70fe08390492830bc7cda73acb7ded5ef41a9e0af9241e55ef6a77a67bd87368204c3efa0cfd227687f7c124a2ac2a9dec2dc418261ead329e992f412e20c312e5e90af41a460e2307298229c154e1ea7352c8396c2eb60cdb0f9287cec3df6174705e382bec2e760ab90be685ce43e8a0d090bc482a4412063588a15ec36e459861efaae5ec209ccd920d5b0b8e827ec865164bd87368289415f22ba1053b9d774129d70bd865285c948c7a08a705538396c2eb60ddb041d87bec128e0bc70fe382beca67a3588a59ec2bac3f362548a99ec304c3d5a09d3271e8378c3fc6084d06b185ce4a279653d85f987fcc10e6097304cd87bac63a2369ca89ec30041d0a09b90f98820841c4231bca71ec3974150a0902ab1ec33e415f21f8ea31ec304c1ca617850b698378c3fc627e105b887ab43f8e0c27072d85d6c1c760cbb06a383424109a0d0d05868a7fa907b09df0b9f8353c2fee5f04a01ec349c3e4e0e5b0fad8296c3f76)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc150ff68227448b16e6b86fd82fec1cb60d5b06dd8256c500a32d0ad35c300418266d2b05e4830a41452092904b38355c15ee09f707078243c2e1e7dab0bda9f88c8f9608f9067c82be43df20b3d0fbb839dc171e0c190bd9836ec3f760e5b0fad837ec114e0b470f939648c873240fd05bc5f6ae3fee76ab045985acc178a0a2504928c744d34a7aa31b3f82e3c1336080f059e839dc10e60b8d05fc82fcc83b176abaf9582cf49896718b073b82e3c3ff20c190bd9836ec17761fbb072d8356c3eb608a704fd87c9c8156080f2a5296a943eee0b230b5c88f142e4a6d24a055c304c171a23c0af95dc0acc8560b8f3d958f9b440fa4c3905fb5ecae11f20cf9057c8cdc41cee0b2321cc835f43e4e3231060c5b4aebc560c4d0b8b85cdc181e179f042f82efc464e0aeb0439837acfc5639f705ef5f8ae744e6b74af15d5c2c3e2e1f37050787fbc3f3e0c5f0fdf9172c8f960b3f3115948ae144a43a2b115c2ad4e05616bf3215960ac3e9e0af92f8285f7ac8570e6d040987be46579582b85bf85ecc1afa5834b815c20041cda4f0b30a5821543f2a0973050a838541ce617eb16eb51f2e10027e23329e82894574243f3042a87e54a0e60ce506f585e0410e616a105758ea7418e145cb873687ffc167a718b05bf85ecc98961f4f0ffc9f12c84967e23329e8ae8487e609c50be2833e4ce9673f3057585bac3dd608730539825cc19561f1b04cd826ac1cd6085b060d9032c2fbe08cd05b292a4c1b2a16dd04de5032e1cda634b06ca8934416ca0cdd06aa919b2ce977e4b30a5825cc12d60c1b31a58365416ca17deb1a5c20041cda1fff0b4a85b741c2a09bd0bc08327412620c710bfa82dd2d2970a6d063683334159a5328b0a5c242c3dd63ebebf25db92c498617deb725c39b415d616eb0439829cc3f560e6b0b8d826d42fbe24591e37822749341424ba22582cfaf8970a251d7498e2c167d4c4b857c8d21c70fe0925103e5112e3e9e1ff922c598e2c974a16bf05c685f7c9cca3b7710b887bac12e61ff332c582094138a17c52046828bc16460aa9201e87f8ac7170a2518e89a694133616bf043982e3417e6658b9e3e94f628b170ab528c59ea14d34a0b8d0b5f5c62e3df244f2a8c5dba2cdeba44f30b5f960d416fd6e8b847c85f143df20b7f05919ea14171a16bf0bef9399476ee490d156c828bc15d616eb0f7582aa4150a08730539825cc807a365d0fd585c2c87320db90f5a8228c186272211eb29f0329e170d2b225285caaae17080107369242c174a17a50fd282f9c3fae1f6f052f8cd441b2a0d2b0f95821cc1ae6099b04058c744623a0ab515c898b6292170c0105b89d9cc1a8217d10fe88255c13ae0ab734f9823e4104a0a2504e285f1415f21ef90bab831dc2f662f712ef99a02c1c6e5f8d059182aa4150a0db90f7d9237413f5680b87368ae84146e3b7705b29788c49857ff38400835c41cda0c1512688337417aa27810696822843fe20e3106385cfce14da0c6d04969e08a87e70e7310808cefabbe755f315d08215416ca0a36aaf9c38dc146e3b771cfb8ab64fce569f3bf119bd741c6e0937277990e8c7cda207d261c828da9de70b3d2279831dc2f6672f30492881f4690e6e730bab5cbce70fe175734b9821cc146e0bf3069582bac9cca0e712c79825c289e716b3103e93662b1e708011dbb9366418ee1ff925b985e043d6209b10b5082b5c126e0d9506b182e341aca17e3119f8df2296e7080107368370415820d950b6e87fb4533a089d0fe29a694c2b20937046b82e34bce5697386f58266c9b3231d1063b93194fce76e73049b579ce15525ed8b739c5ecc5ee24034bb39c35c4102658d30602828141c0a16e7047b823bc183e0cf10b788344c3e266873051282494b78a084f1d1f8a09c167a7b6cb439dc1cc15f257e4b839d5ecc2ddd50738400839b410aa1f950672823942f0209150ff655ece8d6609ef0fff9cf4c193e17b32a3a95f94a96671b51a4385af4167a0deb0bf58a51c10e609730fec85bcc17e60aeb050d82aac3e5e09710bfc831b43ffa7b2d05f7834c4185a0b5530ca51ace10020b65126182bac3dd6087304b987ecc3fe6172b0738825c41b2a093113b6552ceafca0e6d28198801cf6da0873041c87f641b160cab0fd5837ac179e1f2f1cfb831b4498609ef0f5a964cc12da1765042a87cac1ae6080b0738825c42ff25a332d52830347efe080d04d8835a472495933873687ffc3fda20ad059587cac14e60d7304d58386c10161ffd0738825c42ff244332d19c2fbcf65a3ae1066382b1c2d8e0e5b06ad85d6c3ff609a70bd3834ec154e6924a219c2004181a0c2d1fbf82d543eca2acea819c7ecc18e60b7318ed821cc14e61773069582bac19d6081b042a831b42eca31370b965cf4eb78a084f0f5e9e74c3f660c732e698c76c10e60a730575833accb8179d387368801c6e8e087306f587c6c73ee0c6d126190b4c12da23590f95835cc1016169b07388338c15c60c0d05ce87e8c17720be8a169c39b450ca1fecae69c39b43f660b73043985dcc1a56081b11ac8b21ab1a70e6d040992e4c11661ea50bd98f804114e0aa7072d85d6c1b760b5b0b639d54cb2a60ded0fbe833f4152e095f057f87f7c5586435528ca91e4c119d75538f7c8b5f43dbe0c5732cc92f72b2a73e6d103e9914c1bee0e6d040993194a8a6251d100387fcc10160c0b0439825cc1ae617730f8d87bac3e561e9b063687e54127e0ce33e5482f7410661fa2aa29d3664127d6453ab9a9065410020e6d0be487f241cce1ef70fb68363cf72620c5042a82fa416ca0a7721aa91e4ecb32253cbdc9c2cf43d7a4bdd053b52e4e10020e6d2a919d84cd32617c90fe48399c3dee0d0f06c787be4b3261ebd30725664ea8260df6b4c9c39b410264693054b8257c1ada0913057f85acc3df23e6d2ff187af4fac94693b6899524c3df24195049f52a4e1cda096d044e83274153a24d10bd18235411a60dd53f8a5524efc4667130b5982f143f8a092518e88c96c3dbe0c57055f8e1fc1336) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9706db82a34100248c70bb0825842f0244c78fd9828fc10e60a6b1e375231e147e3c6f22e0829ac1cd60a250439829cc3f660a0b0bf98cda2ce8f080106b885a34ef0e724735439e11cba8e1fa7055b9d91cb10d5d478400835c4928e0a81074085f841822089706b382384a7894947a7239c51e1cda081304f687a4c1c3e08cf04709548a9c8f6c1b3b23d5e14a90e08010bb08258411c20a77052785e02e48f0801060082dc414820be107048219c1cce16e705f382a5ce70e72fabc23c2004a70e1fa704ab8275c3fae0ab72a4394534b10d5f8786b8837c415ce7024bbc3c2004162e0b37050787fbc3f3e1fbf244d9ce1ea90e514ca9c3c20041cda7a8730c3827b41bda0897264d85d8412c217810fd987f7c10e608cd05b287aac48516187bf4382b9cb7897e87b74382014b7896e8784009521cb78a0cf706779453491357a878400835c4d50f09d105e887bc4116e6287861b90a1e119a0b652870825d463a228a105355521e1ce6337721f95121ec2964ac938155621e131a733ab443c7ffc1a720e3905675421e13c25b06b043c304c18aa0d070b8387c1c9e0f0e5b0bad87d6c114e0c270f938d26ab60f6359068382c1c2e0e1f0704438396c1ab6175b0fad8336c147609bb06fd8249c114e0c3b04fd8301c184e1f27043d8290c6cc20e1906099081c1ca6093305998ebc42fc60de30bc6822e4197217791ea487ec2840f0b7106098364c130a0e2321cc87f8c2f1a1f8d05b1829e412f26f991f2d83692a00f16e933fd5801e164654fb05938356c13f617c70b5c82614120567fb857c9b7ea8ff71fff064785ecc171d6bfb854698fec737d73fb8fff834e43efd63fb8f9a822d4c7917dfb861c8b4c4a5f56dfb84c69e7629bf734dd07215d7ee16e208a7065385a9c3d4e0e5b06ad87d6c19b60d7b068382e1c130e173b062c8bcc42eaa0a910ba89a5641a117afb859a98aeab5f74afb055a90a6295f71f35397dc2634ece552fb995685b4415a20c0105b883244152233810ba0553ee164617f90ff1513ee10260a6d14b0831b2d1f74299066796562e1f70801073682f143f8a31d116788c42413360b9b0bcd821cc12e60d730545834ac2fd657c91a4387fa42fd2602905d6995ec17821f291def82e52caf70801073685e0419521ea10bce82e52e2f708a705538396c2eb61fc70b638eb8450354e7b86b88226c3d3608730bb987ecc14160c0b073882ac4edb21ff0b13dc34ac2e56087304b987bace7754c7b87368eddc9cca39f70536831b451720873069589bdae0f70801073682e942f4a1fa505f387f5c13ee0cef0bcf87e7c14be0e5f0faf8237c2eda53bab9ddc7cd4b53553bbbadd85b7cb5764dbb04be9b6ee1a7242baa6ddc34e4e57575bb8b59834e4f5760b3d38dd82cd42d3e20c504ca5c6eee5763701066385b1c138e0e5b0bad8336c1bb60d3b046d8b4c4f2357abba55d96aee166a16b5254d52aee857672bbb99d822d4df6962bb8f9a90a62857768d9236c5f2ee1cda08130fd9839cc16e6087304b985dcc11360b9b040d8811c15c60ce305e18370cbb317f3b85e187fb2be770d8d054f5bcee1b1a0b7ea79dd41cc50fe0deb0bc08a1dc10e6178b061582bac5aed733b8fff92a6c13fe099704db8223c191e0d1f058f82d7c2ebe087f063f85dfc3efe43eb06ff978ec17b20e391c3f82b3abc771fff331d82b3c15f25f05061f598ee3ffe16e90ffc9df6c167a0e7d0fde91f2c2e3a1f3f066385b1c1cb6175b069382a9ccc32522b0fff9c0ac137e0b8d059182f8c1ac6096f067c8f9b440fa4c39061f5df6e87b66619045382a9c527a0e5b0bad836ec16b616c714029d66a87b70c130fff9266c144a0cf904b79636c14b6095b05ad8236c1cb60d5b0bad8336c1b761ffb04a38349c17f60d3b05538271c655a6cdb2c918378c1a460e230b8e8394c3ed208c5050c9148c18316cdb860982c8cf74a0de3060c8298c12f22440ac6dc30043ffe2805252d826fca94a4f0b30a59c0ac12e60e730435825ac2fd60c1b232d87cfc3d6a4ba50591830fc921a2ad9049782bac15520a8504398d974807a0e191c9e836e4f81a0de306dd839e42e621f65053c8396c2e820d95056d829442fca0c60a32dda52cdb360aeb1dcc9032a94b708010fff827d49d360b8d0f9f994f48f962ba121f99b66ce7e60aeb0b7587bac10e60a7304b98282c19560dab0fd5839ac2e3609b535cd85e04182a7ff306ca82d941aa96b9b87368204c19ca093105ba825d4193a0b530be15b66e3ffe559b061f5d66e71d60a18aacdc39b476ee0b65122c83654113a420ca4cdc7ffcfc466f5d0f9f826fc171a22e1140293a6e72d275250f93900f43eb638eb254256a6e1416099b119b52a6e1a72621b3c4d9526c9936489b072f8237cd8354c9b8bbe823fcd835549b84028287c3e3e5a6abc4dc5bdc3e1e098f2d355226e81360cf7058785a3cda55409b860990faccc36591b360d8247411860cc30bc987e4c3f2e1fb70bff85ecc1afa1ff906f18349c2e4e0e5b0bad8296c1c760bdb14029e46e156a3d5aac8dc304c1c3a16fd0f7e8214c18a616970b5b85bfc2f660d7d042182ad4cd31661ba50d9b06c199e0af92f82820fa94371ecf057c97c141c7d621b87078207c2f7e0e7f36955b06e16e20c132d3582424100a0905068282c142e0a1ee706eb833dc2dee0cef05778207c1c3e43eb054f937ac1afa3ae1062782b1c70fe0d5b0fec87dec8a3208aea1f5c5acc3df2718b3f11990aa9bd717630bd99a7ac11f21ff9062797c143ddd69ebb275837bcddd652eb25758313c15f24c4b39755bbae17e61ff30439825cc1416099b0f758c7445d7e5e4ca575d4bac99d572eb9f3689472a5d70a2534d2825c42fde0c3105c69376299d70b231c9e82aa4f59964eb84009f88cca7a47cb0512833e415f22ba121f987ebc189e6e6b26b58358c2fde614b34a5825cc15d6096b060d821ccc6960d95067285e04f81a09b10fda831c29ad70801073685de411620c71049885e043dde3b7705b2836542dba) (ReplayFast.packedGroup 6 0x4e65061f557de3ffe08b5061f517de180217b32b3b82e9414ca0e6506f385f5c106e1ef7047782bbc10be0c5f04af8357c19be0adf042083104143a6177069c82ad499ed42f7872d87d6c114e1f272055533dea6ee0e4f06be87fe4a1ee60872c4382634e44e4e650f4f543de111a5f7728439c89c92155f778fd9839cca90e087304b98267c15d6090b05cd82e3463a22ebf05cf54ddeb2ee17f921139821c3f1a797704468267c173e5487329e9aedaf2ef178d3043565de12fa08e1397d525de9cca75593d0b545de10725006b0bbc2cd4152a1f35045a834e4131a69c72cac559de18265bb70b7e87bf410a60c53064b85a5c196e16b7067f961dc12fa0d7d06679089c166a1f35045a82634d38d5877b9fd8210c3f8e0e27072d8336c14b60e3b0fed9e46c14c2280516988333cb10e098d3c7356ede152a69b6b5dbc2be46ae2275ab9dbc38c414e153b7840087c8410e20bf50bc08330412e94db7840087eb4586216b106a4829c42e427aa4b4dbdf05c131a56b6b8dbc331c2d8e09c7072d85d6c19b60ddb069d8236cf23556b7a9ab92b5c14c20d390609992dc11860cc30bc987e4c3f2e1fb70f6787fe487320d2737f385c9ac96f48b70f688219c3dae0b373f72522defa6e4637062682c5c3e2e1f37050787fbc3f3e1fbf04bf82cfc3e9e46273913839cc156a09732c1582e6c8f8e16bebe9bc201415ce1ee706eb833dc19de081f070f8227c1bde0c4f06be87fe4b6ae7227073982ad412e67a8505cd82e3463a2614b0bf7518dea06e0d7d1d708bdc42d9e0d6705278213c119e0b670ba7829dc198e16c704e38396c2eb60cdb06ed834ec11b660a534eb540defbae57d73deb87e9c3fae173738eb822d4146d57d78ba79b75c166a7a26bdebdaf5c17c25bc4b5ebd6f142dce0be70b8b95b5c116a0816beebc5e5c2f6e7f4cb6ebd6b5ccbae0be10fd39d792cbaf71d704278233c14ee69d7b91393994129d71d7a0eb85b9c13ae5bc4a0ebd5b5cb78a0957055b9c89c9cca0a36ab6bc399c152e722727328205ab5af0be70feb9eb9295af6cd70f688219c3dae0b373e6bc2edcb1ae0b56b66bda35c128617970bdb9935e113e097f0b679635e12725bc4b46bddd5c17c21fa7057382c5c172e0d670ffc824e4f0ca5f86bbabc34e48eae46272c4351d5ed6ae58872dabc22d43ddd6b57ac4392d5e166a08b52cac54d5e1cda08130b749455c3dda09ed0b498225c116e0ab7070f87efc11fe0d3938a382384ef2d515786b89295c2fe20805067385b5c13ae1f6f0ff785c7c3e3e5785069c9de5cae154a57aa2b82c5c166e0a0f0fcf825fc11c25e27055a9c29cb10d5457840091e5c17020c6707338295c12ae0cf7060782a3c2d1e17f70470834e49eba7797a57d82cd4116a68faa3cbda29ce72e0ae70f6b8227c844d7397b90b834e4156a08e10400835c4c92e0d8104e88219c1b6e0bb7057c9518412e20925041c87f6417e61ff3040587d5c19ae087304b9835cc1bd61eeb0f958d21c18da1f95041685f94e2f6098306a8824d445920d871d708b18477016497b84b82f8417ce17170bcb9e85c102d709787368204ccc2e761705f68324c1b2e0b6d045f82be4ca2e0925041c87f647cda0d2f06d78260c1aa27f2d059e8eb844a3a22c9040585f94fd816517840098284167a7b6d0fd9821cc17e60a8b0bc5825c43fd2452d04e085c6419517617ac4385fe4be19661784a182e5cb10d7a17aeac8eddc124a3487263d5c85e3da21fa70bdb9089a842f08b533135f05e182643e704a185e4c3f260b970fcb82edc2d1e1f1f046f839fc11fe0a8d23f397f9c116a0e3eaff3d521ce44d6fe7872d85d6c14b60e3b05ed9e46a8fcf4be70f67824e4f0ca5886a5f3d789ccd4e0ab5214c9621a87cf4e27059e835f475c20cc70b638271c1cb6175b066d8376c1a7608db35738201419ce16e70b6b8275c3fde171f042782a34f5ce78e72c435eb9e14c20d393c8d5ab9e1cda0813307382fb42fda0d430ba18365c1b6e16cf05469139c898e7558a273da39cf1cf0b35045a98aead1cf0a3f2473c2d9478de3721042a5839e96ce0c4d058b82cdc141e1f9f0fdf87d3c151a08e12cd382894124a70faa5b3c20041ae24d6704e882f4413e208b7054698a1a9acf080106b89599c17c217e1060882fc43f4e0ae7044b82a341a726e273b3382cd4116a1f35347d5d99ea04e1fe6ab33db19c152e0ab7070f82a341a726e270fef82334116a0b6512148819c10a96c67b95382f64124a0825303385d3c151a7c27059a822d43e6a08e12b635819e10020e6d054694e9c2f4a1fa505f387f5c19de0a4f3c8d829842f2a7465313d9229aa74f7aa70470820041cda59a70be487f2417d2084b04b987bac49860df6acd3d789ccd4e0ab5214c9521cf78e507306f585fac10e6097305758242c4b7d66a7845a82d94a44d7aa7862782d9c2eae0a772a535ca9e894e0a4f062782d9c2eae174f053b82a341a7254a7b7139e1948f9544a78b469429cf84e68a78f9a9229e166a70a7845a9a71aa14f0d390400839b4da4e45270be487f241cce0957067b9b89c1bd2178b0425821cc12e60a0b04cd87bac63a20af935fd5b49e17ce1fd706779e46c14c2707aa293c238410025d592f1382ad4ad8e54873de38b9fc890e4f3aaf13c7cd4536d6e2785309e46a9c4f0d3935e35d89ebe0a0b353313c7cd4d38d4627845a85f7af44f0c4f05b393b1ad44f54872513d621ce44f514d04005489ef78e3b7719c35089e11c25886be13c34dc181e179f053f88c9c2e9e0aeb0f75821cc12e61fb306f585cacbb8d5027846682d9419aa1eab04d5821cc14e6099b0b758c744498547c798e89852af78f0d2b1ba48ae82d78f75c7068b834dc14fe0a8d26e39e594d8355dc79d139d564a0e54dc7845a82f7aeb8f46c7059a85a34116a1f350bef9271ad38f08e1214c5271ec38e16e90f7796562c38f08172b6382984ed8e08e12763c5d5cc5b176c784708313aad8f429906279a3ea8d8f0e6d040999d1c17da17ed06a185d0c1526)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69cf15418bc0aacbf45f7063b5997eb4be491f045a87f9ab4bf1fff312f8223cafed725fa24f9a71cb03d625fa3cf98dbc98be745f058e9eaba98bf0d1d30a75d17ed0be45f72de28273c152a7acf049f5a17e171e1ff7354791fec3ff20d7d2a479e63c3f1a750f25138a3f4c295679f867c9f3ba8f3f4d9f05e487bdc2d1e4b9f8f6a82ad4eade5b99053b823848a3e08b52b635367ed33e6a8f055a9e67cc39e5958bccfc22d4cadd599fa61787a7ad33f0ab528cf954bc3d3d519fbf4f96e64b59e0e3ebf4fc2fdc116a5f1eb74fc7bbc17ee1fff354f8317c1abe175f25ab9e07ad53f08170fff9f27c199e1f4f384f82b3af93f1fff061f82dc4c93e0a090b5b9c27ac93f083f3c4f5127e3e6a781ebc4fc304c913e1793384f5227e2fbe5bc4b84fde194f03d509fbc8f9bc7c179209f72f8fd95bc17ed6f1fb38f82e943dee656f0f4f59c7ebc3e731f0f688255c3fae17373c0f5cc7ea23e631ea98fd587c189d631fa19283134166e0a0f0fcf9f07c3e9e0a953d6785f7a8a3f08e1254d5e47e10020e81248f5a47ed39e7f3aa48fc200415027e1ea88fc33dc19de0e1f290f5f87ecade1fe6af0fc399c17ce0a97310f8205aac3f7c1f067b833bc1c3e089f35b785d8c2d66421ea90fc7bbcc43f0d8d32b75087ebe76781ebe0fd6f14141e1f9f0fdf825fce05e16b3340f9e07e3df2581f854a9407ad03f1763379d5207e14c23350b80fc23e4dbdd501fbff79289ac03f6c2f39f787f7affdf1fb3073982dcc10e609730bb982bac11360b9b040d9366497df458f05715cfbe3d920d8d2ef7834e4116a6d6eaef7d635c119d6def8fff87be419f20af931b79cdbc93de0e0f3e17821fa93df1fff3577837fc153e0b8f043b82ffc10ae16df0b7f831dc16fe17ff281782a54ef9d6aef8fff9f3bc3dfe1e970f5b82d7c805d7cef86008304c8bee0c290514824a42dee090f0f878263c3eee0e77049c835f418320dbb05dd8396c1ab60dfb0453827ecb6de0e53046293492b6df098520545adbe8bee0a9ea5b7d17dc10ed736f8fff9a6baa6df45f70b6f58dbe3ffe0bc90447917dc1b1d6d6f854a82384d835756fa4e78b644db75656f86b887ffc152a7a6f05f0837c417e21fa7053382b9c1bce0b17064b87a5c1b2e0b973d67919beb1ae0d66bd37d96bc2dd26baf2dd785be43d7a686f0b6b85c7cb0dd5c6f8fd982dcc10e6177306958226c10365e2f0671561beaf0a5886b437c204ccf5e0c9306db8aa7411361e9b043985dcc3f660c0b3aac89472cf5f584f069b928bc464d5bafb6d794ebad75f0af7070787a3cd71d53af8fff87bfc3d6e0d1f043f9213adb5f7c2f2e17917dc193e7aceb2d7c7ffcc95e51af2f579a6be15ee0d1f22fb8327aa35f0c010fff83904a29e0996af57d5abc1cae0e0f0f47960baad5f1fff2d5785d7cf55f45f70f6f56abe3ffe62af0f7f87adc10fe6fceb157d853c8bee714f28178273c18ee0b7f054f96f12c95f1fff3f9787b4410ce0e570f6b85f5c166e0cb73e6b87adafe5f772f057b8383c3d1e5acebb97c7ffcb65e1eff068f821fcb59d5b2fa29798cbc13ae08ef050f9a4bac65f552f269796b3c2f6e0cff3517534be2e6e17bf3317554be10be0cdf2d67514be2dce17170bcb96b3ad25f6a2f331796b3c100a1fef0f8f9635c109d5e2f873687a8c3fea1fed0bb282652cc5f0c4d040f839fcb45f58d70ba75a8be128664d6a517c2bac10e61fb306f59d56441717c2fa2fb835fab85f45f705ff5b0be8bee0afea617c5accb39d742f8b5a910bc14c249cea217d45dce39e0b2eac17c7b24805d682f8487831fce05f45f705bf540be8bee093904e7500be131a08b5054a9bf3e959e5886a7e7c2cd4b73177cf84c6822d4959e7672a3e7c30043ffe0b410614828a41c5209670b7b87c3c191e098f0fc082074101e0b8f23fd839dc3ff27c8eace7c3634b59d69cf9a628204a939f52cf215d5c73e8fee370136dd5873e3d924a8ea0e7c204c12160b0b04b985dccbc9e72d926c787e6c71897acf8b749593ab59f08b5316792b3e3d924e65391354b3ee36e3700b167c22d4999e2aa1263d8ca649b314ccf87368282c1216087304b9834ac1ce617eb11ac93664a42950cf873687af4d69e087306958226c10aa099505719d5643ec23cd905e19a292d69f0e6d0fd987eac11d60deb3aac8df4473ee48e7042a85eb449860bc33c2885cb41c4a1fed040a8b36ae29f45f70b7f5453e8bee0c56b0a7d17dc2ffd414f851282494dc9d5e4f8bf59763adc9f0bc50fe29a83ce1f5564fbc27822cc2d666a4f045a9ae3ad49f080106b887ffc809e08b524bb8274417a217d7059b832dc3d6e0877214391e5af09f08b52c27d413ccf1e484fb5c79013c92ed504f8fff97e3c3d6d404f8fff9963c3d2d5f8fb5c799e3c8bee658f043b925dacf1f16f92dc79ce3c92ed5b8f84708be12d71f0a67072b925dae71f080106b882744116a08e124aa5763e1536204706715363e1cda17eb3f9d9cb62cb1f45f7042b5163e89f60ce2bcc7c5d8c156a728f28c78299c8a1d518fa2878300417920c2905148395c15ee09f7070785c3c3d1e0c190f649aa3e1cee4a8f854a9283ae51f0c1306dd85eec9e0e1fbabe47d543cc91e1ff6b647c5a34191a1ff72a47d543c101d648f8f6485a349a1e097d0bc694c3c18320e770b5a9dc3c14c20b15179892764c10d770f8609945dc1aee0a8526fd8380c162a39c93afd8394aa61f0dbb0fdd8396c3eb608a70f938c8a29a1f6a273a87c22d417ed550f85c69e43c8a1f1ec922fb5e43e18020bc90614828a412520a67072b82bdc13ee0e0f0b8787a3c103a1ec93907825f41afa4a0f073b5a83e62127558a507c2be4901d720f96109503c1a720c19073b9103c164654fb054298762a81f0dbb217b87eea881f0af9240785ad4c00e0e42a407c263411c276272c435803e3ffe45f70f4b87adc111e0b5f04c695fdebbee55f73efb51fde198e16c704e38396c2eb60cdb06ed834ec11b67dfabefbc2a54b10d5df7aafb87ffce44e) (ReplayFast.packedGroup 5 0xa6018bda85a343ffe72ff065982acc2d660bc50fe282894124a0d2528d798dbc9c7e736f74008395c1aae09f707078243c2e1e0c8f0f478c42463a2099b06cd821cc14e60bf3053582bac11160d393a879053cf7fe47cef400c7ffcfdfef001361785dfbe00353ff3bff9317c96de45f73e179597cb85e536f0f6f978fc814a3ae8bbffc7ffc3dfe087f23ffd803c1bfd7bffb4d2936dc1b5a53b739db94ca2a7ff1fff22ff87bfc13fe1eb704db82c7c16be175f063f9bbfa8bff4c5f25b7917dce05e565f2e1794dbcd6de1edf237f5fbfe3ffe714f0fbf5bbfe3ffe46ff043f8c424e44e3ae8a37fd17dcf85e6e4f281793f3c139d72ff86b88204c3ffe467f0bf88201419ce16e70b6b8275c11ee0af70fb7823bc3fde0c1f050f8347c2e3e1f1f0b7887c4cccfe0d39373f96f14109e16f90b77823343d7a4a2f32b782d942f5a0e252867971bceab27e7f0439837aca0e61f2b0455835cc2ee6169b052582b8c2fd20bc33c285f9fe2f160d2b275f5b9fe166a5bc5042798f7c842d667f8f649cdba8cff0d71040987ffceb7e0c4d0526839341a2e1717069b85cdc181e0e0f040f85e7c10be0bbf0bdf821fc14fe0e7f0f649f0bc10da0aeb0b7587bac10e60a7304b987ecc1bd60e8b0ff98212c3df25a2f07368d5c4bc9e204726c7825c42fba298315325d6fe3ffe6ebf047c83094937e177f380f830fa937f7ebf30df87be415fd61bfb80f87be4127d7ebf8bb182be4cf3d6ebf8f649dafa9d7f3ec70bf45dafe10026abf04c083604116e799f061b5aafe1cda08130fff9537ce67e0bed0bf68224c1b2e17970bdb87a3c113e0cdf04bf833fc16da0ced0f7f970bc553a089b043987ecc8e7e3103069c9f07ceab216cea39fc2cd4967e16cf1ab88c40a967f09392dcc5ccfe10021fff349f82e0418ce0e6704ab833dc141e0d0f05878223cc6de0d3923cf5a4fe3ffe4a3f3b1f82d7c2efe1fff3ccf830fabc7f502f2b0f8273a9c7f0a6720275d8fe8c7e09f70b879fa7a8c7f6c2f22fb94dbcf33e093ea51fc7ffcb07e177d044b82a5c156e170f070f8257c3f7e601f0bbf590fe152a6d6f047096beab07f08010fff90f7c166a53df074082f843f4e0a6705738379c162e0c970f4b9635c1ace0d393ab787cd4f33e69c6a9efdd37c9ebd63df869c9d5ba87bf0801073687ffcc3be0ba50bd287e9413ce0be704fb833bc3f3e0e5f05af9207cb9bd61dfbe6f9fb7a83bf1fff2f6f5fb7e8dbe781eaf6fc7b9c1bae16f705778247ca63e0b1ea36fc7ffc17c21fa7053382b9c1bce0b17064b919bc3d2d7cdfa48f9657ab9bf6f5f206f87af45ec174df845a85a7aa9bf1fff068e8250c172e168f046f823fc13fe614f27af9607a81bf0b3d0f5e9e194a13d6f5f95d0826529ebf675f3daf9c89c9abd675f8f4a85cf4ff317b5f873687ecc1ce60b730439825cc2ee6089b05cd8206cd23e0ae2a6afc8a0c55060ce305718bc0c1b865c58acafdf2ec839e357111418cda417e6087306f58266c408e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16b34340ade0417c21fa7057382c5c192e81810f4b6de07d302bb810fff82a556b02fb8142c082b3bf70316e949c06ee073102eb810b74ab603d703b58104a7824e4102ecd8120ef822d5fd0193818fffa9805010216b304cb826dc163e0c7f0fbf9a21cccbdad81854aa56039b03b581041f828ddbd01b581c04085accf33d9581c04085accf33e094f42c0e02042d66725f047082cd487d5e981860987ffd4c0280810b5982e4c2f261f930fcb87edc13fe8181869c9997bfd0380810b599ba7bbd03a601404085acc3d1a5a5ee740c2e941bce17d70f7b823bc10be095f066f9667d010186818400835c43ffe1ed104e88374410ce0e570f6b85f5c166e0cb70f5b82edcb1ae0b576c40a02042d660a7105f987fcc1816087304b985dcc1bd6099b0f7587a6c408e4bef045a830dbf10380810b598bab3b1030d8d404066206189a0b17059b8283c3fde1f9f0fdf825fd010216b306c696b3c2fbd80818fff87b24e6de51af31b7938fcd05e1fff668082be576021eff0f5b82d7c10fe177f0fff98214187dbb01a62fbcc041cae09f7070785c3c3d1e4a8ef980dfbfc96de7c2f2b2f970bcd6de536f3617917dc3dbe0d393a179df3c131a643ee680c7ffdaa02de012b2f826dbaa031fff53008395c2dee09f7070785c3c3e1e0c8f0f478263c171e1ff723fd839dc1afa09390ffc9e63cd91e1f8d3a879289c9cca0bf6ef00c7ffcfdfef6010f7f821fc2efe47fefb00d17dc98be6b6f281787b7cee29) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8df75a09635c149deb41c04085be43d7a74df404085acc132a0d2b0b9587cac10e6097306b98282c13361eeb0b4d8aa8497ddcd418fffb0504100a0ce70b7385b5c13ae0af70ff78307c143e0d1f0b8f87c7c152a91410b7495e143d9258875ac09ebeb2283084f70a0c24e59d025bc4e0a0c7ffd3c821eff043f85dfda0819e418736a620574821eed0bbe8225c152e08b7055b85c3c1c3e08ff674087b24c03dba4187368204d010216b344208350c19260d9706db8384c16261ec90f7cad604553a089b064d82a6c3d3608730539825cc2ee61fb30505823ac3e361f6b0f758302ce44ef8812bcc925649cf61f350436895f42e598841e82087b256b020bdee820e02043d921ef90fffa98050102) (ReplayFast.packedGroup 2 0x101020d8d0400839b43ffe8081506082f242f921fc906338399c14ae0957047b833dc181e0a0f05878223c151e168f0f7ca0205c2820a770f5eb43041a72ce8125cf743061c4a2aa11754827a341830801073687ffd9d02cd410bd287e9413ce0be705eb87f5c13ee1f6f067785e7c3f3e0a5f072f82d7c3ebe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 113)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 65, 73, 97, 145, 152, 181, 193, 204, 207, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 102 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 204 ||| 2 ^ 207 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h52, h65, h73, h97, h145, h152, h181, h193, h204, h207, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b76 b90 b96 b102 b103 b113
