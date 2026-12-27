import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559503) (leaf 114908697043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114910844559501) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 35736342732825))) (.fork (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325255864341) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 47834057990151) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901101244610))))) (.fork (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933166964745)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323533) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 134705007206611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 122609976631447) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))) (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 136904298930391) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (leaf 70926084186217)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))))) (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4243805) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4276601) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (leaf 4407687))) (.fork (.fork (leaf 4424073) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (leaf 4489647))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (leaf 4424157))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4456937)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (leaf 1990667))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 14698315828))) (.fork (.fork (leaf 123157382692916) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2a2a3ffca75484cd074b01da40f3407a343d301ea6967c12550a8a8fff29cfa233c126e0e8e03b401df11dfc0782a59f054547ff94dbd0a500ea603aa03b981e6e07d003e883eb81f5e87d903ed01f700fba537407d3a1a00141e3b3c026614de1155e2b0d42d914de4a6f485b403eab0bb5a32286de0382838581cec3e211f1f51680f1505948a8d537602de307582d90bcd5f09c15e80b800680259e2bcd61ca41515a65285b229b521d2a985c3ffca6c48eaf03af21d800ec805c0294d875a87ff94d650eec077d477f81e0c0b800778430aab0da94c015151ffe535243f321fa40fd94b3e0a8a8fff299814d310c6452cf0ff90fff29a303fd80fca529b02df0fde82a2b4b940a8ad2d0295b01708a666d33d03c8529ba94da15150bbc8658430c830d80ffc05e002f10283e89844440a32085c00fe50fff030c03f3c1ffc0ff7694d817003f842ef90cb28fff296b94c3d0be005f1030c01998199c076103c003f3c1ffc0ff7696181e45132e0545694d81fc1166c0440050791a2c149f3b06a61a87a2a53105456984a1e780f554a5208028fff297ea10540eec077d477f81e0ca5860ece694d932b03bc43ffca5e20ff603fe01f940fcc52c3078fb4a6c1ffe4b8842200fde8200b4b9d08260eaf03b213569a5d086152656075aa967074882a2b4b911fad4b3e0a8a8bbe696ca17c80c6407fe0507943310c2a07f2665652d888885190a9670f2682a2a3ffc0884074603a501d751d7e07630507d19082a2a3ffca5868eaf03bb01e780fc607e547e783f58141f450ea5268559294a9155851e2529815a632cf40a8ad2b6295ba1fb2952d4ad2952415151f7d4a960a8a8bbe432ca15e89678a9ad436d236d80e725299431b031b80ffc33df0507d0cc8507d18682a2b4a7c1fbe07f20507d0e782a2b4a6d0ffc0a0fa33d05454507d1028888518682a2a1fe0141f468e0a8a8a0fa4f5111002ef219611ffe527a294314a1d0c300619061b01d801dff49e2a50b43320ff1468e1ffe5282693f877d87ff949f91fee8680a4f70fff293da1a029394194693cc3d3a2f2c165693843ed80fd007fe02f001788a2603fda0ffa07e6a35d0bbe432ca3ffca3e685f0030c01998199c076103c0017b00cc60ff7684014331183e50e2292e818543f8415150af40521024b2184c0c2215684362a1b191b1c8d8f436421a080d080686068701a2009980b36034881ab00d620d7f06cb8367c0d340d7e036901a540daa0d57035e8343c3b76520a03faafa597808521b436f01b981bac06f40394017750bb885cc04a7212f8a43807c54321832bd0e728e7746db036fc0db40714038c8a6b467bc10324231a1428229521e244941001080286dd038c039d8535a0caf42c1a18e00c86056a03e2a20b92e140424020526fe98835481c195c8c9e0f9d0739473b239dd1b6c06de06df81b681b9c072406eb01ca00e3229ad02ee21609206485d519f08142423aa4712177cd1a328f1a17c80eca078403ff06249a198873946db01b68a3c8857a14d6cb3c830a87f28200a12591ffe51b3420a811b008da046e025181df51dfe081e049f94331183e061503bc22cd80998077068e3a1b781c2c0e761815a6509387c064c54c707260394039f80bb8c557439ca36d81bee07090390146d9193c184a428ea14710aea0a7e139d0baf4eb48193028e43ffca3520ff603f3143310c2a054547ff83f790a432fb20802d1904209935690c2a153ba3270fff03ae03bdc1fdc87faa32105de432c23ffc0c320c3603b003bfc1f6c05e002f1144a47fb41d8097d81d6a53572a36a30c8eb7077b01e840fc607e407f781fe4a198861598df040068ba210240e920ecf079b01e740f4a07a826e883cf9a2ee078542a2a14867314170496788680a19705de68a8a17980ec407de07eb9455c0fe2868028b381e49132e05967bef394a166682cb8a2b085b202da01fd909983be52173b0bb5154c06de073b091bc7cf416f1e67c15e80d0005c0259e21330599abbfa0800d143440703a9c1d5c0ebe2866218540eb2868002e012cf1099825425dfd05de432c344590bc80619061b01df81f6c07e802f001788a260079044cb944c50af405c202cb388aa6560fdfa89483f7d0d0005c0259e2133061a0bbfa0ca206800266016580c2a043a062f2b5811b2e86cc4366a16c80d04068403430353c0d4230d01869c28ba887a1dc80fa40fa62866218549bc01f52a202857a288214409080085de42ae81578157c0abf030ad0dd8200210200c2b4332080084956873a102008d0046903ba83bbda198d0f303b32170496788680997105454290855a10d8a868002e001a0896788691021881235098140e2a1ca855d998d50e307dfcd5ca870cc6ea34295688340017009678a96687290fbf432881a000a8a88b70266143341e2e8521021d13af926828da7434101ad40b2c15f6149f0a46a1914326149e42cb0f3108b7a1870401424b21044094c0e969abb0401424b215151ffe5037433d019f00a920a9702a70154026828da7436a21b550dac8682034201a181a1c068a0348834fc0d5806b506cb81aa41b2c068506ab036380d4c5087420a8233c0948074603b481df50f0007840266142550b6405c016b04d64a83101de196668431185e055c013ac89d7476f292a40ee0876d630501426612d41850af43ce516b0216c8a0ca84cca0f706594333033381d7e0efe8cfb5079557eb476832cb41cca0e08664033281e0a33ec1dd41f4c07e48cc90400424ab418908d00469077b1419d09180596771f07664aa9848d87ff81d740ef805968b710fff282983fdc0ffa075d03be01e8c0fcc0fee07ef335dda0a885b29af530c597d904cc13e9141211d4e0eae075b83afc0ec6116b03aca170265cc2ef9a08685f0077f130783f8540f8a0808b779ac94c1643f64d6583b901dd41dec07820777a1700166ce1fa0800854547ff9404d101e08cf03b901dd41dec077c477f01e08099850240777a2cd899584ee94290876682a2a15e80ca22d60675f216c80d000a3e20ca22a980a420a3f03b323b7d0edcbca11b1237df8200a12591ffe4fdc420a8235c08d8046d02370128c0948074603b481df50f000784026613b01561a85b2034013fb01d9cc5534527837791bbe86f246db01b700dc20709072b038f80e78077045df270f86bb617d20a8a85b403bd214849fc88594083c06355e33c2ef9951a86de071f81c880e580e7622ab391385df219651ffe4fa345ef817c00ccc0cce075f81e980bd205ec07fba13309f8a07f0459b13ba5147c05c002a2a14849d841e460af42b0d42d901a00967a054567dd2148408744ee942ca315483c8b3e909dd285454316028fc0f8acfa946db01b681bcc24df1521acf4c0de28dbf0398cfa68316039780e720c2f03218caf82ca3df7824b219651ffe4f6842e2017140b8c0eb703d081f901fdc87fa026613da5561a85b2034002ed91c9c8e4f439421ca51b6c06dc036f036fc0db40720072b038f80de00dd727be13dc49ef68f1e42ca0937c9776c9ea0a4a3e5e9ee20f1e42cb0937c124e849465dd859f5689e050a0f630bbe42da03f99486ab88e02fa219040bfc168a9ad61fba0a8a8fff279113ba5147c4f5c43ce81e8d9ba20f3e6656014843c2c15159e5e84cc27a9a3ab855480759665601484747d3cc89ac8865126de216c89e9885969c11049642a2a19659e72852c029703ef80d000521051f83c590f9087c0679e8937dc14cf28c0fac8b660597385182a2a1a009e66b4384c4933c2039cc1656715c15e80a8a85219ba10fff03fe81d740fb007e6217fa15e80a8a8fff27922170de0bd2e219bab376e0b2834762775a28f89ddc4ddc426602cd89dde865126de216c89c104f1347df4e2b834001515177c865967822118485448c6e02f5017b482c48db6029081b6849be3c9a0a8acf00029083c9a715c2ef90cb298d5083c12f217bee8aa60284831b818de05ea02f6905891b6c0f9f46fb81c25e06441e266643ffc0f46cdd19dd506519d7d0b361e7d4ee4277023b3c1e6c07a69db90400420283a9c1d7f3b729db6877507d301fa40ca33a929db28efe9cbf0bbe432ca3ffc0ca24ebe461b818700c3c0cce07fba13309d80cec842188c7b00f22b45f49bf4ea503c8a293c30ec850a27538f678220016565be4165420f132da9c864e5f275ca13340e9537761ffe4ea4475383cd80fa40fa603ec23ef89b8a84cc2730a1a000b644ea645278ac550a1407ae42cb344f878b210e98f643ffc9d4007fd03aece26826613a490aba0eae03ce81fb09b8ace614340016c80b2c344f07afa142a34c42ef90cb2ce7d463701d8c0f520fd602f5017b49b8a868002d90d0e108624c6803f9339f9149e24df4812416298f60f268200339d1080c080e1a3b337150d0005b21c3f2afd8200217799cce855e055f02afc0d0005bc273483efd52cd2fb20af405969c1f4e641ee88c9ee730c15e89cc2a78f9bbf4d6542d94dc58200212551ffe080f0204024d80ed0077203ba81df10f044dc5426601a000b644e4e5c3f33c4883c133310af43d2b42188ee3d0b6807795a2221b783204f8ae08008fff02ca0d1d89c70880f03b401dc80ef884cc059b4dfaa71b213366eec3ffc9c548f3603e903e980fb08fbe26e2a2cd80b6407d4483c4d29a7142133270fc3ffc0ffa07a303f281f9885fecdc542bd0ad326e942cd87ba24e1a26e2aa7307dfc10010bbc85b22705a15740abc0abe055f83f581f7e8680151fa293c1e2e843a68e706802703a1f8120f133e29bfc4e04193d46fb879325bfd79fc10780366a46ba312537f19bf61fca8df6843a81390400424aa151508100468023481dd40f040eef66ada1a002dfebd1602d90ee3d0d98843a0246a1a107cc28a96035691539149c06380b95876e83e94c6e82bd017025f641e7a2f2c41e260a43ffc0efa07d8078fa293c0b870e420a8a852115a64bec82d94bec82bd3ce585df21a000b804dc642f9062491e4ccb3c439ca4090eec5331663743ffc9b64857a26da136fd561a1df61ffe4dbc5586877c87ff91794561a0ff703fe81f600fcc0fee85ff0fff1586875d87ff9368d0e8c074a075383ab81d6e075d475f81d8c0eb2b4764340017000b2932e60802849647ff935d08bca4d6466ca210540948077d43c0017009678aada02200ece87ff9363d0fcc87e903f64cc5832ca3ffc9b0e866607fba170055b4059598c7065947ff935e90cc807fd4340017009678aae307932293c3bb0c43631254d6b26370ab8c1ffe4d6945278f1f87ff8233c0ee40ef603be23bf80f040eef42e03ccf87ff931b87f743ffc97d8cbee02e00f1fa359479287ff83f790fc007f003f701de00fe535720ec3356a0b791dde5ac03bbe08028fff02090104c08840e8e03aa01d790ec0076403b29352d0b642b0d05bb875a82a2a283c9a82859402cb01d699648cc1742a2a148620e4151520f04cb6432881a009a74912b7c3507484527815152c664d2f42a704d051b4e8682069f81ad62dc5026d0a8a854a051f81d410c8714829a4884cc0b198f86c70a83c5a0a8ac67d0340063543a204d1c48958148593bc13307bee288a02a2a17791ffe428b667da2a982ba095e342a681528147e1552184aa1e250f108d97434101b280b3c064302dc313783c2286de217e243390c8c05f505e7a13848e3458cc7c9831cb8c17040142a2a2ef90ac0056102b101d601ddc0fa603f201fb017ac05ee234581a00099818d50b1992e940f188a4f2104a14280a120f5f43dcb16752aa40a3f03e521f0599a284611e9e01f890ada16104c80a191a0edc78450c86047a036f038fc2d2d33110eb00775077701fa40fd807e045bbc6b2a65b2233c1d1c0772077b03bf80f040eef45bb81a00166c04cc70fd0a4f21658edf824b33124992884a3025201e000f080778665503b390b820440967904cc059b017000a8acb3c4218814847c9831cb03b6a57941dae868022ab058100ee08a7e02ae214d41dbc96951e7f30bc82a2a2ef90cb28680263ea30dc0c38061e0333033380ec207f042e01318d09980b36263f92f6d0a1207bc4290cc5282a2a1486628c12590a8acc71425301d940eb4cc5942e012cf1086205211478c42ba636a1fe80fdc85c08f2505bc25c091c15971487f254d6a1b691b6c073919f01892a5c0931710f228997022002cd8967b2df68e0acb3c42200f26824b212980ec2076503a42170408812cce3b76f932086229ad436ea1b787c9831cb03de25795349c15150cf40a9702a704d051b4e86d5436b21a080d0c0d0e069f835381b2e0d8e035301259984684a403c001e100ef085c0259e210c4099845561f260275d13acb0bc03b6a1dc18c14292f076f229f861923b5e983c075a260b216c855c84f9a092c85c0260b212980ec20765259e2a3c621652e0497071a2e0a8a8fff07fb81ff40ebc077c03be81e900fb007e607f712fad0a9c134146d3a1b550d040686069f81ad41b1c4bf365fa215e897ec843115722c2f00b6424a987254b8842d92ae487ffcbef87ff83c7d149e4bee22dc0fde82bd0170c88592cf21ffe42ff42bd12f790a8acbdf4218814845698442b42d90ae90318416fa5c9c3c7d16fc0440972705454340040c90dbc05210edd81b7464f831cb03de23d9d2d8686e946db01c040f9c8a7e0281a26fdef7412590cb2cbb542e2017140ff44792434002ed90e5086de0b198c9dd0a8a8521051f83c790f8690221f2f0bbe432cb2e290af4065113be32e699748068020ca218d818dc06621c3703c992256153b62a90496432ca14b00a5c0fbe03400f3980fac85b41c180f1682a2b2e310d002b150b1983c590a42c5521ffe0ff703fe81f601fdc42ff42bd4b889a1c01a02173d1e4996781fca1ffe0ff703fe83fb896663f7a0ff007fa8f250fff03ec23edc1f7d28c60f22aa7a144f22ad80a12050a03de23d9d0c48238b02a2a5b7c612a9552181e0365d0d9886cd434101a100d0c06a40354035d81b4e0d4f035d01a8496948a8e02a5028fc0f8a87ce481121b780dd00dd60394017710800cb4f027b2273c09aa10410a01040042240113008c69105797f3e4c639f12d0c932807c543e731d10811410010a8a8548054b013d909d0bf260a4a1f3a0cb28fff2599a19940eca078403fea2cd80998d0e21ffe49cf2595214a00ea80ee607d7a1a005e6b2c5a1ffe4b2443b201e0c0fbc46c40ff905de432c23ffc96008619030d01d801dfe0fb607fb21a0078100595258a915c552fc2abc207286de036e81c600e5847825561a76f01bae856c02c1a36fc0ac6072902eea1771171c05d0058b240a02c8c15151ffe4a8f433d019f00a920a9702a702a7c26828da7436a21b550dac8682034201a181a1c068a069f835380d5806b906cb81aa41b2c068506ab036380d4c4add475381d541dce4a310fb14a95655612b1095ac8e96026609e3d2a7c1330959415681ef692b411d1d28ca08028496631c2223851e247a5119d040042ef21578157e0eaf02caa972846781d180ed207760266055a09572852505270293c617c3b3a93a8960416d8876ec0eda89d744eb2c2f00ee0c60a076f229f82d163b5e0ab40aaf254e12a85119e074603bb127512ad02db10284876d8200a125970fc888e0447c9e0820021779099c099f13e9218b413ce58c61ffe075d03af01df00efa07a393cf4a2708884a89832ca1ca01cfc2f4021a30401424b32a05111c088f02528a3c48f4a11921ffe4a2e253d81df00efa07a393d10401424b32905119e04a303b481dd8102e081e049f024fc0b0804cc02a2a1a0094d28a3e0290c9d4a2ab0a97d93a8961a0b0211e940dbc06e6037401c0c0e500e7e0868a1771177c865944672119908a488b642ca8a9e83b760b970667a15080ba80cef02ae227b80a0689bf1ef72307c23d28582439ca30781b6c07140af30545651881330946eca39430a01488637e9f4a0d00278f85454a3443400a59a173d1b850d00190285cf0772079b01f4a3c943ffc0e8c0ea703aea13300d00254285cf0400424aa3ffc0a0c055a055b02abc94268443022303a9c0eba9630552fa1b7821a2862402ca82e3836ea317e080284966500a128809460817040f024f8127e2a5f63d281b780dcc06e80284814280b0804522389040042a2a17791ffe49d824f5a1024099c099e04cf83a581e6c07a34ef601e150a4205950b18aac010a1207955e6bc09887ff927980ebc07d803f2c81e8200a125993be888e0447812948f4a118e080085de63c921578157c0abf03e93bff87ff83a380ee42d740ef9049647ff8128c0efa9628723d0fff02ca1272d166c1df61ffe065124e3a2cd83af43ffc93888b360fb10b3607ff83fd80ff8075d03be01e8c1f5e07e515a603ffc116e05990888123cc1e3e899624c922ad80a14050924a581ec91eecaa7a03121017426820c5f46cba1b310d9a86ce434101a100d0c0d0e069381aa01aec06c5035d01a841a6c0d660ab40c1c892de8545451fb085824b23ffc92023dcb07f3b252c4d4686de06eb039f892e2934146d3a1b591b5c8682068701a201a9c06a6034b07588129c84b40831b01740cb28fff07bb213b40a823df024af87b287ff925b00f88a9aa621a87cc824b215151ffe050d051f9257114ec1d6204a721f3109061a35637f89278b74aafe10cea7c7a1ffe49584ab430e1a488412590a8a90700b7fa75880d9c894e4687012d01acc10634298125182a8c1bd10dea86de037081cb2174c1005092ca6a3436f0375892669dbc4eb1039590e5a894e46db01b841bbc06e0024a2249d090409777ac742bf024aa12590bbc865847ff924402ad016ff6195275881b2e86cc4367225390d0406840687012d01b4e06d806b381ae81b5e0d360262b24140954066043110bd307a54adc1066b217e4567c19610d8a86c646c721a080d08068606cb81b640daa236742e8819d10c8c195a32f10fff02aa02ab8548cc3301e59239fd09288927436f01b840dba06f522aa87cc82a2aa9e80a421dbb247223ffc156e0aa702ab015685694ab5c037a21b7887181f321ffe483521c2a307c2ad08613030881b150d8c8d8e46c7a1a080d080686068701a441a9c06ac0358835fc1b2e0d9f034d035f80da40695035281b541aae06bd0897923090a142a400f650fff243b21550155c0cfe152321cf50e7c8e7e46db01b700dbc0e0e038f01c8c0e72070a038281c70913c87cc47ff922a87be21eca9140059d03218195928a484dc02b4814610b44847c173f0c9e0321865687ff81f11142e3ce843e6321e091240fe745b7a327811cc3ce90a390400424aa15150cb0bc0502ce121f90a8c4881432d0192070f0896f085b2174816ae8472333706584330218f0ba5c12550a8a85515e5f014c025e212360a8ac85d0cb1486d4374a37591b6c06de072b01cf43284a44260570545432c23ffc90a807c4552001f310f64c856436f01bd00df40e1f073f121601eec8c5f4311019810a783e980aa30a7e164d055c8ca12f041815c3ffc0f98849647ff8a9e10dbc06f4037f01c001c3e484044fb8277881300c5f43d9230f80a6a04fa481330c887ff813b41eec8a7e08e58c32108c48a5e029a811202c381eca1ffe067a09a0a369d0daa86820343034fc1b2e0d8e0ab40b6c47bdcb0bc04eba3dd9524c07cc43e229fec14fc30c8429a87b287ff91fec8fd6867a09a0a369d0daa86820343034fc0d0a0d8e0ab412031149e052505270c2f878fc3ffc54bec79c23d281b780de82b4a240003c7d5b620f764284968587ff91e810a120595202e8f7682a2a3ffc147c0521051f83c7d0f9887c463ce0265879581022552301b780de84700782d0fff1ef011f301e3e8fff15a591e708f4a47d11e100233908cc8595153d076ec86e08c1f19ec238b90e328db606df839580e7a0e771523244987ff814280a1207b263498f7687ff81230132c0a4f23ce11e81156c050a02848a97d0f648f76436f018900de80595153d0317d1b2e86cc4366a1b390d0406840343034381a4e06a806bb01b140d7406a1069b035982ad0307203e62c2148e021f120dd28dd646db01b780e7b0c0255c23c8615230f734b3fc1b690dba86e046db01b780dc20e2e039c839f80e5af06e8eee87ee63be02cd88d128e4e439421ca51b6c06de06df81b681cac071806eb813300d002a5f4ede02abc119cb3d808cd0b362344a39391b6c06da535b0496432cb1c150a58052d029701f510b2a054547ff91cd10cf4067c02a482a5c0a9c055009a0a369d0da886d5436b21a080d080686068701a441a7e0d4e06bf8365c0d52068506c701a982ad004cc059b0a39488582a5f436f0a57d1c3e055c4285014240f5c8f6f42cf0aa402dd41b780e5005dc42eea1740171cc22a0800849542a2a1060089a040a424ea7388109c0a770a010545434011c890a4204cc059b0a9e83b7628e522160a97d0dbc0e1f02ae214280f5c862411c5b1cb878b2265c149e0545459b01100562aaa5f4285014240dbc2a7a03d723dbd0e50062402ee21740705207c0451f8297c09a8040051c58f93153fa118e56e7bbf6a34591b850b280b368df72a4354d5237790de4864c0327442f826611bc12ad0c6e3434001b15147c42e74341014281b2eed3e0a8ac6eb451f02a380d00b68a8dce078d43288f3062f44133054f41dbb236ca18500d0117a20a8ac6c3636201484099846d0421891b3c8daa065103400bcae146414280a1207b043dd30e622ccd01590c281568434001b150d040d97179590a2d0a1407b04312468d82664683826611a100f1a865103400293c8518850a03d828551086224df4af6a307c0b2a2da616e330958200a2ef91ffe056002b083e980fc807e6420681f818d1646a003c62265c467a3d3a422002ad8922415150a4204cc032881a008d2e07b9428491a32145d1a308518850a07afa1890610095684362a1a081b2e059518bf05250f950545433e467d824b219650b8805c5780717551b1d0b361865aa6b50dba86de073f0400a176c15150cf40549054b8153826828da7436a21b550dac8682034201a181a1c068a069f81ab00d6a0d970354836580d0a0d5606c701a98177c8659631c217c0186e061c030f055a00b2a45b803f821330166c464c42188a6b52ae009d744eb21b750f78c60a036f01425349d18f53b762db1185e0275d13ac87bc43e721f154952460a0284829f81ece9da82d1707914527861d90a1427fb1ecf0bbe432cb18510be40c6e0637813308c480f264ab4076ec5b6230bc04eb21ef91f3ea4a904df8aba14cbc624a149e1892439ca1cf11b6c06e1036d037980de424df1a1c2a90c166c0f8e43f9255a0ea3455a08c109dbb16d88c2f013ae89d65254918282bcb16c60800b8820bbd040042ef317f1099816330ea30275d13ac9570125490a8971045796099818792151214248bea45ef42ca45e68200a2ef90ac0056102068f4e83c6416548bd4c42c12de90174af1c1ee9503655c20b28233d059b44618200a2ef91ffe041602680134409a409a6074b81da80f3807a203d223d3c1eac081f05eb82f788b9885b222e701700561a3cfe0c2a05c01e7f45ca60b0c5b782a2b16dd0b284160432881a00099810780b199026d147c0521051f90a890f0c8f2f42aa81185c14c58cdf53d16d50a4a1e660d00065122d82141809990a8a0a8ac59a079fa18548b48852103c32265c241c457103840385a052413308242850a028481e510f2c85960852855482c66aa060af5162e5660933e1e038b6e01a7e93410341018b90d48062103118f22956ce11302da304cc2090a2a980aaa050a028481e510f2c862422b8115e00f0cafff02ca9017426820c5f46cba58a57e3415150a4205950aaf90e608ad08e76436f42ed82a2a10c408800786429090e600b2a43c055212a90460f855a1195e86c546c72363d0c7006820343034380d5806b1034a81b541aae1341819515ee21a305250ee104014cce84968200a125911ae046c159c0ecea2a0a1d501dcc079a03e803e9d09982f351efb2ecf05ac085b41efb878a9ee88e7d80800854542ef31289147c054d02a7015288a5a855e055f02afc1d5e077403bb03f380fd404cc547f0545625411495119e0e8e0777a13300a42ee3e0802c4f4420881d800eb4840042a2a3ffc0a420a3f030a8ad790e9087505e7f0744020f018d50b7fa58cc1b2e86cc434101a100da2068906d79140d169c214342dc215b877d68af6785f040042ef23ad90ada161042b1815940acc047a05e7a10290c0a04e21f3609a55f8dc17790cb0c4e1430c830d81dfe05e002f10552109980d97436630b9d0d0406840285057511a9e2b781ecd054542908133079cc44d803bc1014d5b4c850a475506150200a1259317618d50838058cc898888d70236011b81d9c877a559c215b41bbe9610436e0158c1c7c169685ce85091e7f0f3dc2dfea9fd06cba1b310d040684035201aa00da20d2f0368036bc7bee0f0f5f312b6c00ada3d380b08215940acc41db48bca1158c5d415150ec8078303f8a13300a430abe0bbcc49542f301d900f0607f142660b33479cc07f65ca50b5810b690abe080085de6242a1578157c0abf075781dd00eec0fce07dfa1330547e8a4f078ba10e94e1c17790cb0c46b430c818680ec0077e077f83f7d099806151bcaa365d0d9886cd434101a100d0c0681035d01a842c6609d7586810a8962b4575288c2861520532233c1d1c2d6042660ee3d087419027cc3077803ad03bbc09984450452790a89154c04610285014240f6087ba4312101742682238b5d87078d621c1111020f03cfe0edd8d9287e3030bc03dd292a40a130a8a2ad08d8e434301b5426820f96429290a890a14050903d8302603dd444bd45e8abb63ff81b6a871c064e03260a90d1bbc86f246db01b840e790bc608620401424b23ffc877c888e0447812941d2c0eaf03af2103809400680059b1106c08801d220a8a8658432cb0fcd183e1dbc472b21cb11b6c06de0374839380e720e7e0266011950a1405dc42eea14240e9a85d0074f24cf887303c0715982b6e026820d3f434101b60791485460533019810ce206744667a1918da1d0fbd486a86de026643c9832cb0f651cac8e574396236d80db806de0717039380e720715073f032b9195eaa5e063f81765199e85a0064b015e457fc13302c3443d41815a1b7a1e4c2ef90c8205f461e4a1b783284a442464b01838352885a015ff0dd60232a14280a12059503a6a3a795520c063204c301749a0c19651ffe43b34340033f80cfa07d80667a39f90dbc06dd535b0496432cb0e49872c848c21ca214b40a5c04a114d6a10f0099806da46dba652d1b6c06dc038701bb40df8070a1349214240f90864e064f027389dec15150aa103b6872884401e2d0b3602661dcc87ff81f621c7d0be03e650e2d4d6c1b7527f30b5e0e590b661ffe06dd436f039f8548c42d70f9905950b7fa41e079fc06cd434301a84617430c507ff90dc1156e0aa702ab0ad2956b806f4436f01cb085d830bc0f890401424b23ffc0c58058402ca85bfd20f03cfe1ef72d9285d9a31cb0366226fc13aeb0bc07bb21ec90d0807cc44d381f1114fc069c029a8ad4c6190aa46467f019f40e7a873e473f239fd1b6c06dc036f01b841bfc0732038101c280e6a06dd037a90ce0129c845002312e54508b20c4f4417217d4105e26de0802862c022d0141508c4862a444f8b22cac7c37790de08db6036f01cf41c3ead361ffe431342ca041e0088009960b7faf3f80d9a868603508293c64f831cb185e03dd9678c07b243e621f1114fc1022429ac2f2a18303ffc678e0fff02200165420f0327c18e589aa01eecb3c6131887b282ac0e1850de886de036e87761e104a91952fc3ffc1fbc8651795d0bbe473b0642948d232ba3bb0c2cb436ea1550155c0ab6036f3cb285df219651cac073d54932aa03c230a4e1815b0154ca14c0ad7b9c650a0bbc8658432890a890bcc0bce06330319c0c680635032f01d880f0205e3856b302b4ed9194285df219650db486e04ca5a36d80dc2064e032601ce40e5a42c00be906594eec27d150db486dd4ca5a36d80dbc064c039c839f836f6333e0db486dd43702652d1b6c06de037081ce41cfc072d4891285803f8a2cb80c2a2d3a61570f7dc3c9415150a42043a02da01fd979cc16f1181221b780e0a0e16073b38e78200217798520428c42ae81578157c0abf03ab01dd00f3c07d007e701515141e285807dfa2cb951fc13340f34079d142c3dd1888801005177cbe1320ca215800ac2056205f383ab80eea07e802068104017ac05ee02ca9066c60eac20c4838041e0225e422542da044ac0fc498d51e8b0f3f88452c25c03dcb094d0f948496431603278847086de037401cd80e8a08b6462b029fc097c0679536707ca464f108e10dbc06f4037d0387c0e500e7e77f90495424b215150f948c9e211c21b780de806fa0394039f877ea094e5f528d88d129e05cc0b49044c90ba0049d4cc62365d14ee08ae033401a09cb4c15151c7e0722073b016c14d000655423f012247992064302d1a1f0511bc0520091b3024436f038fc0e44f42e0a8abd161e7f08cf445b4b0244218814847bdcb64a036f0f930137e30bc070b038fc0f7287ca43e0a29f80c863fce02d2a237879d2478e0f18bd3a42bd018b083a8907820f9210c4185e8e5e472fa1cc51b6c06dc06df837981c7c06f10c6a8ef9d0a8a8a3f03e0a1f296b00047a567105454316106700f7296331f26230bd147e0e5e439821cc50f8287ca46db01b781b7e073d070f81bc41cee04944493a23b88f9c10010bbc856502b302f3d081484e37e3710780b19906a10cb2c1b920b1232b91b6c073a473b21cf11bcc0704038481cf40db806de0370838f81c3e06f210c98333d0f94b58002a00663d59c41f290a8a865943260f45043260ccf439ea36d80e720caf432181f05147e3e4c0c6a8f3f9ec041515833807b95f26228fc0f8287ca4321811e8320285a543263d1484fbbdec860f90654604886de038c02bfda40c185519ec1005177cc09a42680134409a409a603a501da01e9c040c040f82f5c17bc412142ca1057c0f40c1610200217790cb28b36079faf3f820f0056d0c6a858cc0afa856502b302f3d081484e21f8da19180f32c16246db01c240e7a0a3760778aba014ec0ccf43cb219a008ac5c4e0c5905260c2a0b361e7f0b36209e21750192e414703cca18b081de85400384a1c291c2c8db6036e01b780e1c0e4e039f01be80e6c07451dfe1ab3872f01ce4d9e437991bce8db6036e039380e720715039082ed90caa8b3f72c10799464f019650c58059a2098832b90caa8c7f0667a516839ec19650e72873a473b236d80db806de038481cf40e260e3e14d9a1475199e8ad702d62193981221b780dba06f00384038580e2c0730039c039d88168848c208383cfd0cb2862c030a830bc60ea8cae4657a16d00f40a42f439ead041c44c12590a8a8521207924d051b4e86d5434101a181a7e068506c7055a05b62079643cca29f881e28a36425e825dd537d02e6078429f8a0bc1656073c19300a8028de0a8a8a960897a130c484e15682aed06596062a307c2ad08cae4657a1b151b1c8d8f431c01a080d0c0d0e035601ac40d2a0d570897903280f2c9782121721cf555828db6053f039380ca0bd020bbb0545432183cbd2e6a85467d312ece083c01e596c9431cb1e7f0c2f00f288f2f43cca14d414fc58263b768d0f434401b202ad0c06e0f0cc0ab4220076a02f1e0927424a261207b66bf821e7e86150907016588148409c48529633824b21515147e07994797ac0e8129c88ee607110781f5634569f8e81656029c12550a8a865843120317d1b2e86cc436721a080d080d0e069381a640d680d7606d381b601a5e0d4f06b381ae81b5e0d66203a2151814cc0532033021275174c21500457025d9164e88fe047f85748200212550a8a85de432c2154514ee053c1857a12750cc085f6022681724203284ae585b858e82a2a1540152c04c317672909cab44369d0daa868203430365c1b1c15683b3931f260eb0bbe580a8659845b8a1600eb20eef07ef900d109183c8607ff81678808a8c1f183aad2182dd4de44806cbce602cd0d84452f00927424a2f73c08f233cb46db01ce4195eaa5e3dc918cc4af6a4df82a2a1e350a423f9b4218900750e7a8db6039c900a5183efd8220f03f1803dd2d92879fc09d7585e0e6151f2c87c2453f014d55ae5000c0f74c019083c3e4c832c219652ad0bff54362a36390dbc0682034301bf80e00302446cb81b5413bc08bf09a08317d187c062403110f7d03d84ffcd2ad086c546c721a080d0c0d97036a84d047fea86de03a10c09170deed3e0e580e767f3910781fe184d04639607b05ff3a1b781c3e07421812299c07460ff521cec3fd6445f85a5479fc09d75fea2c2f0134e0e1e43e121b700a6a064306ff827d92136433a7f9c3cfe031821b350d0c06a1185e0f30c7cb412590e1c87114b6d236d80dc20de60395017750bb885cc3c110bbe432ca369d0daa8682034303e591a7e0d9706c7029f813ae89d653fd8c2300f6087c2429a815710e1c8e1e470fa1c451b6c06dc036f01b841bcc0e37071f039d87e98872a1fce816740c8610ce5f8f86559e732aac860fa4499fa52307c2ad086c54363236390d908682034201a180d10069106a70365c0db20695035281b541a1e112f09a0876ec7ecabf7102a2a19610cb28c5f461f018900c4407b04330219c40a780ccf5179231fc172e094f0657a61dde00c15150cb0873d4bc7a36d879cc073903f6a32b918be864603113c0d83dd213b47eb686de073b032b9195e8c7f0320851487cb412550de806fa037f01c0c1c3e073616e2a12d00a8218a5024eaf3c00ab8bdf02cc1072c073b244985df2196560ea907818f9276ec2682be4c06d3a1b551f2c87ba434101a1814fc0d3f06cb8363813ae89d653fd8c2300f6087c2429a815713062ab5c0387238791c3ebce606db01b700dbc0e37071f039d80c86059d032aa4339195e864c02ff219482bd01659f8bc18217ba8aafe1b2d3e4b5d9b059e1efb8fa5c7e088ebe03bf01e410c2a307542da01fd108743ce60b788c0910dbc0705070b039d9c874e7d87d8807661f7fa1855325418547d94078e4200212550a8a85de432c241e031aa056d02beafb610dbc10701e7f015940acc0bcf4205213887bdc854e054701528147e29fd1e7b818c142723bef033021b31093a86220342017240da00daf2153040042a2a177979fc056502b302f3d081486050271064297bdc864602a73dd49e730c0910dbc0705070b039d9f19c1001092a8545421d0fac508d0046902350100c0808092f024c818540a42307559c82154026829ddb091b061502a2a14847a56907809a0a369d0d040d3f035a827597430275e0a8a85de467b033dc2682b0b506d3a1b510d04068406cb835dc77e4a2a20a608bca0862fa56554aaaea116e39f61f2eafa310f208615183aa16d077ca1fd20800840142a2a17790c2a30755f3081d9820f03cfe0c6a8f989169c056d02bea158c0aca056605e7a10290c0a042402710ab9d107e3e6c1ef721538147e3dd443c421918bfc42ef90e72873a46db01b701c6e0e56071f016747bea17d277ca1e3a0a8a85b41df281de5d104c0910dbc06dd0382838580e380e3f0396039d87c28be191f1881d980c2a3e3302ce8f9143c74c9f126828da7436aa1a080d0c0d3f5dff18d5083c015b42c2084004200a1779177cbcfe02b281598179e840a4302810900be8882e441fb5db921aaf8843c4c16d00c2a0545483c0f8ac0ef2f86a0800849542a2af86d08d0046902350100c08080499776f0bbe464f0848d59b884891efeb44182a2a1485d0f41df80f2085b4030a8e4383fa4185583ac3a981e6e07d1142c03e9d0b2c3df703c52ecf060ea85b403eaaf7d8604886de073b090d51f1e8bbe5256a3278383c8c17063f8190c2dca919f42a021af82463cc49df287d5832085a58330213e90ce25a860c488e2a0a8a85327a4f364a13ad059568ed078c42ef2f7250bc80f4e03f401ff80a8aaa1007efa1658141ef312165e3c1c4ab421b151b1c86c8434101a180d10068c034a8343d551c18210c6091610d9504004204bdc28477bd6d873fa44286ef2f085bc8c72f03b78e15e0800bdc14204813340f3a07a915080f39479f410010a8a85de5e9a8f6d10aba055e055f02afc0f3c2a1007dfa2cb9e9741655ed341005177cbda742680134409a409a6040f82f5c17bc185b4bd998078ed09da59ed221d29e96c1005177cbd72420b0134009a204d203b40207c0ca205454507819650b3c05841ebe01e817b168b3616df05e3c367297820667a5ea4bfac3cfd0c2a10780b198635479fc056d0b082158c7b0032661e5f0545451f875197a8cc9da1ffe0b4e0c8f8f5d41e7e86151a43b013859b064b968aa5fd60b0811101eb08a8403ac4f5b26f2212520b3c38161354085514d442e391b550249d70bc3e5a105c842008c5040145df215800ac2056203ba810347a74bd2603f1215b4080085de430a841e031aa3cfe0b19815f50aca056605e7a102909c43d45193b2275928ac4d060a8a854e051f85bfd0f828d974c80a1a080c8c75b6121c18fb7a6d07e0519eaf8a830a82d99809c2438c2542ef90cb285f205f3018d818dc066270dd0a0f541d0eae150839f699e1b013824aa12a40954163a089a58720cb2bcce1e8e0864c199e8c9702ea09a010e408db63685071e471f236d80db80de606efb46c8348a9674fbbc1c791c7c8e3f46db01b700dbc073d039d0a9794d9c19650b6807e253400f4080bba85a24727231fc997c1965172e05cc1c448ccf8362a36390d04068606cb81b5426825bfe1b4e86d5434101a181b2e0d8e0a9c8630824aad88d0968045a024ea25fd08e0047e091b05454290268b85a73be58200217791ffe04cd0267026781d2c076903ce81e840f4687a503d401ea5e6ac15150a90465a222004cc02cb0f3410874d93279881e160998c1d60e7a8e7f46db01b841bbcf316092c865945cb817308cdc1bd5a36416f5c2a429f82d161f0a2004b48460ff2b3b116d0400424aa3ffc11cc0470023909a1c16de849d42052174808aa25da0de80e1f073f0e1855a6cb5810b64f1f60e7a8e7e473fa36d80dbc06e106ef01b740deaf19a193c090e792f0bbe464f02438792e24df0493ae15d1bbc996e460b9f6185df21b691b6e996746db01b700bd00dde039c81c2873828926428a1c3e82a2a19610aa2853c2be5073d473f239fd1b6c06de0370837780dba06f578d50b2e0c6a841e03a202b4c1e3122adc548c873d473f239fd1b6c06de0370837780dba06f51e330f1a549be96fa1ffe0f1f4895b27782a2a3ffc782ea4df782d054547ff8f114784e0fe742da03c7d78768a3f03e621f110c86047a1e252937d0db48dbe46db036fc0e3c0739038e8e7050b3ad76e177c84944fa8ade450bfc8026169c16ff46cba1b310d040684036881a241b5e3c3a13d2327782a2a15282a76040047ff816e10ac827a410a1a9d690adc0ade031009dec0c94040a4dada1360112eeffa1ffe0fde47f3a26585ac085b41e3f19033b790ab7152fa1b780de8ad2a165ec1d2177c9dbc152307704ca5c148478fc1005092c8fff1c308249d781c12520c98064e54c7199d0f993bfd0cc10401428e228dd10bc273a0ab0e2020d62adb60d650b673b710b96690105da455b85d983a1098ad5214165551fc239c41f414f1c314125914fc055c4b490253908b4efd60898102a0baa04891ae28bb682b7073254d5615f6096804551b11a1740ec7c1779179ea75a4b068d8e9b250e86d93bc1001092a854543288ee39081008cf0234011a408d40936049b81dc80efc0781020181010125e04990777a283c0c2a30755de3239390e508db6036f01b681bcc06f0777705455ddb21cf51cfc8e7f46db01b780dc20dde036e81bd4116e2b3103b32554c0a42eebe0a8abbac436f022dc771e8521021d079287724855066a70545437a0399c0e843b8f4290810e80b6a0545445b81668772485500b7fa1b3166a6868402fa891700c400565068b01ae80d8418c50b0e9f908246ac33d4b3a1a4670a81d9a72b486de037a037bc0df406fe03800387c0e500e67073f01d080e8a3a17439ca1ce90e788db6036e01b840db407140390039581bec0e0f0389838f80de43b3a5db7218543bc4151573ec3b3b1ca50ecf00b342b31030a83efc1fbe078d4ab42283c0a4206c546c721b210d040686034401a441afe0d97034a81b541a1e112f09a0876ec769c850a152007b08200a3ffc0b3c0b6f02482a9b008fc07c25d98a325c0ba80bb65b11a16c50a8635c542170764c2bc418547d3c18543ea4d1d87646852803e903ed80fbc07d4534921419cf5412590cb28ccf54d9a2e5c14dc05d504a7211f00802a68344b3a732c08422b5e0a8a8fff05078e8b4762e0fbf03f883f7c1f4e307542cf0d2185b7c12550cb0bad24294829580fa007d903ee0ec3108742b310f150584024b215150cb2ab3103c52148475d00ccf54d9a2e5c0baa2a5a44a7230f819bc3af842fa8189873041eb608028bbe4316017d10c50860502280259d11bc08f7023e020b91efe84240dfd075bc4ebc1005177c865943308325c0ba80bb65b11a17300a862afb433ca2058105e3ad702fa218a5c5cc2ef90bd0057802d8a12247c7c10010bbcbacc42af02af8157ee4b60bbc8658583aaeab10c32061a032e0de551b2e86cc4366a1a080d0806860340835d80d8606ba0350858cc08008545559881e410a4229d304eba2c990b228429057b0c56420541515177c86595d352acc40f24843a02908e9dc75208661064b81750176cb62342e60150c752c05f44200aabed102cea567522764e177c85e802bc016c509123e7a092c8bbe432ca333d53668b9702ea8a969129c8cde1d41218040c4c30926c8b062c03142142808a0055c44b3a23dc08f809be027c2b3144ef4196574c60b96132e82ed96c8a85d4152d2ac7c199e8cde031281379849499280cb2ba605217219650ce2066174b9065945cb031fcb474196574900ccf433881750176c84005d25041e06c9409d644ebac5100b982afb44178102931aa38bd5cdf81a081b2e41fe0a8a8fff74870545432ca3ffc0cc23a4042a7014843a20d18220f00400424b21779745c094e4ba1230f86c9409d644ebac51074600bcf48d78e2f020541b1531be363a0baaa6ce0802849642a2a235c08d80ee603bb03bfc0f060778559c03b3908740521083c0d92831aa315444eb2275d2682b144737f049642a2ae7d873ea84a3077301dd81dfe078303bc2283c0c2a10780b198e8180caa8c9e0ee10c7f02a2a1965199e8671064b8e7200c860641065723b7973608a3f12168e6c8689241fe70a41d6673e6852873b505455cd62e7690fa40fb603ef09a49141e061502a2a14280a1207ae47b7a41e031aa06240aa9058cc5502854e02a5014843a20344e42870bbe432cae744199ea9b3463f8a96954bc85fc73830bbe464b81750195c86555b11a17f40a8610fe73610bbe464b898b9195c86554304817f5cd8432bd383ce6c21b4e86d4436aa1a080d080686069f834f81b1c09d744eb255bc70ea13920ba8054021fd0bbe4316017d12e2a30be0a8a87d407df81fc41fbe0a0f1ccd81e35733c8c1f06572e15d0c9a2a5349bf0fff183aad2182dcc15150cb28fff02908e604199e8c97065721955183e3075483c076ec6c9409d744eb216780c860b6f43e1235fd221cc2320f608624026b092c062f4e5f9183e3977195d10780edd8d92813ae89a71cbb01955193c3e5a092c865943360335c0cda064005db21f090baa04d404a721ec108a0e2420cb08d7603688369c0db01d8f032501981268219d208028c9702ea016b916be885f0af106dd037801c141c2c0e3f039101cb01cec1110729d049644fb2aa982314e525183e0cae464f1da7830a87f19a3b0e4690862393603ea03efc0fe20fdf07d381de060ea8fff16d30ccad20f013414edd8369d2bae16e6080085de5c95a1578157c0abf03bb01f400fa40fce03f52a3f9c058e4950f0607de021d0e23c3c9458cd0874391e083c214a00f14b88b1f1f0401424b2235c09283b3a0802849645df2e43d11ae046c0237090d56bb605f44326b8589c48b90d87db38a1824b215150cb2b8fe4294014b40a5c0fb603ef03c590a42364a04eb226fc28301f22714238fb43f534738200210050a8ab0755c75215380a42078d43c4a1e280f241078166e2122831aa1d1010bfa1439c6a21fc50f248f9e4200a196548de8c9e166e212280aa40540032aa20b918fe064308cfa333d6c8a85cc0228023dd5aac10010802b8b7566e21228105c882f1c5d841e00814b64a04eba2759210438c418e907ba9c5ea1a080d6a0d971c3aa36390d0c635e0d8a18d570eb078a58e903db95616c09a71508f9647c781e2520f0315449a0a90d5620a0da7436aa1a080d0c0d3f06c730be87c781eb164c6934146d3a1a081b2e9fee0a8a85de42f201e416f2a85210366a1a180f9a8401566e2122863a4082e47bba20bc88ac937cec2c14284fb4e22c7cf42ef90c9a0c160b5d090e59b938541fbf0496439ea39fd1b6c06e1072701bd48d0c135809aa771a54be86de55411e11436f01b740e30072c14d69e5c82a2a1b152d901b1a080085de442b813880afa8bf6179f267018bf04964340019550e72873c46db01b840de409274caa8cf2d093c6a4a0ba219d2092c84c60264094e824b2120c090a094e437a21b78d59430582d8473483978218b4897059e1c28a1855a3b412590cb2b8164294014b00a5a052e03b903cd81f6c0fb703ef01a00149e38304218818540a8aa4df436d236d81c1c070e02ae214240a140f6f43d72554855028a3f03e0211e955a415150c2a382903e0228fc20f01633704f047a03219b3b82ef2d15926828da7436aa1a080d0c07c8469f8363813ae89d64ea30c5100f808bcf42fa9f519ae08d92060fe379b430a817790ca20a4f1c05217940efc18cd6f2b05455bffa1e680f5027e15b630e001147e0f2e5b8587989b2527d2983aadea40800849542a2adf5508d0046a049b8100c125e36c61bef87fa467868cf6067b82a5c26828da743410365c1b3e063c0ea5211e818bc8494431203b592c5e1d626083054545df228fc6d9e876e476fa11e83ea2849442ff3791824aa1515177c865847ff818b02c66886f0340a1a150d040686034701ab01afe0d9706cf81b540b708b4e1bd50cf0d19ee0a9709a0a2958093004741bd603dfd08f41901432181251401286f15bc8a17f81b7e060a03988c2f8fdc818f0eae444342a2c15150bbc86584633018d4197c07810b19a1a050d040d971bce0443561b4142964dcd94c0ca20a4f10aa29aa052f0de4e0bbcaa7b0cb1059a030ab78a86ef21bc91b6c06e1072b01cf40e7891260a8a85de432c2c1d56ce8372846330319c0c680635065f01e040bc20cb71ba481fd90ada3775451f81f196e163e7a0a8ab3c3454b815406eb60927424a211f811bc047a03e32d1e90d5886ad435721a080d0806860e38a1ad80d98069802bea31790b10058a095d0dde46efa1bc91b6c06dc0370838dc1c7c073c02ce8dd290a143642423d064051f3cb5db28c51d626d55040047ff82d38684a85b846efa35fd0d8086c1436e01a080d0c0d0e070781a040d9a06a21b992b4f013ae908204d38dcbc20541ef52baa1d625c7309ae026a81f190f68847a0321814d428c412550a8a865847ff8dba50a520a5603b881260196c371245a7016e11afe86c14e8821a081a1c054e034081b140d44cc860a8a87d542b68dc11147e0f7f47c7a11e83202864c0811212516c4006de536736f6434101a380d5806b506cf815f50ac6056602b2811d00c78051019330f7f8200217790d0206c503650cc850d468688035c015f50acc05651b3b840a8200215156d8c36c4420181de50ada18d502bea158c0aca36cf19e1a33dc152e134146d3a1a081a6e0d3f03560365c1b3e09d7431e09fed99641515147e1d8e03b723b7d3f84047a032188024493c3ffc169cd21e0a8a85de47ff8da210a9c1341483c0369d0da886d5434101a100d0c0d3f035a835fc1a7c0d8e04eba27592ae005b858a201391179e8570628b049646ef2377d0de086f246db01b700dbc06e106f3038dc1cac073d03a181b940e78094e42ce876743ad0b691423c8cf2c55de16ac64a90bbe432cad76c3acc05f455212333d192c05d8290f0fff0e88041e031aa05b842b6815f5080085de4318215980aca0d97420521a080d8a06ca05e7a181409c4a002080085de432c23ffc0c32061a03bf031791b2e86cc4366a1a080d0806860340835d80d740d6e0360016e10ada059142c9215f50ba008a602b302ed908148b8e022b016352ba863ce080085de4267026780f3407a503d40185409d48d3f4c6986a19b132d8f56908400a0bbc86584633017790cb0863503e3292d83da4d8c00cb2a4df436d21b752de28db6036f022fc0dec06f4073f0d1a8667c175049be8db7436ea5bc50db806de022f01be42116d88e149e068002c23611824b21bd00e50d1ae0cb28dde46efa1bc11b6c06dc036f038dc0e7a0e3e0f08a1674199e85d8063f85a4926fa10f810ee06da46dba1b751b7c86e046db01b700dbc0dbf0370837780e24071e0727039780e7206f9037e01c080e140735073781d100de806fe073f078450e0c071d03968117808c2059d024b22ef90cb2b5d842490d76c0be88ad70e0f2d6004d0605a3522107015199e85d80657212f087f42ef90c821cf50b4b049645df218b0567088ef04a72d714176caa42552f225f8314a05d6063f8277818ae1c1e02d1217f9acbc2e5c0bb01a9f42a9097f85df219650c30061c030f03bf80f4c07da07ff017a40bd80663032881a00149e348b03faa16106afca4df436d236dd0dba8dbe46db01b700dbc0dbf06ef01c480e3c0e4e072f01ce40df807020385039bc0de80706038e81674092c862c021f021dc185e0ad70657232bd0ca08643050b8d600567088ef02d082539176c85dd453f8c0e9097c0461028209ce824b21249a3149aa052f00615024b218b020f0350145c7017306a22352046db037981cdc297344a721b786a5809274378a1bc91b7e06e1039881cf06ab48509061781ef12c660caf4850863540ada057d42d0b54e820021005432218d502b681ef121421d9642b30d539081484792cb9040042b1815984012840a431c011586a7016ff54fe8365d0d988b2742c921a080d0805d102c30369c1b5e1cdf58579cdd82a2a152426828da7436a21b590d04068406870365c0d5206a6210b062c19e5a120c08f20650024a21bc50de48dbf037081cc40e786cf20802849646ef01ce4124e8494423c81684105c86554242812080ca0894e5a3a0e6f824b21b691b6e86dd46db01b700dbc0dde039c839bc0de80927424a225390b42048330f70bb642e80d3e90db49c6b46db075b0e67463540ada349d13510d2a80afab4ed46db03778124ea6894eb60d20c6f3c1001092a849642a2a1b8c1bcc071403920a5cd15de0baf436f012d0093c1d6c0d57a12f80dcc2191052f011890f7884480850812756988855009a0a369d0da886820342034b81b2e0d77062f216455b9e0b0f02052106425741001080296ff54fe8365d0d98adcf034101a10081486a4035401aa80d5a082f020d01064105c845242182277c0a6a09bf027601f15202813fa0800840142b181598081484240417211e4092885a346ef216751b6c38de0800854542ef214240a1407bc47b3a58cc2aa4057d5540a15980aca054e020522f3d53fa04563b1f0b4e030a83ffc4ef885b846bfa634c360495b873f41b700e4a2ebe0c2a1f82177c8659461b818740fe08598558505455977a1251152ec1ce1d7c07624c8d06dc1bcf040042ef21578157c07d007e70a70c7dfc646024b446b45db412590cb2866105cb8a6cd0baa094e429c9ccd8241846b42d1c16782dc41b750dbc0b2e083c0d13c1ece850a13470c9883de4635593bc475d317c978f091f823bc2f68bf823176d04e0adc0ade1582045e50898463a1b4e86d5434101a185e021eda0de80728073f2aac824b219550e728e7646db01b781bcc072819f2094e82a2a2ef90cb28632031b031b80ec6078203d481f741fac07fe02f5017b4682407f243400d0910a0cd07a323e76160c580680081921b780e600e7655670aaf0284814280f7c87b5430a8d0501e4c852102cb2a9099e998928b19b26399ed8d038793436d81c9ccf92092c854559f1a1418156c0aaf0284814280f7c87b542908cfa05f168c1f19efa1ce50e748e76473ba36d80db806de06df837980e2806e506eb01ca00e32094e42ee217750b0684be02ea8118d67bc0b1f08a51892473b21b780e5005cc0bbb068019f028a082bb0baf82928f9f860f8ca78200a20580af246aa67b285241f3f068067a9040142c1a16090842a9fa0caa8496473b21cf1312086de037081ca00de461ea08028496436d03798f62c14903e643ffc0a123dda0b2c3bbe080084955995a11a008d4093703bf01e04080604040497812641dde868002cb0ce412aa6843a057b810e466e6191402ef2c5350cb086594302818c11b2e86ce4341034381abe06ca06d3891c50cb406680f67219180c1084e1076fa1db10a7c064c0284829f866068ccf452f2b5c845b815150cb08fff19b901d9966e6191403182365d0d9886cd436721a080d08068606870357c0d8a0da70350834d81acc244f1238a275d098a065a08a916c485279fe982a2a3ffc0b6a05b403bcacd5148b8162f076b2c33d2dfe862002b282a580d988684068b01ab40d7406c2022707ee40b1c876e45c701729149c053503340c2c0f25464080cb0b33e4302877bc32148630436f0365d0de8072803410a7f41a2e06c303628369c489e247144578196853a6763e0bbc865845e7ac4f00d8a8d8e44eba1a080d0c0d3703560365c0daa06315238a19a40cd406230b9589b7824aa196163e432ff4294814a80930049a07d3a22dd983419653a8c09d644eba55c01efe8f8f44df8269c1edc8a7e081121b780de80e7e0fe10249d1bbc8ddf46db01b700e120e0f028f21930199e847a55f93303468701b38899415151ffe0d3606b311c582ef2196165548c660633818d00c6a065e02f0832dc0fe28792583f8b4d40b2c2d6c03288c3683ac42d340200212550a8ab2be03fb2cae50ada063046cba1b310d9a86ce434101a100d0c0d0e03520357c0d380d4f035681a841adc0d6604eb2275d0afa856602c302c3808149115021501ef509da0f9e4e38a8565125c0a5e029f013d40aa289b74254051085a703ffc0b3c05b8489d06c0820021fd90ada063046cba1b350d04068606bb01a841adc059244eb215f508504d0a0bbc86585930ac9ed0c32061a02f0017882366b13c06cba1b310d9a8d9e434101a100d0c068803408345c1a4e0d76035d035b80d80068d0b198275913ae8596193e810011ffe315a03288ca040b70a14342b202b783aea6dae08009d4c02b6884e82c94470d81acbb3184ac165831aa10780b198c9880bbc96ff46cba1b350d040686034f01b140d4209d644ebac51009c88bcf456f015942bec11e80c86200909292dc60c612ecc22650fdf03c6ac1fc0ca20fff05278c94c0f74850915a2a16503a20059e0b75045208c509f702ef219611ffe08b7191a0c8d4568a850a03d82acc1267c0d3f4350a1a890d040686068701b140d9406cd0360818b90b728620031182f3d56ce066042b92b3a82ca2f08820023ffc63ec85940852842842dfea9fd0e880365d0d9886cd4367216e90b728682034201a181a1c06a4035401aa80d8a06ca06d381ab40d740daf0350834d81acc2db007cb25c2863f01d62190201ec109d82c3f436f04088206e87c244178bd300814884e2da3049642ef2bab1616c2eaa053f81500610a0bcf44a721f090bea85ea154c050a5d872b454553014280b2abb0e626831eb4edda10e81fbe0fa76037059662a9068018e4a1f641f4e85b403eaac7450b282f5c4c5d81424639607ad579a8c7510dbc0e1f0318290b41efe853502ae229f87c7c39d81f1e8a7e58e716f105970c72c0f5a962e0b7b2f5c83120b718318c165462de0fdf15388c68055321ddf522e01ec1637c972d0d43040042ef2275d13ac91af04d3817e0135e0f964205218c5495207c24270010a81b2e86cd429a81ee90d0406860284029f81a4e069208c4844bc091a88de032185188200212550bbc8bbf1814818c14388107806cba1b310d9aadb816e301a080d08068603dd21ec11a2e069e06bb01b140d940da7034e01a480d42050804eba275950aa09bf184603e59495209b743e1229f8083805350246aad7008fc301a464f0b60d0fda896f05a7a13e82ef2196162a88619030d017800bc411b3589e0365d0d9886cd44eba27590d040684034301a781aec06ba18ac2c260200420dc2c64100109c88857021405928b4a8275d13ac85de58a20aa6462960bcf4b9f06c58200217790bf00bf6026c056554e342fd82bec10010bbc8c0f0271041e031aa057d420f040a82ef234fd0d428682034301b140d9a11b3179f05de432c231980c6a065e065f017840bc60cb703f8a16d4087405b403fb21a000b2c30da18788787808008495468f8349c0d3c06a403540357c225e04ec16668c4200f7a91324366a1a180d2406a1088aa275d2104041c0246a120512dcc0de13ee117b620104720a230bbe4321814d4219c8bfe4305069d03508275d13ac89bf187c8c0f187bc100108041392136e850d07cf229f8193c16ea614f049547ff894050c4824b60318a365d0d9886cd434101a100d0c0d270361834780d2406a1089782e9d13ae892e025c01354afd457550a14113243da21b350d0c06a12673050a0aea2add07b3414943e6c1001092a84680234b077834002cd9863c14d421c8a9e25ae88aaf61871dbb185e24a98ca1a1b780dba071803961e5c8edd83df913aeb08c13ad16ff57ad8b718af2c10708d8444bd839419610cc0a9d3436a21a1036241b78cc6412550a8a865842a3029dc0a78049d54d60660824b215150de80e1f0394039f80ab89692052f025390aa284b402ea814f90ce2a6ce222a8837020f058c8318a41300c44737e092c8b97032282ed90a3085d522c704004ee405de8200255c15b602dcf16e0840a82a2a135014be04e9553696ca96dc062e82ac840090e7a8e7e473fa36d80dbc06e14efd048d4b968692834030139819304e846f05108200212550a8a85de42a402a5860bc040a422b0140109c6085705e7a2c9d096c049d4255011340b1c8bf6231d0400424aa17791ffe044c08c7226d8083c0bcf42c7212a8098a84b6025a82c9d181e14020a8a90781821a154026828da746d721a080d10068c034b29659818a5b7c8e1c12591bbc8db606f30b0dc4a7435991a1c765609060a7f146d053627790545453b89ff82002117554fa117220f058b620f0302c434101a302dbea5961a4ec05a0e580e763c2505de4607076503184b6e05154acd21c3e07280868a1771092c865954d3a43c50cf05a5e0b2a41e214fc051e42ae24350384c85894b2c19080c8090fa0802854545df222dc5ac02fab420b01344134c0768079b83d380f54081f079fa2cd85fde8a3e17ff814843c34151509180440051f81e651e5e99a00c480bfcd154c055517e3afae8ed405e3c23ae91f3317d054545078ab8c0f0c844017ee0bf980f2c8a4f551d09f717f1a14903ccc475d317c9848024b25c612dde097708cd0aa602aa82abc0a12050a03cb21e515f8c16ff49a0a369d0daa933e434101a181a7e06ac0342835597dd41354319c14020906beb61b2e86cc4366a1a080d080686034081aa80d8a06ad0350855c10800854543cca5c285f5a848317d72135014be16fb450f21380ec14573c797c249d237e28da092aaf9c449b81dd40efc07810777a2cd85f400766422025bd82a2a14840a8a8a0f563b040142a2a2ef95ae42f7242b0015840fa207e8020688cf40fc0af8a03c6214840a8a8a0f55c705955521049642200160124888e2e4717a1c610e328aaf0285036d80db806de06df837980e7a06e506eb01ca021a286f102ee2125109604dc25e4e8a3e05578bcd1166c2f3e17a38bd351f1e8545429201e29141e2db90ca1a5e3c0dbc06dd038b01c600b2a2f5a07b72b6e0318410050cb298291563817750bb8882e45cb815a823548ccf4b26817502bccbd24c3cc15150c440531350305454507aada832c232fc0a8a8a0f08d9aae90574a1e420bb88b972449054542ef21961153e2f36430c832fc149ebba25dde85251f1f054547d383f7c5e5a8a9f05278ab903c6c1515141ebcaa0a4a3e5a55b4078d42920f9682a2ab698141e2efd42188bbf81f4e0fdf178501ee90a122eef157301e3549beadbe42ca05bfd20f00d974366a1a080d0c06c503508275913aeadc6141987b09783016542dfe90a55d99134146d3a1b550d040686069f81a141b1c55c2166c77325dccaef043ec83e9d166c285854bd016540a12162e43c523db95b709fee5ddc0595534d05de432c218641fbe8b3614bd01e415748b5860cb0ae924553014240a142edc465f83f7d2366aba45b3f0595024aa19615da2852902950295c1f4e8f6e43d6aaa3d6cfcbb0c5d8c2da74852818c11b2e86cd434101a180d8a06a12ae12ec455732d9f8aaf878d82460b67c0f7487b04850855485502863046cba1b310d040684035201aa00d540d7603650369c0d5a06ba07cb25c285b602e95174d87ed8200210050c0a04e102b905bed0c10841a026a01918081487c24cb70659c084869be0bbcae5d05e7a181409c205725001090e064f06404d1ac125950b00fa707ef8ab680f1a9d6215a2a165020f016ff54fe8365d0d9886cd434101a100d0c0d17069381a900d5006aa035e01af80d8a06ca06d381b600d380d4f035681ae80d920daf03508b7315c7aadb007cb25c285cbc07ed448703278124e8dde4c80836d8346a8de60ece894e9727217d408008545572487d443b5887c242e9029dc115c2dcf04ffa45e509d884193f7705de4d3e82f3d09c205720c11049542a2a17790bea1f5103e1214c0135e1fb9450fa255c12ac85ee0f7484ed16ff0b8b9092c991f0ec2a37791b6c0de6037c025390a82045a02eaab5d8200212590fdaaded02ce0b8783b5884b402e9025395b9e06f4420521b78105e10371f2d0400424aa15150bbc865844970b8250ba2066042e48299c19acadc1020521098109c084f0b7da2d590bf406463301040042ef2b73c081488af020d020d808300b275459015c85e7c17790cb086240311018800f6086604d3e82f3d0ce21a9616f8884fc3f6c196539a40ccf429c27fc8200215150cb087ed56eda17205b82040a442705bed5b9e85d103302299c3502277b04dba1134ee6c10013b5885d216eb0b73c2054100108340836020c0b70551640b8f36f3040042128213c593c55c013ae89d643dd2a0940f60a45c4961049644a72253c468e907a08008836020c058e836ea1b78534e90f142a1169e96bba9ad86cba1b350d040686034081b140d421dbb2ae105de432c218900c440620027601981179e84e12ced2ada1e1f054542a601538151c05454290828fd6ce42cd852f41dcc5aeb2d7b42ca02cd80f1a8fa707ef83e590f8496ff46cba1a081b4e2d8a126f840890dbc0e7e16c19901836d21b751b6c06de039c839f82ff08658432ca1918193c064c03f6a333d383ead1e5aec9dcc03c6a937d49541b7642a8078d4b0d092a8eea41961197c0fd703f8a2cd8599ab5ae0a483e7a0a8a8a0f12ada14280f68a97a03c9214845748062402ca8c5e82ef219611ffe2bc643190319818ce0634031a81978197c076203b201e040f0607aa03ef03f5c0ff20ffe02f181ff109982d3a4283014280f68ad4102cb0189057a6317a2c66868143410365c0b2c9fee0a8a854e226505455698a15300a9c2d334b19a7878340c165857a644ca22200680161b016f0599caccd167f01e4949be86da46dba1b751b7c8db6036e01b781b7e0dde038701ce40df2070a039281bd00e0c0596168aa11f8e19412595670ad0902ae2257c21e2894e422f025fd0bac2bd30b74ac9b87cf2125914fe054004a728041175e88ee064f0285c387c659e574805961644844bc5958847e166b81fd959c086de037a01be81c3e0728073f01d085558845e07cf2b39514fe054010082a969187c317a092c855c4b49025390baa25fe0e0a0e16073b03e79193c2123432aa70f90c86285e0ada057e435aa35bd0d040d0e0340834984cfc1246599885251f3d2c6c03dea2cb8596007924eb10b31114fc3e7a092cacb6436f01bd00df406fe038181cd8129c845a0c52825fd08fc0484588106dd03780249d08fc1c2f0ec287f695d20b224225e2ca51f3d040042482577c1a4c8d0e0351035bd640c29f8591486de06eb01bd00df40e1f073f01571593427fb0f690401424b219652dd2977b05378afe1129c8cef03148116832ce046244bfa227c121e20ba1cecb1fe08008d27434aa1a080d0c0d3f035a81a14330c2ab208152c71434101a041a4e06be163981fd90ada057e45ab235bd4cfc56c6193c2b3642470d3f035a8af3113acaab22e072c4f03c92ae900a8a85960899231790a92055003120af810d0286834342a577d0d0406840343034fc0d6a0690035481a942104057e4276015b413fe88ae090305c20eb10ad150b282bd3062f218900f688f9e561fa1b780de00927423f02438385e1fda092c86f404a72b0dc14fe04830b74a1930d1ac14d4eb4412590a8a8431021d058cd0f2486814341a1a15149e05c20eb101a080d08068615a2a35380d580d97035481a540d4a0594160781ef522648c5e42a482a5c0c4807b44276013f909d00a1f07cf21f190a6a27ad20450496432ca27dc09da2bef03da2b0010dbc06f415fc225390a8216e94314819d4f6741bc0092888de07cf2408842b287c6452f0510824b237580de80e1f10c8a253908b405410ec18462824aa12590a8a86240318a2a5c13ce84f5426a011340f8c849d47cf212d0220e408a0800abcc43410349c0d4806a80276046f013fe840a4457015982594417608008d974366a1a080d0c068106b718e4820021a440d6a0491457f2aac8898c15150bbc865855b6a18641d7c077e02f001788141e2b9515daa58cd0d02868206cb8165862f41515573e854e08d9a365d0d9a8682034301a040d3c06a106b70165822ccaab2132d0400829207cd86cba1b350d0406860340aad382002165818bc8d974366a1a080d0c06810350835b9229415155710854902a70165818bc8d974366a1a080d0c15d24350835b8cc3446cd1b2e86cd434101a180d0206a106b7058cc0a8a8596057f2ade5151c05662ba51986222b05454547015285562574a0a8aab70088aa2a38ae94151509aa10f755630fff158681d740ef80faf08882b6182ef2138409c00bcf558204628362c1515566e854e02cb2b468242097f839ea39fd1b6c06e1038701bd45694157212ce95790e7b06e946eba36d81b7e073d03880a9182ae43ffc0a4a1f32092c84c904c7094e833406608c6aab39824b217083ac418be48eba40e53b4a86de025e01b74ecfc10902054323c304499295574293c4934acc95964195509ca919e13ac95d122c105964c9524df330509d644eba420809c2ac120bbcab0c49a0a369d0daa8682034301ad40d0a0d8e02cb015f94cae636608fa0ad60b4d0400424aa11a008d2046a046b03bf80f0479c24d24ab1143872409126fc9a490e1c8e1f534d871095522ae982cb2654820021b150d9086820344034fc1a1e444a080085de426a8135881fc14242d741e5622784d060b2c1d6614dc70ea08028496432ca1b681bcc06f8039e8abbc105c894e4667a1220845410053074125a0a8a85500897a5154b7fc2cb93be429f851bcaaa4200c1654534cab6a55a015160a8aaad055b506e946eb236d80dbc06da072b01c60f2e4165420f0063046cba1b350d040686069381a480d42aa860aa0134146d3a1b550d0406860348834fc0d0aa3ce3052045902eea9aa423341700ee74aaf0ba6c1005177c862c039f25f0129ec1c69210217760d8a8d8e434101a180d22069522b90643145f0c2f194f059632410400427aa20dc4f3c15f90adc63c6092c865945bb17028220a20b920481b9208b4a6a24cfc12420b2c991a2386162d52cb112f51e70496432ca1bd00e50106042e2017142ecc17790d028d0f434101a201a7e0d970364058184ebc557d541495e5546c1424c13caa2d10cc93be0bbca5791277a76ed086c0d0f4af121a2009c255562aa4133e09a089171227c10b8417420dc0850102a0c32317a1a1e962a214b0bbe4396039d832849dbc032705618657c1a314b3a95220bb8977c0a0504fc0aa306c546c721b210d040686034401a440d2a0d0f4d170bbe432ca190418fe513a0e3077520cb28caf4657231fc8f2c12590cb285d402ea8333d129c8c7f2e8506da436ea1b8132ce8db6036f01b840e720e7e0396a44a8667aa91836f617d20cb28cfe033e8ccf82932166824b21bd1323c189062fc12555424aa14151524d051b4e86d446d721a080d080688035c835dc0d2c050a0ae9a3d790c48244742c6212b150ec12550a1415d347af21890543606314db5a365d089a06820693835d8093a88ae0b25061507dfa2cd852de86ba434201b3062fc16c853985d8253b22a0e1e2f0b3610ca9d8182e10a1601f7e861514f60a7b452f0065854fe8a7ec53f886b9435d21a080d080da70366187c8b660d7694fb219c44292859142e8084dc3e4c19610b2285d005db22e38162c86220330278786d3c10c54e1c4d051b4e86d4434101a100d6a06b906bb858410862059142e809aa053ba8b8e52f30b17422401649114c118a50e60fbf54e6a4d051b4e86825361049647ff81740174e8bb6425a11ad94e5818553f0c16c80b6807e154e1218880874061508b29610830aa9b4832c2a6c10d040d7606d38730d0cc085d003388a6cd0dbc2435460f810e831aa58420cb28728073f1663835a81854087415f63b9410060b92335a0dbc90d63296195a42cd0a6f129d219621e3040042a2a17790cf40549054b81538153e055009a0a369d0da886d5436b21a080d080686068701a280d220d3f06a701ab00d720d970354836580d0a0d5606c701a98509ca95f42ae81578157e0eaf03bb01e780fa407e307e783f580b80a5ca2bf2781e176c8e4e4394236d80dbc0de603782694826602cd852cc161a12ada77300a141dd447af21b78488e8b8e21a305250f930400424aa117108ba84490225161e82002a48c5210855a05578a540528c8772149785bed13ac841a028481029528e3dbe08008e8e149785bed13ac841a0284810291d3c84250a010400424aaa4e1119e04680234811a811ac076803ba83bf80f04175f42e09f4b82002a4bc2df689d6420d01029084a050013fd95e582002a49813ae884e020521060515404ed04f315e5827409fec2ade5796092c865942e2017140eb80ef6077b81e880fc807f803fd0a3cc0b800f1e44cb8293c176c8e4e4394236d80dbc06da072b01c601cec1dd8059b1dc48200a125951e08412020982238111e04a5074701d840eca05c014788a3cc0e908997059b0110008ca961a086b1dd48edd8a38c4eb414943a94a3590ee40ee703ce03e981f6e0fbe02e002cd8099828e4429287c894712692941c09d783872387d1b6c06de036d01c603ba884310eec0275913aea8381e2d0400424aaa2450862289414612233c08d004690235023580ed00775077f01e080806092f0bafa265c0b827ece080284964edd8a269132e05c1145aa1050082a08d7023601e000f08a1f2513c28a0144ea8a7824b217d40c400bf742c7218e0171c27ef219d05de4270840e85e7c1005166c289c52a7a27dc103e17260f3318924c890e76859b1876919ea2da859b0609d42cc1e300f220f2603c303b380998a1ce149e1fad0edda88a84eb2275d09982889452787eb4507005250f130401424b2a1e90828041504678235c08d8078003c20a0e00b800ece449322cd8b144a1c83f5a283803c601e441e4c0786059b255b82460170450d82867459b01100c3b462491cec86de059b0110081941001092aa85e4234011a408d408d603b401dd4fa5c55bc50b4a33d022022da942b81e58166c953e166c0440304f040042ef211753a7a215d441b82efc4dbc1fb80fe00eef07df81de01e7e07f203ad01f500fc0281b04eb2275d2ade07ba428489fec0f60a83803c6a265c149ea0ce080084904248a10a80838102a080085de42e10a0955054040a427102f3d135ea0a6135c07c2429a8937d22964046080085de4eb10a070179e84e2020523e59135c9f8a135e9ffa08621dbb0b1681e3527cc099705278a0490a149fc6080085de4eb109fe909d0041a02052213c084a27fb027601ec1203607ba53ff226bc179e8605030421918f6741f090a6a21591f2d062418bd040042ef213a5109c0876420c840e8179ea7e7062f218903d841b780de806fe038181ca00e6c094e53408bb6827085c281f2c87ba450f0597d0acc10010a8a85de53cea10c44fa0854e054f84d051b4e8682069f81ad44fa418384ef9040050a585de8200212590a8a85de53d509df1099a04ce04cf0267c1d2c0769079b01e740f4207a603d48283c08740785426605a59147c054a051f85b380f308f2e4793a58c40d0005c20811214d43ac406de037a0387d092410010a8a85de42af02af84f2c15f20a8a8fff03be01e8c0fca1633450790788200215150bbca79542af01f4015fc8a0f31ab040042ef29e15099c099e03cd278e8292879882a2a9e1d153e134146d3a1a081a7e13aa0a8a8a0f440f0fff13be01df01f5e0545450786355329c37780dea9a5222209de6171e063919ad0400424aa15154eae88cf0234011a408d408d6049b83a380ed0077203ba83bd81dfc07820201824bc3f50848c04cb89d610862275d433d01538149e99e23e8c18d502bf217790adc630e149e9aaa4e1c84310c1589d3d0c4016334340a1a08811c12550bbc86585325214a00a52052a052b0295c0ea80ee6079b81f441f5c07da03ee81260196c1633421d021bc0d0286834687a1e290d0406840344013300d1c0d9706cf81aa40d900bcf430289c9d0a120f6e427084fe82a2a18c10cf4067c02a701708149e056e02be2158c0ac8063c023a0757031989ece535103dfd08f40643024a21699401285d8064ba0c49356210010a8a85de467b033dc0a9c0550135909ba948b40bcf537921ad51ade86b84341034380d100681069301a8c13ac89d7427101029083804914dbb040042ef22bf90afc856602b88303c2c1c102a080085de432c2198120f00da7436aa1a080d0c06b506c702bf94cf615fa0bbc852803aa03b981e6e07d107d701f680fba078a522d013300b840a4f05e7a9b292c5c862412330c5e8c6b21ad51adc86b8434101a180d100681036681a8c3a8c09d647bfa55bc1edc8c5e47c7a18900f5a85350808a1b780dba24df2045062002b282bf91adc868603668c5e8c5e265382c30c5e82de9fb382e616ef8374a37591b6c06de06f301bc12df41c791c7c8db6036e01b681bcc0ddf4d130db6036f036fc0db406f006eb967f8323065582dea5be93470f67824b219650a58052d0ab9070010c8a29bd0e2c12414d0e124608029a61092d0400424aa11c008e4450a172e0c7f0b4d0541314b0c9702ea05ae820021255090044fe0acc0bcf42b8840a82002125508d00469023502358125e26640ecd0658432ca30f80c440660433885ba543088ccf42a90176018fe19c20b841f910fa58945d2d9a062248e31ffc0e130496432ca2e5921e4102909c8041e09d50400457f263602bf49489326c10010bbc8afe42bf215940acc99260bbca518122d0bcf883c1633856f015b881fc6d1c4a741001092a854547ff81018101c0442022181110088a0446024e01d180e940ea7075703adc0eba8ebf03b18283d31545b0d08cc845a2c8d05d402a10325c33cc2e5cc6dc9615086225bf0266096e80a8a85de52fe219e80a920a9709a0a369d0da886d5434101a100d0c0d4e0354835dc1b1c0bcf52ff098312c60850904f321d3909d013f6207286de036e81bc04a84049652a781d65087425f64747a1ba530881d623aed116b42b7059292f9a2ad82004a57202ef25d792f5c10e81d1e985c23af257212ea097b508740e8f52f398cc83aca979d2f141d39318684e10b2f06308284858c10e9ca5c410af9cdf881ca1b780e580bbe4318263c91b2e86050341017d11aec056902c9215b092241779155e18c345df218144b800e8f421d01d65207286de0396017d10ad2124442b6117782a2a29983b9a86232d2905240ea305f54b79216409290a4f3bd904cc12db217000b840759421d0e8f8310096884b560631436621a101a9e25ac0b1801a012cdc135827a415150cf40a9709a0a966d1b4e963043410353827ac45ad21628565035ca6dad0d040da726830bbe481ca1b780e30072c02fa2963526828da7434101ae44a8410b112a787598318a1b310d0806ba085881d652c9a85630b19054552b6228f80a9c0a8e051f814841d3e8e8f43400265c0b8495de0c4204d62d95257212b8214240e9c96cc22c5116b511086308f08a47910dbc06dd49bf05de52ac24d051b4e86d4436aa1a080d080686069f81ae41aee0d8e04eb2275d4ab42502179f05c04a9f05de42fc252d929581d650998116b129b895044a9805c012a1077302c341dd520651002529e81d39489a63ca0d18868d434101a200d8a0d9e2c3705250ea31630428481d392aa4913e08028e7e4baf21b7810fc043c22b305de5296018c50d9886cd434201a180d7406a104eba2fd82c6494a02ef417794a18a52642fc05a544ebc18c50d988684035d10b182ef294700c6291664366a2fd88b6c177917de05f808a48afe8f1205de82ef218c523588d974366a1a080d0c06c5035082f3d181e275a0bbc98f243182365d0d9a86820343035d80d4209d646078592927e218c11b2e868206bb226687ff893c449ea24f703fe24ef9277a1d9127743ffc1d1c077c426624a7846781e0c496018c20bbc865842660929c49628c660633818d00c6a0cbe125b092e413ac89d7426aa4dd8200a21dd25bc1001092a85454312018c51b2e86cc4366a1a080d08068603408349c0d4806be068f0353c0d240d6e036003698222a040a4e63813b40854085705ab815f94286912f0246a16d408ea8956029904f58350a1a188fac10f84174151509a80a5f04eba75b850fc47d90bbc8d975233110f82da01f55424686de3c23052505270f7e824aa24dc0f02092f024c863080a8a85de432c2913c179e863046cba1b310d9a86ce434101a100d0c0d0e03520357c1b4e0d4f0368036bc0d420d6e069b0359809da09d644eba303c09a80edf42bf215f50edc85231238a19680c460a660ee6a14f80aa28fff0eb1815900b1204c5466b22db831ec41490ce2848a177c85b403fb2848d486a8c9e0e0f2305c0c865b9608008d974366a1a080d0c068103508275913ae84e22a930621026b10f6820021b150d9086820344034fc0d6a0d0f04eb215f9330c56560bbc8bcf431821384eca432b9488c32be195ca442195f0624162d0bbe432ca325c0c9a76ba177c86594320831fc0be88c96199f0bb642ea81750129c8ccf4b49031fc885c2ef90e580e760657232bd0c9a4152192e0c7f199f0d974366a1a080d0c06c503509d46824aa15150d8a8d8e434101a180d6206950897918082a2a196546f8866111c603e9c1fbe0f3e077781d641f7e07f1050788e590b28059a11e008f2420f023ed02ae21c391c3e8db6036f01c040e121dbb0b66019610d8a0da70330218880c6286cd434301a8413ac89bf0ab783e590f74864c0c85214792dca86290b4494898200212550a8a85de452f029bc0a6c07b043e1218900c628d97436621b390d04068406870349c0d480d7603628353c1acc112f024ea154514ee04ba025c813b4306c9fb7026c82f3d08148ae7164f0c1f11e28157114de8eaa1c3e86de073b032b90c983e5a0cb28a7602a90150819dc07ba51d42307c195c8739439d239d91b6c06dc036f01bf40e7a0dff07330663113bc1b7203d8218911c5c12550a8a9cdf4850887100c60849d46cba1b39115c0682068701a900d500d6604ffa154514cc13b2247e239202ae215007cb4125914de0536025885f51248c233a166c8e1e2ad086c543410365c62fc12592c341dd4436f0387c0e4c07280868a177112cc05d43b0922e242ca045ac166c0fa707ef83cf81dde0fbf03f888d990a8a86584507855a10d8a8d8e434101a181b2e06d508c58c5f82a2a283c20f01dbb0318219610cb28d974366a1a080d0c06c506d381a840cc089d644eba19a01f2c956f0667a1ee90e7a8a7e06db01c380ab88a6f029b01ec109a81f0a0cb08cb7032e019740ce2065a116a88b890b28116b46790b360fc1040042a2a17790cb08b36079f03bbc1f7e22f9118d88710141e0630483c05b7c36b68d974366a76ec3b588672034101a180d32069e036281a8413ac956f06070139111fc042812ed0c1f02a2a283c2ad086c54363236390d040684034301ac41b2e06d9034a8317d3b58912f061f01890352c8551517901ec10c8c0a5e03dd232b90e748e76436e01b781bfe0dd610d996e9824aa15150a7a228a424ea1a55225055a2092a85454362a1b191b1c8682034201a180d620d97035481a540d4a0551462fa45f424ec86590dbc06dd0382838580e580e761125a1005177c856002b0849683f048a190aba0eae03ba81e74165c049542a2a86e8456a86100a9ca1b191b1c8684034301b480db20695024ea14f4174c1a9650e0a1ce51cec8db6036f01c9040208baf45a7064a914504440092a8545432c218c120f01b5b4b6f8365d0d9c912b0323019c8093a8682068701a641aec06d1036c035980aa28a5e114901571452888ae10a8025d9164e864a42d418f183dca29f83e5419650e1c8e1f46db01b780e7a0e760df28ccf82a2a1961151e0ce636b70545432c2898114ec0a8f02a4014f019ce053d11312165044f206150c610400424aa365d0d9a868203430345c1a4e0d76034908998093a846802348101031ec848d445782bdc593c1001092a844402230b26912a089602ae488b8432c86de036e81c141c2c072c073b224b824b219650a72096623470659438721c451b6c06e1039e81ca8199e85ce0bbb040145df219653090178f10d12333d0b9c053902eea39391c9e872946db01b701b7e0dee03a08375c12ce9c4002332475527f005f4421681398142e064e0a3b0594020021255442a840604070110c088804461110818540a8a8a0f0c6105de46cba1b310d04068406bb01b140d74059242b702f3d0c4042c60a8aa211430a8283d0b9c18540800854542ef287ac440c84ce04cf0283c0874169509d521c402a2a1779141e043a0318241e01b2e86cc4366a1b390d0406840343034380d8a0d5e03508359813ae89d64ea3015450a6884f2026b07714e34c1001092a85454407811a008d2046a046b0100c2aa61fb34507816680b6a05b41091218c10ef285f502b2818803c9486cc4366a17300dbc0684034301bd00e500e67073f01d081a2c06ba036101a483f20123608a013ea0a8a8a9e0b6f912f860f854e5195c86c6432301a100db219d20a8a8a9e0897a1a552dbe868606c71539859b01ec108a0217c09f5065942e6017751c9c8e4f46db01b700e7a07410667a14e418fe1c40219d0659491f85e3c199e85ce029c817750ab88e4e4ba9836d80e1a15122d4019663090475e199e8c7f05cb85a2824b21bd00e06094e42a08116828241ce50e788db6037081b681bcc06f23305201042a096e9838281c200a1828ba105c8ade0417840a8280846282fc858e832ca1bd10dea86de0370843391cfe74fa0800849542ef22af8157e077403182365d0d040d2706bb01275174c164609289a0a092d04964c469a5c8346a1a201b3c18c2209891612e7704004c97a58b42cc2139214fc1d7202ae2249d21fe387e3c2286de0378039d8f0e41779174c1a82445701818593c1338133c13a6080085de455f02afc0fc285d132490fff02bea15f90ac816e20ba2040042b901821164e8428115f05d106479a80832ca243839a411bd4493a333d1bbc86f046db01b780df00e1f039408041418e8bb6453f8337c117c1572204a1572193c642a0800849542ef219610cb2880f0204011a008d2046a046b024d80ed00775020181010125e04991062a191819cc06720318275d01b2e86cc4366a1a080d080686076fa63c91a2e06a406bb01ab40da006a1030283038191e06060cb7064290ef286de037a01be80e500e67073f01d08199ea0c60fd8283a00ecc890e124f049642a2a18b0164e88a602c20831d0baa094e4b490173821a288b7059b022bd1dde96d142da813b10c7809df063f819550ce0873a431421b7022360e3e02d3211f00edc8a5f0a2111a74021043113ad20bd0c6106594e690647c3b0a8ccf437822e5cc7bc17791b2e86cc4366a1a080d080686068b835d80d7c06c5036501b600da006920350835b80d800da605e7a18141dbea06103b3281c83f60a036432ca2d3841180c9e0c8521b780e500e7e0667a15151ffe059e05cb82dbd176c85d0033a215200a781d8f4246a10e0457c16d80ca48b6e031f23bbd0a1a0b3605df278450dbc0705070b01c600e580a1702fa215a40b00856c030421384137e076c453f05b950b5a28da0a8a84310246a152039a685d0101a81de5193c190a436f01be840209dfe453f8122408bc25fe1dbea03303b72814108622036464f064290dbc09d744eb2138409a8076c476b229f80a105ba6177c8659501b2243839a41cbc0493a333d0be88dde46efa1bc11b6c06dc036f037981c7c0741039401259172e0bb642ea8253911de1d603997077942e8815c85abc1965404610224fa8a1b780de80e7e03a107f08199e8927453701bc90dc2073c05cb9c40821887fec0ef2a0020777a2b7c08f4064305aba15f50ba0056310048249909062010436f01c701c7e800e092c8659437a01ca01cfc094e48e68bb686ef2377d1b6c06dc071b838f80b3a16963e8a9dd84321030b80db48caf46db07398200a1259121c0c9e0cb70659c32148926436f023b808f006f4037d02539105c8a7f02ea810b04bfc15150bea0a0f032887f243ea4076e44d787bf90d040da70fe7041493fb005114356a1a10fe7c17791ffe0bee063b818c50d9a86860f8981b002dd41b3082641515209e8531036625a28fdcc1515152e134146d3a1a080d581fb93ea70496424181214129c9d62429b02a98a9ac151514be05de4fd88a1e82a2a188409b40a5f2d95054545079fb082fd05108fd381d990d007eb23ef615162a761e70459b03bbd2aa67dfe3f361f910fa583b7d31e486050b6f21a080d7c1ede432303278c89c40090e7a8e7e473fa36d80dbc06e106ef01bd4343a3b7e0bea7dda092c865947ff818b0176c85d502ea02539199e85390334031fc0b94067042c7218a113be63160a8a87664fbd27ddd0a9c777a0a8a848e42a6891f88bd869282a2a7db10b281e70429081d991dbe85960777a7d14ef6415153e961f620f3821484147e076643b723b7d3e987d463eae7d7e1b6c07090a3d054543b3214843eb29553059b0eef848fa445c825415153e981f3f451f81db91dbe8bbe423d064050928864e38e704313e93054542a71ec3876fa7d141dde856522d10bbe4eec21b81329686e1032715f38f71863c90bea059e0f4501515177c86584f8ca62b00c40063146cba1b310d040684035f01ab43e3c86460e36017d11cac9cbc06db01de51bbc05aa424a2174408f406604855076e8200a125932b419424ca59ec98777a7be43df4190103b7218c10a8a85de436621b350d080686068b01ab40d7406c2035081445143c89d745f7017e40c740a5f0c60810e4089c163a0bbc86ac06cb854e8288c1918f7c45b3035f47bd10c9a077942b68b5685df218b00be88e564e5e036d80ef28dde0727039780e7205aa424a230bc0ba00caf42d08bb6830285b790d0406be0f5401259321499670cb701b78124e8494437a01ca032be077942b9016a51dbe85d0024199958cb381005092c990a4cb701b78124e8494437a1a5f84a721208417415150bbc8cf6067b819f0152e13414eef2369d0da886d5434101a100d0c0d3f035601ad41b3e0d7e06c707a6c179e9ea602cf018f03a9499014323077bcc89c1779086209d64607830380afc0b560777a1de53bb09def329705f50f4007a28143c076e423d0640509288dde4379236d80dc20edf472b01cf028a49b7e28c509a704d7813580edc8ed6423d0190c0a6a049449f3851882ef210c413ae89a705fb026bc09ac0afe03b723b591dde847a0321814d43bb091cf0a3105de4f18013303c2286de036e81bc00e300e760f2ea4d053bbc86d5452781a183c388d8e0218879285e7c6408f2942ef93b781e580e6405838200a59353b78056a02c122bb8417417793c849e070777a7871086205960c61a17d4219c8638032181db9135e05114eb709d782ef21d993c66091f4348a34990d040d0e036281a88179e89d742fa826bc214c433a086215530eea0eef830281330177c9e060f08a1b780dba072c073b017d132041e213c35169504eb2303ced34781c1dde9dfc43410365c8994125111de627a0ecc9e144aa98247d0d2286823bf90eef4320876f0657c12590cb286f40394039f821a285dc45cb81730ee9417584a747760ef644d053bbc86d4452781a101afc1dfe0ee88779824b277dc32cc12590cb286be0ef701de53bde190a436f01bd00e500e7e0868a5c002ee4327876fc2b7c3b9e2d5a092c96280b0d0775109288927436f01bd00e5010d142ee212c0097a253a0b2a63ca0a8a85500eed134188ac0da786d3a4560bafc1005087a087f105d06de0396039d8ee2443484a7415c832208646321d1dbc0b05062309eb04014afc810f010fc20ba135c09af0205213885e7c2ef93b7819424657a16090b06860e030105f48ac40bbe820022198086c102a080086c84ad821a2010cc04362bad0bbe432ca19380c9805f4463f0ccf824aa3e9c1dde0759093b0b36247f06151f2d18d50afd04964d87015712cb65b82092c84bc04a7261186f3459bc24b4177918bc8620031202f3d09c2425e2c6615f60d9c18c222141b36177c8c9f033ca18302d8c15b8593c37990de88db6036f037780928847a023c840dc7bf44124200c75a42ae427b82ae4106420541259166c194348eba62f90dbc06dd0378059f5308806e94b2d90f2841b840a831824584db0c125909060a7e22ab0a1e4b4506a083650608824b212f431ee623632b6196635428b97355f065943368337c2d242258dbc41259093c74da092c895f04b3012c4eaa414410d5886ad434101a100d0206c503501d46824a2377d0de086dc036f037b80e50169212cf05d202b6859183bf01db92e5696cb20a5040042ef25d042c660bcf44eb2275d09c45cfe0c80333e0bbc9c614c97a58b409c409d744d78bcf824b21965397e855204af825980a7204b10da7012511bbc8ddf437821bc50de48db6036e01b781b7e06e1036d037380e020e370392039580e7a0743037101c4c1c7c0dd6071b01ca00e32073c0667a743ce81c45ec36041005177c995a464b017d1185c0caf43010180c084605814e66082e8e7f25a480c5808ce42c20b3782ce873d0177c8bae02d2219040be890fe064b0cae82ff0caf832ca6ba9176c8676067782ef90b4685a44301032b932dc8c170281810050b340462456ba205845b4125522f28454093b06584b66866082a2a18c51b2e86cc434101a100d48116246d7842c827646d4432c41cf5327e8db6024303778493c23bc4b3c10b82314446c0c88169a0adc16460ad217d20bbc865846330319c329410010bbc8abe055f85918e2e87258394272ce1cac872c4396a36d80dbc06e106ef01bd00dc0660a08028fff0e5187075395a9ba538e5040145df23ffc394a1ca70dd585f4863f06f2432ac6e6832dc6b4e34d41b740ab904964258012511bbc86f046db01b780e7a0e1f02ae26dd0e42411d809288dde46efa1bc10de48db6036e01b780dc20e56039e81b881bdc0741070f81cf0390415720cb28b9e199f049645df2196536e80ccf4e3b017d118fc1c404657a12c817fc4ee20cb29c1e433614538c820dde8e199c1e824aa349c0d7c049d42e90b5783270edf836d269b86dbc10010c6298e10366a58cc08148686026a916c8200258b4081489ae13af04014e1ca205808ec049446ef2377d0de08db6036e01b781b9c073d06f7037581c3e055c4e22212590cb2866102a106631096408b608c506594667a173823aa259e18fc109b0ce10bbe4327032b9182e14760c8014620cb29bd10e1aa1984d6bc6f91384e6fda18fe7076385e07f644870f9e82b682d590d7c8d7e434101a100d6a068331b506594e0c240dd121c06de039301ca01cfc53220ba26a0221942efa0cb28ccf447781cf531f2125208029c1442430647c41741005380a842d024b27008092884b004af011890dd28dd746db036fc0e4807292887040144172456c48bc19651bbc86f046db01b780e48073d039414c8820021779135e09ae207f06594493a37790de086f246db01b780dc20724039e81ca00e780ccf42e702ed9175e864d063f865585df217d1371c8e56472ba1cb10e5a85ce06db01b700dbc06e106ef039380e4a06f40370012513506249e177c85e80ddd06e3918fc05ce0de486a4832ac6e68213606704a1081d010e82874246db01b700dbc0de607370377c343a1b9c09290496432ca198435388cee033b015711c3e8711436f01b840de0072a024a212c05db439590e5a8db60370837780dc06e7e0e72873c46db01b840db406f204172249d090a1f32124e995f0ca10401439ca1cf11b6c06e1036d039b80de4082e4493a1218090a1942080286594667a1cf50e7c8e7e46db01b700dbc0dde073781b74206e190a4493a643c32842ef932b49569463f030b8657c69f4dadc18900c62918c09eb1b690b1b0fff02a007cc824b22ef90c5805ce025906da12c9413e20c62858c48b206cc824b219650b9c04b20667a13e90a84277a0bbc865843628369c0db01144179f0495432c218c11b2e868206938369c0db0049d4d4b0660831826a0022dc365e092c895f05378125109dc8dde46db06fd832ca1ca01cfc10d2176d066c0cab0dde072701ce409288bb642d0865586178cae824a24f9c517c2ef90cb29b3145f301988312498904c429a928200a1259177c9b23424f043c52cb686de02a906c390de004d105ef06b48493c196536101b0e0d7326c540ab89ad346ef21bc120b68db6036f019e00e7a5a7e092c8e1f4388a1b780dc206f00395187a8d75043c5312006de03780627824a41005092c8bbe432ca1344134c081f0d73a154835d4094e4878a62401bcc86f5436f019551b6c06e1037701bc01c2c066d0727039fc124e8a370667a17710ba8245e092c895f04b316488d6d01259129c90f14c48037990dbc065546db01bc01c9c049442d085dd8d6ba17383090592235a886de02e6198c8378023bc24a412590cb28977025e86b290cda0cdf0c7c0655831606aed0dbc06f0073b012510caa85a105db239391b6c0701039a05be50a04315a0cb2862c038181cd81cfc074502810333d18ac19e6080286dd0378168d824b26a990dbc06f00493a12f0097a055c4b290bb6824b2387c0e50055c44bf0bb68d4fa1b78c46c19651c3e0e7e2dc504964c85265b80dbc04944258198c82a2a14f4d4141cf534dc1cfa092c8739473b21cf11b6c06de037081b681bcc0724039401bc80928892742580657ca21c2e9833a431d8b9e418c10ce893371b2f0bbe432ca3ffc0c8c0a4f0b668688117be05f1033303afc0cc60ff74d2d87ce8ac2882e86db01b701c9c072528870401424b21c391c3e8db6036f01b681bcc06f0024a2249d08f2082e4241023bc4a7412590bbc85c20340063c9181c063046cba1a081a4e06a80d1ea1b780de80e1f0d210157114ec0a7f053f025390f78894f0280222b8832c154834601a3544870120cd1dc1bc032aa40de092c86f4039301ca0129c89662887092746ef236d80e08070922eb04964811214d80dbc06f404a72120c124e8dde4379236d80dc20709039e014710a26195633e685540cfa9a1b824a26820493c3ffc343086801fdd040145df23ffc341884d104d301e912004873e436e01e650e1428de16fe0680340f16730477094e8cfb0496824b219651ffe0cfe033e8333d0e7a8e7e473fa36d80dbc06e106ef01bd40928892743e62658081bc3ffc0d001ff6177c865947ff8677917cc066403fea170831248401424b21ce50e788db6037081b681bcc06f2024a2249d333a3e7e16fe0496432ca3ffc33a085c402e281e881fdc8bb6439421b7831e486053215040145df2660109a209a603a501e65092a854542ef21961333e890e03d0263c9181c0c8f0318219811b2e86ce433401a081a1c0d27035403598334c0a37453b0154814fc119f49f581e59129e0f2f4280212750a6204b5051f85518384a38591b6c06de06ef0666824a414d89f5c249d237e14760906048532b90ae608150659437a0387c1cfc1994199f15ef176d0496424181500129c895f0ab9051c42ae2144850bc19651c3e0728073f0157121aa2eda0800886f057f210784ebc125132be249e31e486050c8521b781bac06f40cb3865b8092889274200a5a3508028496421681208129c895e08c50bbe46ef21bc91b6c06e1072b01cf0c83c2ef90db486e046db01b840e72072d320f048332610401424b21218c99464c0417419e05d7c1bc932a886e1030b01cf0657411e424a42ef91bbc86f246db01b841cac073c02fa230b865742ef90db486e046db01b840e72072d0ac40cae859b1039873b064290c2c32ba08028496439ea39f91cfe8db6036f01b841bbc06dd037a81251124e882e4242011d84a7458b44eb412590cb28b3608eba5e3c317c98480667a12100ba85bfa0c608d974341035d82c8c2b782bf412590db486dd46db01b781bbc06f4024a2249d11de0484129d05241dbf19100ef30b36036f103282b90b568243082e82d4a1740321490d30bb90bbe4396039d80be88cae42fe865582fa236d872b4149476fc190c08f40655424a21cf10dc21bca124e872046db0dde873b2434c5db41515151c05482ebf044808c518c30bbd040042ef2635420f00630457f215f91b2e8ade0341010290d8a0ace179f0afe42bf22b789a141a050d0a868203430365c2c1818c60a7019c22c6615fa0adc2f3e159c49260daa633e0adc15fa0d6a8d6e434101a181b4e06cd09a086308212840a8c150d9788192475d0dbc08ef036e81bc02dde6172092a84a9089d0bcf4b6606c5824aa3ffc095a172a206490ff124f117b1add16cc0d030495432c21649164e8b0e02c2819c80cc08cd6431ea14380c9284ae02e9049d82ef2369d0daa868203430365c1b1c43e2092c8bbe431601758097c16e9027716dd824b26234129c8de6437aa36d80dc20e4e073f817750bb898600cb30bbe4c438659824b21ce5310a43ca080286dd03780249d09288482208d063606370655824b239d90e7886de037081ca00de405dc425e89278b43066083280655881d849482928293c3c4c1b7873b41259177c85f002f881e450d0005c2081921b780dba06f00493a12512cfa98480374a375d1b6c0dbf06f301ca42c9c253a172e05a10667a19d832ac59f4493c1259177c8bd705ef01e190d0005bd081ca475d0dbc08ef037805bbc241c09274233225dc4a742dd8193c16c2092c895e2e350db60374967d824b2475d124e895f0b3ea19651bae90e246df8337c88441b681bcc405a0abc0abe0af90400424aa13d913ce844309db16bf02ae255150e20845906df9727835aa4518b19c393920485d4e08028bbe481ca48fc2f1e06de036e838580e2c0738073b0601d2f86040145df21965199e854202ae229bc21c40466446725b0d08b209ef04f701344134c0bd705ef05ecc79fc12590cb297f74bfb0333d0a84055c491b014d8129c8de646db039380bb88676032186558bf125f3c08028bbe431602e5c18fe05dd4727a1ca52ea686dc06df8103017ae06e5073301d041bae06280ba11245824b21965199e854202ae25f511c9e8729436e036fc0e180dd7029d212c4467412590bba85dc44b301758bdd412590b9a05dd472721ca51b6c0dbf06f30375c08cc88ce422d113b8bdca134009a45ea60db804d1026902f780e040735248f1763129d17530b61a17750dd290402e8f17a92f3906594340048fc2f1e17a90667a5e700a841782051b9788824b214e0172e16bf02eea39391c9e8db6036e037981bfe094e422804f8824b21965199e854202ea015710bb88a6f0727243881b6c046646f3168c839ea39fd1b6c06e10374839380dea40be0af2124442b405de00caa8650432ca15080cea06760281a1771214e1c060cb28a7e032616e6824b218b018fe05a002eea39391c9e872946db01b701b7e0de606ff839981bae0c4f02332233909f2845a0258894e86f3214e91b6c385e16ee3efe2e0e1d9a0e7a8e7e473fa36d80dbc06e1037481b740dea5a160d0c0695225f0e4e4394a36d81b7e0de606eb968582b402e582c8412550a8a8546029e9730824b219650b9c0cdf0b5f894e829c96eb8b19826bc4ebc26b820541a081b2e5bfe171e335a0a8a865843540369c0cc0853c13ff049542a2a44bc0aa28a77050b0127508e014420d0c06cd2dff0400424aa11a008d414421bae119a092c85bd08eba40e511de06de03780249d0906171844a724664801412c02cea233a11de16ef097a0466872b236d872f417790cb085004354a1a100d8c06d405e7a323c330412550cb08a56142d0400424aa11a008d2247a2c1613920bb885dd42ea95d982ca863084a721771214e379a0a8a8a0f09d30659439e81d0cb5dc5b0d1bae96ef46df81730884458f50baa45d21bae90e246df82e5c8844173833841b78b72c19651c3e0e7e0b50855c838283858142e28de199e85430ab910f20e1d16cc1a4f0d970c610504428121834315419650e1c871146db01b840e7a072a0667a2e5c2eec19610d500da72cef06242d950da748b086308b3c0da78318a46304f3c1a080d0806b10358014f82a8c100508cc9649022c882e82a0811680ab8965008cd0679199f0545432c258c509d28d3f435021a080d0806a806d38353c2cec06604533160f832ca37790de08db6036f01be00e7a0e1f04bfa15710bac0538199f0e7e08e690d1824b21b690dba8db6036f01c3821a289660ab904e948bd86a186a7a410c318c12590cb28966029c848905db4411824a411684a7414d42ae41a10356c100510bc042d0a0b06220c630401424b21199119c8459022d11d18493a1251080284664467210b4084020ba0d041ab20cc090980a8b0dd748d405dd8200a249d092884822039097e024b21965097805430493a37790de08db6036f01cf40e500ccf45cb8bb68214045c83d8214d43e14365d226627fa084820ba092c90f1436f01bc0124e84bd025e017710ab8872a437087118388236fc6ebc12f42ee42ef90b008c160b070601189f089f119d0494487f90d1824b21b690dba8db6036f01ba40de808ce4228094e824b219650dba9174436f017500de80e7e0868a47344a74100110de57c20a143c9e0a141d320a143b5a0a141eb608008432021a840a8aaa15688887156886ef21bc10de48db6036f01b841cac073d039401cf0ac6c54d820542e382c74189027ac55a0318438b90e30871946db01b781b7e0e56039e81ca01cee56360c2a15f60c46279e234a1a060d0c06d52683068343420d3e8284046240c8628ba179e85f80c63070e470fa1c451b6c06de0370839580e7a0e760395158d823a848d85df21b812bda86e10617018580e5a17d20cc086230c5d0434081504b0129d11e90bb906da436ea45d11b6c06de039c839f823d243460a12050a1eaf05091e1f04004205242b0341c1a050d0a8682034301a440d2a4516129c85d4239b06821aff0d0f081505090f7b05091eef05090f711578080111331a7f050a1e1d0401424b255e8129c8de646f3a1bd10dea8db6036e01b780dc20dde070701c381c9c072e039c81bb40df8070a039281b740e580e7f02ae2560c105c95850ad6129b896384918362a55990d040471235706594aca219840c80066e0284856902b1c1772177c8b76048b056740ca8851e460b89ce8200a2ef90c9c0ca602fa213740a3084220c090857081506594667a19300c8605bc0cab064e222314d60cab0bbe42e0017750bb891e9430b030b82fa419082fa4170808f0125208028bbe432ca134009a209a60517228dd0c804f520b7854d61b6c1bda0d0211bb08150d27434aa1a080d0c0d3f034282759080085de427084208179e91af0815064e0be905de43089408824aa1b151b1c8682034301a440d2a54fa080085de4433010d8081491794687a18440c26068803640bcf834406c8821d0766832c21b151b1c868203430365c0daa104c08c790b0826a840a82ef219610c32317e0ab8870e4388236d81b7e11d506eb88ce824ea44bc11fe12420a42151617dc18c60bbc861203080bcf8453849d8a092165022200bbe4a44a157417ce0eae03ba81e740fa207e807eb82f580bdc14bd03c6253541ebe94f002ae217302a1e8c9e03f1215150a420b3603f0216d008740615028481ee5267c062402b684d048d645420195c873a436e037b808c0047c12cf0659431602cd8185e8e5e439821cc51b6c06de06df81cf40e500e7705db219550c800ccf42ea01bb01bee0709048b014790a12273a0c58070e470fa1c451b6c06de037081c900e7a0730073b01ca829c00bb64a6b851b8657419650b9c0ccf433881930195c8655460f818e0a4b41930193c2ebe0cb294c64326032780a14055c438721c451b6c06e1039201cf40e540ccf42e714438a622519473b432b90c58050a02ae2387d0dbc073028dd08ee024a237791bbe86f04379236d80db806de037081cf41bdc0e6603a08387c0e78055c4285019650c580f5f4a5021930199e864002e7019c112ce8b1e0c510659432aa32b90c700640060f8333d0ce214960230096782a2a1961171c0624062f2365d0d98868203420369c1b5e1341085906608a2101730a43443f865741005177c86594a36a134009a209a605ef04fad09181417436f039f828348db60707039780e720a2e43200333d0c980cae431602cd8617c100528b08739439d236d80db806da06f71457836f0387c0a141572177c862c0327051490be88640072b232bd1b6c0e5e185f064328951454105d11401a7f11611a4f08f6044f096785df219650c98064e0667a17d11cfc86de0e5910ce432aa1b780c980c9e039301ca0175e2eda177c85e805eb8190828740655432605018a18c10050e72873a46db01b700db40e0f0417223d8a03c1005177c86594657a426c17fc14210417223d80a308e0e4384236d80dbc073d03a11181832ca1b690dba8db6036f01d001cfc46060e1213bf464f0a37837703858146c8a37464f09168200a1259177c93ef426882698276e93eb45a7012309e24184c5e7c137428c42ef90cb285ce0667a1cf51cfc8db6036f038380e72072c02fa219089e9c1b7873f4196521a285dd436f03939219c8db6032001cf4667c1005274e05cc09f210d183c3223b8092893bc48400ddf82e1017003c6c1b780dba082e447b0227812ce86f646f7236d80db80dce06f301ba81c3c0463492088b683260ccf8200a1259177c865942e7012c00a3084dd05ff020b90ca886dd432601b781cfc333e277e8db607070393820764ef20dd80709048b0a368200a2ef909a009a60a2d05fe08470401424b22ef909a004d104d301e81193c0a374384a38591b6c06de0707043450960145a0802849642a2a2ef91ffe055d02b0015840ac40be7075701dd40f3a07d107d301f990fd007e907eb81fb0081a041005eb017b82446078c434004cd90a0c050a028483d7d0f72852109b401f810b8005804717238bd0e308db6036e01b781b9c0de6039e81b941bac07280868a177126e0849e025911c4824b21965129c84be02eb0118d199e85cd08a5049642bd010e80c2a133e09a084d490b6405b4090701f890c8610c8464f017300caa894e439ca12240baa0db6039005b18200212590c8605bc0864248380b98094e425a02cb80c4811ac48b324294224e885602b3040a82a2a196119ec41e61b4e86d5434101a181a7e1115426a89d7834106d8892d01f812220131802a2a18540a424cba232e333e0a8a86584978233d819ee055003302369d0da886d546d721a080d080686034401a440d6a0d9706bb81a140d2c112b262105b202da040e50fc486de0321832781cec1956092288de02de040e5247e06de0384039d8260685520321819550a3228be0800849542ae214d814dc10e202332229825e612f4425a0127511be05960844840a89670496822d04ba4920c23fc24ec4a14253488a60968a29f825d21248239706594316037991bce86f546db01b700dc2070e072f01ce40dda070a073f8157114dc0ccf432604b48122c051c4289830bc32a42dd8917c12590f7292c604a72379d0db80dcf116d08df057f24464248c3438693412550a8a865844a7814d8254e08ce422803d7d0c480b2e0318a4284214a0d974366a1b39225e049d489581a080d0c0d0e053b8369c0d420d6602a8a29980cc0917e227106594374a375d1b6c0dbf039e81c400e52055c42a00333d0b9c05bc0bbb0496432ca11990dd28dd746db036fc1bcc0724039e81c400e52094e429b015710a800ccf42e701775176e8b76175f0496432ca18b009680a7f0924015710a6a0a6e0932011990dd28db6037c01bf40e020734039e81d0c23c284ee0667a12f40c980679462b216580a04863044df81b350d0c043a22130496425f025dc24b285b202da040e50fc486de03910b5e82e012448200212550b2c11324850842940d9a912f024ea44ac0d0c069206b7012450afc88df056f040a82de123f8315050388d40dd7822908ce881ca16010dbc1c620a1211cb08cd070e438821c451b6c0dbf0370837981bae072a205f0496424f0116808cc8dd74871236fc8ed419651bcc86f546db01b840e1c0e4e073f815710bb88a6e02ea0ccf88f222ad82404049642e10483823f2862c06ef21bc10de286f2482da36d80dbc0dbf037081cf421a28731039e12038316037990dea8db60370839381cbc0739073f817710bba8c2f23d3049642e0816011c5c871946db036fc1bcc06f1024a2249d11dc47320c4818c60c4806cd0c6311ee02ae2467d0a3406400cab0659453701454199e864c0cab06594657a32b90cd80676199f047a23b1055c42890a36832ca119912fe8dd742eb036fc199e87100537055c82de8125121fe40e608028496436d03798105c889e129d06da46db0e0e82e70ccf8241894e824b2116814fc094e429b055c856f860882628551845b0463824aa1515098804c2093b0dde46db0709882d892788da04008200217790cb086a8036282f3d186c115613ff05de432c2186431742cf8567c13604ebc1a18350c17304a7443ec318c1a44248c2ddc0ad416021b7e1ca614fe048912ff0682069f89d682eea42a0667c17710baa253a092c8659453f81500129c8ccf437aa1b8473fc36d839ec10010bbc899e04cf81d24225e90ac0d2906230cc104f643172410c6a7c188833041a088abc38391c1e8db6036e037980e7a0e1e0830114a83380ccf824ea29dc2a8c13c04ebc44c0115c27fe0d0c06cd0c6104004852840a8318241142c94285c28e41b690dba8db6036f039381cfc4156228019820d0c06a113af0fff03aca2cd83aec2cb80c400afe487d0631834206ba823e094e835409ff83410d97824aa19610a540a5709fd112f09230db7436e06ed836e882e83410691869f89d7821404fe84a72157121a8379a0a8a8658434e01b500cc08a66029889b7836f06dd8801055c835c21a200d46275e0d041a06225e12420cc08c8e0ce9040a447f049d83410da78205223fc11be12760d081b5208a2253a0d0c06cd22650545429e018b913fe8d97434106a882cb0630820e840a827884ec824aa1515098604c1093b04004433821b820541a186c7412550a8a9070024ea130c09208691434921a080d0c0da70366908c85df2180088b434991a1c35be22181b360c0419c2080086850350842082054139428f4283c2a2c2f3d0d041b160a9c18c20d0c1a4a189c19c20d0c06a113ad07290bbb06de037a094e824b212f8097a04634493a37590dbc1bc2177c860a0304867982bf21b350d0c35ba20942f3e0a94275e13ae86314350a1a18366c41004a7412590cb286f4070f81ca01cfc10d144a72177112fc05d602ae2337c667c1b781c3e1572092c86594374a375d1b6c0dbf06f301cf40e52094e4667a17582ee41b786eb419e0667c36d838741b7839441758667c1ca01cfc10020bbb0bbe4396039d80be8865543050caf8200a2ef90bba8e4e4727a1ca11b6c06dc036f039581c7c0e760657a19550c1405f442b0015882d1412550a8a855144b7848d85330cd682b2858c82a2a1961209810790c630684035484fe82988a1e831e8cd6839ea36d87274190c3b7417790cb08681484e907882ef219611a4e9070434101864811c2ef90bf80bff195f053c09fd05454826018c120fe8549036a21b590d080d0e035481a988214413083fc12100a8625fe15bc0c5e42bea16182c94317913fe862409d904e013ad06dc1c9f06dc1c1f054542ef2196118bc8630430c833dc330415150cb086814342a1a080d0c0d97036a906882a2a19611a4e8696434101a201b2e0dae08260198119ee18c2092a87da093b049547ff83ebc24ec1259131e04ca129d04954829865886ef21bc11b6c06de039e81ca0200417720c8217d2197c1276092a8658449b866082a2a33dc187e18c60a8a8cf60c6106200c630927424a2121808f220ba1b2e86821aed06840d9904ec09fd045608150db61bcd0bcf420521b210d10343e096017760c40317a1cfc100220650401436e81bc0105c8485124f0dd6037a01ca0119c8466424b217710bba84be0259094e86bb21a0835cc114014fe253a1b6c1b6a1b2e317a080286dd03780249d09288485023c082e82a2a283827ec15150c460a6609ed094e422c082e82a2a2a38142c287a092c8659437a037bc1c3e0e7e0801015710a82054204a72333d08a008ee02e70967832ca19f819fe333e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17333 21428 == neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17333 21428 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 77, 79, 90, 110, 113, 145, 168, 193, 206, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b55 b56 b72 b84 b96 b103 b106 b124
