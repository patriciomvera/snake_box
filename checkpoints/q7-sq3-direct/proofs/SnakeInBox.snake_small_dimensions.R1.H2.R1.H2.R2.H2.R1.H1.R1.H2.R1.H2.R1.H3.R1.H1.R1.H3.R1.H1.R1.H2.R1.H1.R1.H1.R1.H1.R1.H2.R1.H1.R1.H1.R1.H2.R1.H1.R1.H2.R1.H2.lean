import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715094462601)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 101715094446217)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 91882494582086001678942224)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322647)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 127007486173319) (leaf 137221566992417901101244610))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 44535120453701)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 44535120437257)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 131406606491847)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4210959))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4358437) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4227377) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (leaf 131955623329876)) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff1529109ec054c02a684969a92885902a5e039b80e720e7b073f03a180e8a0e8e47478389809f80e776a53874087ff1529109ec054c02a6849697446d49442c814cc813ee0ffb039901d941e3c07c803ec03f981fec07a843f1228d80bd0310fa87f5328699683ff81ffe549e15a78744aa4e0ad46931c3ffca932d332487b0ffe07ff81fe109a0125aa6fd0ffe07ff952340ff087445d11890f699454cc0a78c546a2a40151f50a9453286996951791ffc5332078f81f26a30c3ff80fb2d3321cff0ffe2a37039b80e72073a073d81cf81cfc0e86074381d140e8c0e8e47478389aa25c3ff8a66407c907fbd46787ff01ff9a6641d221ffc545e699901ff81e3e07d9a87d545f42a6d37eaa26543e87ff039b80e72073a073d81cf81cfc0e7f074303a1c0e8a0746074723a3c0e900e2603281512d0a954dfaa786074255a894c1124b484fc051b039dd0b24074042f4103b071dd4d7e1ffc533207fd81cc80eca0f1e03e401f601fcc0fe707fb14f0c0fdad3cc69bf213d80a90125a44fb813e8146c07a847afaad44a83c885603f1216580aac05e82076110e056754f64a7e884662a09234f90d448d3f06a301ad80de00d76229705b582b495014092886b9469f81ab00d5c06b60240b501c089211320802841c0899040147ff011b8128c082742daa164808280532030e81bc977b88d460309035bc0f70846109030401462ba3ff80ad2048046b7235bda6b686a106a3018f80d5a06d206af81bc80b6c86410226216480892841d020e014240f7084c42275217a03f154f491ade8d4606af81bc80b6c8937089904814a63a12601bcc86a40358044c87ff03bbd942a8a370597027ea5fcc3ff80eccd3321cdf0ffe29c8b4cc81ff6073203b283c780f9007d807f314ec41ddeca15451b827e8980cd3284597a7afa9d521ad91ade8d3f06a301bc856a2eeb60ad2539b085294cb9090286b94230011881a7e06ac03570ad44a608844c44fb8449869f21a891a7e0d460378035d80e182b5107ff0f4fc3f443ff81cdc0739073d839f81d0c0745074723a3c1c4c5381039c32e45146e09fb1f49cc06847314df513f62b51a6510c57473b228d856a2530469ab2152013ec04fc063714d190e788e7742d314d6ca6ca8d3e4351234fc1a8c06f006bb016d516bc12520e80b85a207614d7510ac2ad10593910e221bd4cb990a81d060d6c8d6f469f835182112a08618aed30442a4013f0a68c85a602d2831ed1c2c870e469f81a980de006bc02daa77d424a416d90de086f14379234fc0d420d46069f01ae40d5a0d7b06b794cb910ac07405c2d14ccc09288b275d69046090a504fe057b53289d0f8d4ba99449ccc200c3ff81ffe0ff747f7a2bd83a342dbd18ae8ffe07ff94c110b8c0b8e05c782f780c780c7a072f81cc41d8c076403c681f181f5c07f107fba3fbd0e8c865004ab842d91bfe8d3f069f14c1c0f3cc40c077724294841cda8c1ddccc9c0fc30fff2972a153887b652f303fd01d841e2e07c403ea83f7c0e88d2635e4729e81129c04a897550ffe04ab914c91cdc0739073d839f81d0c0e8e4747838980e808b2f051bcb93a71c14814a4c6d20b2924b49500ca052d0296ca1e041ef44ad81e5d52d52969a1d64a59a39fe0e9a52cd0e754ad82548a3a7a966c1e281f4e4ad80f3952644200a2dbda4108a9f055302a9c0aa80555039203abc0f040f7707d303ebc1f6e05c202e201e610f9cd27e442b14a30a51c8b3602cc811f00fa08a3602f4115f40aac38ee0d6e110dd3122303447cfb10e07c4a0f4743d92295ca5368446121a234fc1b8c0ae645b3aebe824a21ae50d788d3f035301bb40de006f906ff81c380bdc468f42fc8605a4eb847124f8424ec122e4dbf4241216640fa08a3602f40487c0aac19a102b2ac0d1a4d8245a0904d2692931335cd1276059903e8228d80bd0121f02ab0e3b833421891181a29d08122caa7a445b01104157465f60a2805e8269583d5da3803e7ea4ad4976971548be1ffe5253292b1497497141dd6a4165249692a128c90ca0440c03cc5208877b3103076b54930200c100511cc522f6905949250ca0524842088104895b038de1ffd48aaa4608a9f039203abc0f040f7707d303ebc0f3087ce691681ec90a3010f064e0216640fa0855602f40487c60689adc0e0b26245f12d4822587c3ffc1e2f37921ffc520b291483c7e6ec4100516ded208454f82a9c0aa80724075781e081eee0faf07db81e610f9cd20e452b843c1938088bf022302279241a86ae45b3834fc1b8c0ae61f3f0f47427c028d9e87c2dbd0b9005c995b34da503c212b603ccc100516de8ffe07ff81340a0108a9f0553815500b940724039303abc0eb2078207bb83de81f4c0fa703eaa3ebc0fb28fb703ee01030103e05c202e2039fd0ca0500b2808221b80f9cd08645e3017b0a24cd1ac28ed23e7d8678907f1b8d51d4452b843c1938088bf02ccd172a8e9214b28e5c15a4092886b9469f81ab00d5c0449113d49c0445f816641f3ed1b228de02a79a380053a68db2440233b42ffc089c8ae7560906ae836ca36d91a7e0d4606b3835bd3bdc315d18dc05ad182405b486d721b611a7e0d460a58a1ad4239545a10a800541053b829eca2ce8917024a927010a5808bf02cc945c81e8e844e462ba1ab91abc8d5f435821ac51a7e06a106a301a900d4c0e160369037e81ade0db70703011f9153c8a1e0537112b0141c8508463da48350964060d1755818f808800c0745fb145d50ca40cde0697013910c4285f577cb0c56434d0db26807c12f0088c089e4906a3579169c06a1036901c100c2c1426a2ba044e435721ac11a7e06a4035c81af81b6e0494446f1932848b927010a5808bf02cc81f410aac0f9f422722db918ae86ae46af2357d0d608d3f0350835180d480dc6070b01b481ade06c506db82b9908fc8a9e45ab02d9c0c940466028802878241a8c7b426c21421088c063e0259018341e8ed12c42dc017d44f26a7a44c7d8d2e85b72ef9424d68c47455d0ae6069741ec90a3250902890a420e871544219380859903e821848389e861d0623a11b014cc0d2e4329033bc0a1a89872884811391abc8d5f4350835180d8206c504c304d8a87ebc1a824a21ae50d748d3f035081ac80d6c06b40239052b52a8611fa18ae86ae46af2357d0d608d3f0350835180d480d67035c838580e080e1f06b7837980928c9c0429701664185e0472023f212681f3e85b442d69587862bb4335089c86ae46af21ac11a7e06a1035201ae41b1c0e160365036dc0928852e054f229b80a6a0c7b44ddcd2d87a3a293c089c86ae46af2357d0d608d3f0350835180d4806b906e3038580d820dfa03820387c1ade06c506db81251130c04d84265142c913dc3d5e18aec9c042cc81f41185e055603090713d35b84bb1148403e7d8cec0ae666bd82d5818f6863e052f93498153c86444288017d008fc845602c0b424409c8a7a442b6030dc157448eea1181002127649f54e27816643e8425bc097004095df282aec11ae49aea02a8599059b01f410aac506203d9214640c241083062ba18150c08902402fa02fd809b489b644c3812c820fc8d3f070b141981e8e84e804e7817e4113c8c7b4358219253e64293c6e0c180825d8a7a4a82a0420c0c0a860448120136920fe1027062ba1b081c2c099f45ff013c8ad6d40ac0c0a8604481201369136c84ca025e0f088a0784b2d483f223780a6c0d3f0da381ae40d7c0da7037f09f846d560a264afba77c8296022fca0600a9e436d236d90d420d460369035bc0a108a1f08fd05100287011f90a10b3ce1add0569038021c050e048e064350835180d4806a6035681b141b6e06b1026d226d9113c84bc0224a245c0a58124642880a9ea6b992700965a049448538605a71c8771862b233180d344b2f93c10514028f130183b8c10051ffc0fff27f1a104410ee0e27438a81c640e440725039601cb90e600e66439b0eb050ca006ae46afa1ac51a7e0d46035301bd00d8a0e0608dd018151c9ecfe6428a01478969038ba7776cc9c04370e2e87ff015a49cac4e666773839b81cde0739039d039ec0e7c0e7e074303a1c0e8a0e8e474781d201c4c0740677513bad9e162e8b27c922f180bd405ec08dd2c0080de886f5437b32a901a7e06a106a301ab80d6c0d7a06c381b641bfe06b406d7836f81b8e0d76037081c307d68849442b40622508f007414200b3e6d11be082742b013e8d0bfc05ad0ae5040154df2428814be0a9e449d21440083a13620802847242140b0cd15ce94fc42d682ffc126c9e6208028b6f5dfc93d0c9ee08dff4380a34fc1a8c0d67037a035bc0d8a0b9649b601369136c84cd13ae212f8107c097a073d2120508fc8e77428a8293c0b3207424239224ec122e370655df0605430233d451a7e06ae06c381b640de006fc026d2eeed0dea86f64350835181b5e0d76038610b559646b85926bd82ffc4f864d76054f216d1128e0494429d21440c44c37780de80e161c440f168777691b6036221b150d420d462552037e81b6cf00616de85c02788234fc0de806fe070b13ce42db44aa49e4b0401438021c051c0c86a106a301a981acc0d6f036281ac409b489b644bf825f8104e884f0240211f93204550e18ae85690302a1811711042d55ddda2fbc47d6060242cc81b110d8a8648032481a841a8c05b44377036d895f416aa16de8d8706ff826d90bac181616de8c57469f21a810d4486a5469f81a841a8c06a6036c81bc00df80dff06ef837f80e180def08dd0ec007ba20605430228fac780285c00301219200c9205b4454f21270c9b5327039c414500a3c4b480e710b6f462ba3ff89cea85c9030301828182c060c063b031dc0e680ecf03b481e441f2c0fb603fa81ff00b820b870637818e80ffcce78673d83f1d99380779428f021b80b324e8045e3041fc0ad20d3e06b381ae41b1c0da706d7036fc1b8c06f4037f015a0145e04015c7701fa9210635814884083681abc8d5f4350835181a9e0d7b036081b281b7606ee06fd035bc0d8a4e88273f8209d9d3a049442d715ee8200a245c9d168b560a4ea157015ce8c0605ff826ec0a744049054f244d80a58047e44c30213c26c416d12d72049a08fd04004200a102808280409455d8507116aca19e0ad32b5a08028d3e06d384f50413c15a4147c05ec96274dfb03bcb32707e3d2c3d9b4a07de072703c1c1ef6075a07e301f341d6c0fbe03df01e106d464e390ee50fff03fc81fe80e5a076003b083c581e2e0f8703e201f501fbc0fdf03a22da8c9c721dd61ffe101365b2038590e188d3f06a301ab80d444e4903b083c5c6b021d121ffc065007fd81cc80eca0766078f03c7c0f9007c903ec03f981fce0e8e5b5183bbd146f2fe608028ffe02c8137a19be8ce2c441301c681e3e8f26039d219426fac3ff89c4207fe073301d980f9207d907f383a396d4605951ddf0650270a21c980eb20f7a07d381f701cfe87ce670b016503b8c147810dd36c69c06849204930389d0e6c3ac1435721ac10d628d3f035201a980de80e1606f30381823750b567d288c5766faa31d818ee076926fd816543bcc147810dc49f50f95042408a4c12529b4b36ae1ffe07fa039701d841e2e07c403ea83f7c0e88b6a303baa1650dea43ffc9b784de325c51134c79d537610ca04ddb439301d641ef40fa726ea8e7fa56c039d91c6f36fa1ffc07fe03ecca1a8200a2dbd9b7c8a9f055302a9c0aa80555039203abc0f040f7707d303ebc1f6e07dc02e1017100f30c40c03b8b275c93bb27c295b007a09b61040147ff03ffc104c071a078ba3c7d1e4c073a4328136943c2535ce6965367c95b00e9e267c0165476bc1ef81f7c0eb603c20da8c0b2a1dca9b3a852003aa81e000f844d9e256c0796a5890f7ea6caa1d601e0c07bc03e91365996243e7a95b03cbe9b1a889f074b81d500ebc4d8e65890eb7a56c074e8200a2dbd9a4684ac04af812c00962071803a681e040f12078a03c701e48103c0b8602e282c9e6bc4315d18dc05fe5ffb4d2926b90ef6862ba15a40c8417ea122f2b7e0c400a3602f401e199a8a0c575c770487c886ec43803be335710d7286bc469f81a980df2070e02f7018150c0885f959db0c5742b4935210bdc86f9437d234fc0d4206de06df837181c2c06ca02b0015a015ccc33c02d6812519a5a31ee0c088bff26958efb862ba15a41bfe8700469f81a840d7206de06df837181c2c06ca02b40158071dc121f219e0e225886e849442d6910e018f6877c42fcc049a4e010f09e2689d09746534910a3c086e4f690cde4c4a8cdfa64e0ed6a68021c500e420e572680b340914744d0a55f608f25974a0d3e435121a951a7e0d460353037fc0e180def0302a18110be80bf611f5bbca93dc8ef8c210606054302217d017ec2b43779539d70e514ad81c6d4c9b256c03cec0ef40f3703ce03cb81d3d33d643c62273428c8795a64ea239899404ce2428a01518151e2e085139a245c4d1208fb02cc844200f3490832337119d88d1016d2998cbdea6666a429508640d3e435021a890d4a8d3f0350835180d4c0dff070f036f81b8e0d76037081c301bde41c650204cb548400166420fe06b9226fa177a65a0a04021064cb542cc932dc997012140302a181179309117469f838588d651b4238a41bd94d129c02938086ca214a8d3e435021a891a7e06a106a301b640de006fc06ff8377c1aec10eb62782245c18ae98f645b3214b884ccacbc56cc10a58cb94a32451bcb48820022db909a04c614256812b812bc074c077f81e20962435ac25d283bdd98ec4c861abf0e2586b10b4dc26220604851d01df9149e044e51e4a34f90d4486a5469f835180d4c0dff0386037bc0c0acc690c0906ae4358b2dd51a7e06a6051d01bd01c2c0e0603bf218150c088a4f02fa02fd847d60efa44f7014c809c2913209dd0b27262c131410eac0f86109883b7d970e851498150b3a075f81fc84f64b896428a0147896821dd2989a8ebe258907e5a60e0da8c6b584c46428a12e2496223b9a6afc4b75980f4c280a72a2dbd47928866069f21a810d4486a5469f81a841a8c06a606c381b640df80d860386037bc7802a3eb02e00175809b2b7f744cfa245c98432f3a1bbc8ddf469f81a840db24b23435023c9824a214d829ca8435043337f88200a2298114e0ec7260581d290a3c086e0841811f90d6c86b8469f81a900de806c608dd3bf0851bcb729abf12dd49664393397a34c0465c787e187ff92ffc97f2876165cb8eb687ff03ffc1c4e872e473332e24727c3ff81ffe4be965cb83fb80ff08f1703e201f541fbe074465f5090f496e4854e791d0bc696691bd447ff12f750a9c10134328038591fec0e8e469f92bc84f5e41fa1ffc4bda03eccba883e701ef81f7c4bd553d7874083c201d0112ae4b121f75044e55f60d3725d1c2dbd18aeb4dc1ac4218119732044e51e4a21981a7c86a04352a34fc0d4206a6036a81b640df80ddf06ff037bc7802a3eb02e0018096fee8649048b85a0854f41a351a3c8652032a834b81a6e26d5231d0494537f86f687472255c4f5f2c3e77c6bdd1479323c9421a821981a7c86a05ee8834fc0d4206fc06efbd0c83862d369426c3ff897260e8e44abcb90a5c481d15e27d103073b4ad465c3c3ff81ffe0ff747f7b2e243a343ffe5ac4255c15ec0ffe07ff92dc917bc0730076381e381f1c0faf03f903fd90ff80fee43a2a13f80ca04b7365890fce83572e870ab8d103079dc3ff81ffe4b5242a68404d1c2c870c469f835180d5c06a225b021f550ca01f661ffc0fff03ff219403fd43ffc96ae8650039701d841e2e07445ac09103079d43ff81ccc0766078f9285874743ff81ffe4b4803ff01f641fee07f847473285513f52c3e968a440c079fbc5084fd82cbc96828fb7789f4b37259b218180e6a076803c901fd81ff40e8f658907e987cbbc4f9ca22dbb07288b8ee47dd217b436ca6ad1cf3c425516ae18da0ad20494435ca34fc0d5806ae06c382279136c84e808930b6f462ba361c0df809b65ddda17580dea86f64350835181bbe070c1e00a17e4139e468e958e18a26b583af11d80358187ff03fec0e640e6603b281d981e3c0f1f03e401f240fb00fe607f383fd81d1cca1a42680da8c1ddecaf142c84af9824e0a9e851b92bcd7288a3ee4657adbba14943ff83f143ffa520c3ff80fc48a37059792b940b6a86f046f3234fc0d480d3e0358358185ab0e51110ac23ee49d52158a14942dbd956885c802e481d21808e1faa0f40c40c24b4c59a883f234fc1a7c0dae06df837180dfc05680841811391abc86a10813840901bf44efa1c1e87084384a1c291a7e06a106a301a901a7c0dae06df837180dfc0dfa06db01c040d8c23c902b413be87ff01880951e0e6e039c81ce81cf60e7e073f81d141d1c8e8f071312a4595481df50b6b06f04379237991a7e0d460352034f80de806c50381046e80c0abbbb442b0ba2c0e708740451b82cbdcf3439d98819285e0ad24a5702daa1bc10de48de6469f835180d480d3e036f036fc1b8c06c50358129bc94e20568253cb10301dec40470f35040145b7b29c9103c05c502b010cf03c347caa5194100594d62dbe08028b6f64fa929a5154e055493b1040145b7ad6050958095f025801c601d2e0780078301e240f1c0792076b21361146e08561e2e878487ff016b894700ffb039901d941e3c0f1f03e401f600fb20fe607fb12869942836a303f6a3bbd0b240a37251f8113910ac39440fc506ae4358234fc0d480db706f3127cc2db43e7c9462078610db928c988181e6a8b343b5e08028b6f64fa928750958095f025801c601d2e0780078301e240f1c0792076b228dc0b2a27b4442b0e5103c24e2580b6ca1b16d230ffe079f3285491f1166a6b020ffe93ed0c5744a382d78128c49fe063da16940b6c86f04378a37991bce8d3f035081a900d4c06be035681ac00db8044e53dc3d9e87ff01c3121248d46171001a881ddea3c922060f3e8437071dca56c315d21128947434705b642daa3e7d0b5c05ad024a242890d72c85406a3034fc79e20df606ff818150c4017ba18ac869a034f319d8378234fc0d720dc6024a30cf07cfc245c936407ce64e0214500a8c0a8f028e028ec0bd01f864378a37990d4206a406eb01ac0113c912e022301f411e8e85967a4511c164dc235bd904a0d4606db01bc87d3416da298e848146f3212600d4806b0113d085603e7228d8931a8a3b051f81ec90bd00f9f64d2016d90b4405a60f9187d0862ba1bc10de286f246f3234fc0d420d460352038581bac0df60381017b80c08860545ff817f81eae8c7b574630bb00b2c1f4292e086f04378a37991bce8d3f035081a900d4c0e1606eb037e80d600702036e017a092e4c08424bba2d3892e605910fa10c57463dabff10c92bad608c0161a81083d221e8f05b6449b890d11a7e06b9070b0f4fc7cfc2dbd18ae8ffe247c218180c140c160306031d818ee0734039b03b3c0ed2079107cb03ed80fea07fc02e082e1c18de07fe43a4314c10ca0491a24983252d3e5442a23e5405b5451b0f0a0926490a5469f21a891a7e0d46035601ab80db206f906ff8383c1aec0629024a217b87b3c89470302a2a7909d2113621201d0d295b056903f7324943e5442d942db234fc0b548d3e03772429489a47ca80b6c85a2049b828d8923a21b8621c90a5851d81ee90bd07c8e0b20059903f721558146c05e8181a315f435b818911c77110dd0fd4be25221c01ee90f528a3b052b923f9117e05084368a1b491a7e06a1069f03578f92511b8089c86ae4af7234fc0b5c66aa08028ffe2446a104010ee043e043f021fc092409260713a1c540e320722039281cb00e600e66439a82058081a048d1d60a19407e4086ae46af2357d0d6086b145e3034fc0d420d46035201a981b3c06de06e301bd01c2c0d66036501b480ddc0e1f06b7836dc1bcc0e060727a28d8916e859002cc839598afa38ee221bb10e00e528e3a6347aab1d14bd1e1a18ae856902db216d50b4448a5072b216a99142855602cb115f40c840c87042b0275c159cc4381c750c5742d2831ed0b5a1ca616de8c5742b4839590b54864206438190467dc0b9645d39224d14761f231c7f0a9e4240a120108ca8a0f450f050087ff122192026865003b303a395c7e424a90fc487b43ab012380e7c8a361e14083690bdc3afc1d0e9f2a4f650ffe2394039b81cde0739073d839f81d0c0745074723a3c1c4c45305fc0a2f1890a0859903a0b214d164e0a361c7709d0890a84860024a32155801411800b4c05b6437821bc51a7e06a106e7035ec0af8389341493c287d6b403118af0b278e5705691d3733e783a1215580b22472b639c028d88afa47c51801120780e829adc1c770c0d131222a7a53a1110dd7c4a055c055d039e914760a57241289e507d14c7f8424a211581a7e0d774cbea1b240de00dff03520110079e206c80603a275d17fe26ee0d6c8d6f469f835180d720e1603793d3f83a0a6b7071dc30344cd08624454f4a742221ba10507c4a055c055d039e914760a5723edb2008900086f4469f81b240db206f0037c83878153cc7888f3b0dff469fc7f8a3f6216b48fe447f8469f81b240df20e1e8f17056906df837180ad00ae745ffc787837821bc51a7e06a1070b0387e3c351f950de086f1469f81a84776c8e1f67db05b445a70eed91a7e06c9036c81be41c3c0a9e63c4478b824a31a7c0d728d76435e234fc1a8c06a60cdaa1b440dda06f006ff838781b3e06f60387011e00a0047862347a86042da415a410ac05654567215700e829adc181a262448ec4be25023e023ec1cf48a5723bba34fc0d9206d9037801be41bfe0e1e054f31e208f3a3eb5435d235d91aee86bc4350835180d4806a606e381bd80dc4070e23c316b1862ba15a48f1686f5437b2b0cd0d420d4605b38371c0dc2070c02b4031ed28aa85f919f482fe977f4315d8f06478674e70538137f073c862ba16b416cf10a616de8569070ba1c350d4206a406e381b200dc405680a2aa2fe9d33c2dbd18ae856906df837180de80e1602b402b9d15cc8bfa02ff02d9c172c8c7b45d381748508c85094388235186d34100535b830344c48810507c4a0e7a451d8295c8e9488bf23a7a34fc1a7c06b9070b0209d7a7e84255d1b040146ab01ad80870842511ff05691f5aa1ae51aee8d3f035201ab00d9206d90378037fc0d90088f054f2f3c413ae8c07427889bb859b028fc2320a83218198b885601406f442db234fc0d6c452e5f60bec5873ba13e0146cc6ea8baa45306319919708ccabf81634b91b4c8b38859002cc91c3d147616b0084191c510deca68906a3035d90bbd137c230ca177435cb1b5c35d51bfc146c3d211e140954d09289083069f81ae91aec86fc0350835181bbe06f60c7b11868200a2dbd122e110813449137d151e051c047b023e8320486ae46af21ac51a7e06a10353034f80d5006b9036101b781bbc0e1606a7837e81c0c42680906a2d3821dcaffc59f602ff8172c8abf026702e9c174c083f4f2b0d3f035081bf01bbe63da8d5646d042ccc59b85b7a315d8d588917029701118113c86ae46af21ac10d628d3f035081a900d4c06f4070b01c481af606ca06db838184ce20c0742e8817e4172c8c7b42ef11ac423b046120a2805461381244d8262a325a785286ca147621e3452b85ac0210605990878222fc088c26890906a2d9c8c3410050928c4b3035ca209d1a7e08df03571ad488840420c21000a361e9089c090b32468c21e10c5742b4816aa276519b88cec05b4626fa15a4151e051c047b023e8089c920d43572357d08880d3f06a3036fc1b8c0df602b4076350ae25156126e0b4e044f243b91abc85fe0350837e97fe415a4089c852e0357234fc1b7e0dc61d21215a1d3843ff81ff6073203b283c780f9007d807f303fda32d42cd8147f14a61ffc0569051b017a0164e3d2121490487c4e84443743f4310e0221007a8422721ab91abc8d3f035081ae41b7e0dc6070b035ec0928bd3f42b4011180b3207ed42ab0c0d135b8189102b2af8940ab807b8445f94fc862ba3ff80ad20856021a010c8214a8d3e435021a891a8e86a5469f81a841a8c06a40353035e80db206f0037e037fc1c3c0dbe06e38377c1aec06e1038601ba41bde056802be117bc1ff6073203b283c780f9007d807f303fd8146c05e8059390a48243e443743f4310e07a7e87a842cc811f011f607ed5f5aa1558122e052e022301595153c893a42ae02d9c214486490ae53f81483884640178c10eb451b11799122e3c2889e10c57424a263d916cc852e063701928153c8a3b047d823dc44e6a0ae077f01f01164e0556361d040145b7a3ff8113e08a6022a01c500e98075503ac03af81d8e076643b40f9417c448bc602c801664166c0eb6475da1d710aac0a3622be8e3b835b81891181a2705954f4a7421f12910e00ab80ea643a8228ec14ae45a2469f81b440df20dff0703814210ba405ee430b217e59f7415a41b7e0dc602b402b9d17feeb2643c60a3644530ffe03b503bbd0ee80edf03b881de40ee00778076f01d240eec0ee7071701d280e7087160328114c115ec3f8145e31150910ac4556059391564146c457b8a750b6e621b0c568773315b80928ba64218d90c700d728d3f21be22a3c0a8a2ff1168605b48200b011d0b5c45664378234fc5858840a50cf040142da315811a7e388944272867862ba35580d5c0dd7201f0167186a410e60a2c453a5d568ee6848b828d8164e453a42231152d8a9a0ee65d32044d86278a07c226c315d0c400ee65d3210c6c863805b642daa2d39d284420023200a36229e2245c164f14e6164e300221e13d220ed938ee090f910dd88700ee643b6214b9d27c255812ae1ce20ee4c52c0e8114c70e86848087ff09ebc8a4a1f8a3e54109010bba888c2db419401e0e452007bd83f1df09c63e0166c0e4e07bd81f801f8c07cd07e3828d87be08bc6227724295086408fb023e034f90d4086a24352a34fc0d420d46035301ab81af406d9037681bc00df80dff070f036f81b8e0ddf06ff035d80dc2070c06f7841c421be8b6722782245c84d018f64297093a824a2251d7104f48489ce43c218f685ad0b69061204b3081c04d3412544d1244df42a302a3c0a380a3b0fc08f6685b7a315d2106107e469f837786264118645b321920180e85d123b30ffe07ff83fb80ff087f903fd01cb40e5c076003b083c581f0e07c403ea01f541fbc0fdf03a221dd5095444b54809a38590e188d3f06a301ab80d4410a513df87e687ff890f6254434f90d448d3f06a301b641aec37ae153d0c57453702878430231ee791c8bc61e309125d10ac3d21224d212548938442a451d84a053ca43ffc0b211266785086ca1f7eb8ee4e850fff07dfa3ffc88bc859013a2a140414764471448b822fc0a5838ee090f910dd887020da07a722a79088c4428623f242954de286454e43089e4906a1ab91abc8b06069f81a840d720d9e070b01b481c3e43064f390fff03f3286c90ad210a5421a010c81a7c86a04351234fc0d420d4606df0371c1aec06e1024a215a2223c3ffc0ad244451e14086c9214a84340219034f90d4086a2469f81a841a8c0dbe06e3835d80dc20b27024a215a04e8a87e661362251d563c3ffc122e0495221522c9c71dc121f221bb10e01e9c84461386290d469f413e185d4705982c419f119f68652065701a340d3406981b7b8c66d0c4a992d030827ed87ffbc5e8f4b8c7b862ba15a4117e2689022311068089c90a5469f234fc1af406c90376837fe2084315d0ad20d5e4358a1a840d4c0d7b036501bb81c0c093a5338816a10c84301e1ffc0fff04730146887b0854e02a610fc41fdc07f843fc81fe80e5a0760078b03c5c1f0e07c403ea01f541fbc0fdf03a2290f8791c8bc621ee0fbf87ff0255c1cdc0739039d039ec0e7c0e7e073f83a181d0e074503a303a391d1e074807130ad447f028bc603a0210c202443ffc1c4e89570e5d43ce443b81c540e320722039281cb00e60073521548e4f8200212091ffc0fff2187a1014080c080e0244012241c4c8714038c01c840e480e570396a39781cbe0732473381cd009fc0650057b0fd71178c43b142180e4ea1c523939165e4387429702978872887285d568315d0ad2121f21a630d70092886b9435d235dd0d788d3f035081a900d4c06f906ff8371c0dc4070e02b43a6c862ba1ca1808e0494435ca1af11a7e06a6037801c39d6a50ced0b2043861fa00e4ea1c22eab43944487c1c9c872861a630d7074c8431b1d1a0315d0ad206c9037c837fc86c62ff6024a21ae91aec8d774350835180d480dc7037b01b200dc409bb02b40769874d605ee463da17f1d37c2ffc180e844d42fc82738088c26e309290c5742d710d391a7e06ae037801139807c05b45e2c2afe80b4a2db2429c8c7b95930ba3071dc15a40e54859c42ab0375d0dd88565469f835180ab806b906df837181abe05681be3a16b857350c601c9c8b2f1fa02315d0ad2072860238e9908636431c02daaf4fd0b5a06b9435d235d91aee8c7b469f81a841a8c06a4036481be41bfe0dc7037b01b200dc4056874d73a340de1070e435301af1be3c46410de886f6469f835180de00d7603860f4fc39443ffc85fe0fee03fc81d801e2c0f8703ea03f79f3ec315d14dc0536063da12510bf20b4f0c8942f4459d01d780f1007c203e901fc80fec42f542180fbe9e2e8fbea174a2a7c1d5e078207bb83e981f5e0fb77cfb0c5742d2819002c2d0b850a400754077f81ef01f0c0f8e07cbbe7da169a12b01d2e0780078301e240f1c07927cfb0569037681bc00b5416da0c0abe1f0c090ffe215f2227c0e98075503ac03af81d8e076403b321da00ed20e6f432802bd809fc3f8145e30165471dc3c667cad42b6073701ce41cf60e7e074301d141d1ef9f656a20ffe2154219401ff60765078f01f200fb00fe607fb03ff80fc48430787d4216078381654851cc29d430303b3c1f2c0fb603fa81ff1f57c1d680fbc07cd1e3323dec1ffc07e243f003f18851e8bc671dd0ffe07fd83fd9c77413fa13d43ff884ea8bc62143a13f81ff6076585070ffe213c8dbc084fe07c803ec03f981fecf3ca84f48f9607db01fd40ff8f3ca0fc2fe061ffc0ec603b2a3b3dfc0c1d680f9a0fc6212b03dec0fbc07e02112af9e6132c1b64153c8a5702963c32824a21118126ed90608008482573c90891563008ee4477abff8119e0a1604170245909ac8cc645432b018200210080fbc0f7b03f001001848284c802110f9e411dc8cbf4331219480cb0069a034c8dbdc63368625430d3befa11f0f9e4847908ee09f0336e844d3e6526873b9e02350f35911dc8a86065fa19810cc2866243290329c195c0658034d0333c19ae069908c7213510c4a860e12ef04f867c73c650801040045b72b9e4563004d5426a223bd150c082e0204a1945394e865205cf196387ff010c0840489f7027d013f81ff60765078f01f200fb00fe607fb01ea11ebe85941e2d8bc1455a22f0b7be5040045b723ff883d684ad025703a581dfc0f0f03c683c790f223f8145e3013510cd28cd74329032b8198c06611b4c81651b554100116dcc03b60dfa15400aa20eae07bb01f440fac0fae03ed03ed808080b761fb7a2f180b280565433e233e919f6867e43290329c195c0658066301a68199e0661034c019b06d3208ef44772ecf909bc36f718cda189583800a1609a9050212ef0b6e462b306c10c0c0c0e0607818240c620632063303b381ff43f8145e301651f9442db918acc12845ef02f7c0be00c67031a01d880ff805b903168317c7f028bc60200212091ffe05941efc83f390c403ab160ab22aec82d48cbf4330219850cc486520653832b80cb00651066301a041a2c0696066b81a6408128aaf20b9224ec120c4174420b015c10b4405a4457d0e9908108044d42db211180b38849448530dd7826b22a188c7c1209122cbfe24220812d40ae08b470613191a82002925882c6040945578e3fd31e1039a09048651432a2f3a40ca40655034a834b8198e40b05b4c824594e6a309a1ffe056542ab02abc8276249620a30a9e9194c86564653832b80d12068c0343016b0885c11a82688c09a423b21508094c3bc04329019780cd2409b08bd0400465fa19480ca20d070204a2bdc0840046a18b1b026916ac093b1433ac0a4602a0d3f024a2375dd1c410010904c10f422801144121c090f076303b3c100e3f8145e30165008ec8cbf4331219480cb0069a034c846207434b6f7055d0efbc312d03e9178c38994346a34790d208652032a81960197e0cc70657816500904a496207e21210090a04a6740d10b90828be8982412315980fc848a02910291809080486062f018c00b2840ad206ba2abe075c13e1887d03990ca40cef046b0187428641001197e0669033e034b80acac0db026b220b868608b1708ed05420543023b9162e189208008fff0204a1945194c86544657a1948194e0655032c032e8197e067c034001a281a5c068c0663833fc0d200acf02d6102ed0aac0aae09bca2ae883a42db91ffe0565588a02ae8110e107a6058217300c2005a40ae10c474312a2c5dc4a410010804046a055d902510aac409a432901978197e0669069704d1108ec8a8702a1011790c4a850209ad0fff068381a201a2e0af702d6058d85b72624532321912033e233ed0ca40cae033084d11150e05420312a135509ac8b9e7cd306f046f3234fc0d4806b9035837c782412315980908b3b02cf02cf8167e07f103fa812140c5c05941c27a137880d4316343f2a1948197e3956736d040045b721008155e07e55cdb232fd0cc0866143312bc140ca40ca70657019600f5c8651034681a0419ae0cfb034c82ffc54f4855c055d0907516fe844004b7015c109ac85cc7cf9052e4eeb0594728705ae02daa1bc11bcc9108469f81a90585886b0807b3a350803040151eb110887ff03fec0ffc076503e401f601fcc0ff607fb900a601441ae50d788d3f035301bc00e1c05b65d5f85b582c839449fe92165078b604005d130ffe909a23fb24329032fc199c067c03401000c60a8c01644238e8249a24100109048b6e4204a1951195e8655032c0331c19fe06901b4c82b3c11dc88ef42340efa462043fb72043040045b722abc105c096e02b2a23bd0bb83bcc6d33040047ff0ff8508040aaf03f42ff8811ac04c41fc9a2d587fd48652065f819a4734023ba09048cbb066301998112c3699048b22998250c1105a01c10017fb6842204238db446da6e4ca080084094328a19510ca40655065f8331c6d32daaa7f1885941fd921948197e0cce033481a0078b60400424122db909aa84f802a1023bd105c13440204a19510caa0cc7067f89258122cbbe90567824b8092c09774557017342b841944198c0d07034401a346d3238991d130fe7815ee0b6e47ff0f7e40fd0bf9345ab0c57062c6aa7a44b7319e820022db90aac3e7b4330a32b819f60565455d82ae8501c1026080285b5437824421602a8d3f02052c2c82ca0ee78713204d44334a335d0ca40cae0328833180cc2e81e7ede3f5c471781c640e98073944ab83c1d146c3f7542c801651fb94fdcc7ee21daa7bd41e167c201daa08603cf70f0b0e47039281d601eec0e7e44ab81f35146c3f641faea2cbdfb0416407ec007705ef50f9e8473010c079ee3e7a44e61dc2080084825f9fa101410ee0488071321c501cbc0e6704ab839397e960a361fa621651fa4c89cc38b41640146c05e81fa02dba4787a07285c2ca37fd1a7e2ff6758b3a240e390b6e462b2fc81181c0c0f0304818c40c640c66039a83b380ed00e8f44ab83f197e4e85901b78028d87e5207785ef507e9821801881d414fc8511cc051a02180165079ee1fa67c201de27d120e6e0737839ec1d0c07450713828d87d600e775e1e8f7447bb43f1044a7812a424a4fb610b20056903a02fb9c0e8485561c2d01d05243e1adc181a2e3b870b298910e0b237fd0e00aa7a5f12834fc0d42055c073d236fc1b8c06f4070b0387c14ae05681f77a2d9df72c2dbd18ae85b442d6831ed0bf20644430abe2782cc8fb6439c415a40e8485561c2d01d0571dc121f1c2ca9d080aca8dff42ae16b4821839e89121816d90b6a85a21f6781ce10b2a074042183b9184730fa507d8885a603a0212517850094602402e16810acfad60e84874042ab3ec0848bbeaa8200ae1687d643eb4442b0fad5093408ff42128209d0828c0d25d381252600414c709290a3b0f918e7a827c3e959e33232bd71dc865803483ac88200a12510934049c1f4d223fd153cbd3f42128385d0e1886a106a301ad04de8851108e50c57448b82d38093810995feb3e9245938740859787409f482e1683a04bfe97d1a32440e810956039c210c03a0428ec240c100512ae3e211f0e2227c114c045403aa83af81d8e3e50428d0f299f2b42a18312c23bd08b0f38216dc8a8702a10da6577808cc64663a19480caa066906970347809ac84d5431222e7980bc100116dc86510346b36585b723159197e86624329019600d1a069a034c8dbdc4daa319b4312a18d90c3248120b2a08d61dcf0eb2079acab185023040043a52f8890b200599075da3ad90eb88a3602f40155871dc121f0d6e09d08312205654567210250ab83e250753228ec7c6e3d220ea10b6f42b48e16514ae0dff4380234fc0d420dbf06e301bd00da40568028422839175e0b9645fd0ae78309064ad08b862ee7c1a868a7582baf10e530c5742db242702dacf8310b203e17428d01651ef8412097c24890e03a4a28d9139cf840146cf8167bd40a3607bf2273828c22739f000f808146c3e055ef503f387bd8f7a21dbc07760773bdcb83a4af7a875bc23980a343df042180f3dc1d6e0fce7be3067c467da1948195c06510663019846d32f2e21efcf7a21ef6075a03ef01f81ee5c3b791efcbb000852bab39ee5af7741dcea27342c801f790bd03dde5df1af744852cf4883d3423987baa85940fbd06f046f3234fc0d48070278b53dcf5df1a215879ee1f961a7cba317a3f07a6427c01f790bd0cba67a748dff438021c050e048e06469f81a841a8c06a40353034f80d720d8e06cb836780de80706070b01ab41acc06c1036501b480ddc0e1f037601c241b6e0de603588f53511cc3da54841af4fd10ac059079ef3d8d02db216d5210688561ecd8e89d08028569048bae0a9be3a245c7b28908942d281650164c3eee122e3cf50844a1694773c0fbb5d643bae8200a2dbd0b20044e442b0f27d6f8e89171e7a8f5bc0b38bb9e1d640f35913de07ac4537811350832082755c12109816ce1089427aa17e414bc0bfb0322218505cb416607acc8b670844a251c0bf20a5e054f231383224100518ae856902da216a918dc0c870321019047ab48419041b04ec85b7a1190570485460537814d80c5089bb0280030fd13aca18102e004c28841a1005214a077247732f4fd0b203d42448b8eb1447aceaea6f8e076c427c3d0f862ba16d90b6a85ae02d690608302a18117a40a27342c80f49d214a8434069f21a8176003d1f069f81a840de006fc06ef8f42031ec43ae77c63ab307dd217a00f4a84f86375091778613d0e7a3306a24352a35180d4c070c06f7bc3487732eacd17fe38591e8321db50ed8859003b9227bc0bd0c6ea795288567a0f3d08024a263d86dec1136122ef0ca0b2af3ea08028c575d788ebe40bfc05b642daa19080b5c044d420c824dde044f3d179ea3cf643103cda9e713c5c9e2dba269e6a8f35d773ceb2218ae856902db216d50c8405aa4844a34fc376c12090ca28654432901954197e0cc7507736e91e1eb7c78200212096d3209164477a8f2d9f7cebc475f23b00771f3b9e1c773ccb85b7a315d09f009ef03d221eb10bf205f805ff02fedc28c2db9796e36991e5c232fd0cc286624329032b80cb0069a066b81a646dee04d558cda46200c4a8bb777df3ba608010b6e4663219910ca406580334834b80d3804d558cda46396dee0bb708d786259df18eacc7940bc664657a19600d2005951d6438ee82ca8f1700f4884f81dcf0f2557590336e492d04015e1321029e0cceb200904b36e19f1a259c5ffc1c6c09ad0ffe07ff83fb81fde07f843fc81cb40e5c076003b083c581f0e07d407ef01d1178ae8a9602550253809500775424a21ae51aec86bc5e1e834fc1a8c06a606c3837fc0d4406f60387028dc0c0a98a91e3103ce978c83efe6d52100271dc10260bd00b2f785523c977770fff1b51828d879d48f183db41651ca24c059773ce2660de80e167869240808030fff1e2303ce96d460775451b86f51165e394451f721945195e8652032c034b80d2035ef50170fff1e17af0c510ac0432051b01dd51f7e859473d106b946bb21af11a7e0d460353037fc0dec070e0302aeef4302415a5d5b43ffde16cf0a140843ffc78583ab30fcd0fff1e1287e68218324e828a01518151eb822605212520802baf11d802b7985b7a315d5d56864002ea037ed0c2c8d460e0b0446113d0569024a21ae51aec86bc469f835180d4c06ac0357037fc0dec070e044f218150c08bbbd08930c5757faa31ed75e23af4470b2e8c5c2cc315d0ad205fa53e181908153c85b444a398f68707a1c250e148d3f06a301a900de8070103630eeec302c2db918ac868d034d02dfd0c1c18da0800848244578116480dc2db92648315a210606054302241f91a7e06f4070b3bbd82002ef410ca40d2e06232dbdd1a6c8d374653819540cf00654779b04004328833bc34be1026198e931f16ff04004241210f010f4087b038e238f91c768a4f029936d785438da65563c189616de9bd018af0b6f426d226d967cc05d6172d0c5742b4836fc1b8c0e1602b4031ed0bfc15ca71dceeaa0b6c85b542d31b488200266846d323ba404772e3fd410432fd0cc48652032c01a680d32666e0800868d468f21a416da28652032a8196008d40cbf0663832bc71fe10260e80b85a72873b865c2caebb01bfe85b4469f816b80d723adb6f8f3adb1d9da1050768606054302217d017ec0bff1ac08ecf80800848247ff03ffc768c3b411dab81e910f32875a07e301f780fc004f81d5a22f387590868d468f21a416da28652032a81960197e0cf6034001a08198e0cff065782bbc159e040959ba8233848b4ed510e9cb63e1d3f3b4f42f40dbc01e760f37710d3b4d5c278f3785b72315975628c0e0607818240c62ea0a0f448f7b5b1f07968200a8f58841c3c1d0ef4b63e1def0f2f43e6ad8f87a34100516de8c5742b48209d089a844e5d17221380b5a3b1846ffa1c010e02baba469f81a841a8c0937049b036fc1b8c06f4070b0387c0dd805b642b4031ed0b38a79945fd02e5917de06140c8905691c44218151a7e06ac06dd01ba81bae06fc0224a829c5d560937024c016d90b38858842be21ba10dd28d46035201c301bdc62a61a7c86a24352a34fc1a8c06a606ffb69b8378237991a7e06a403813888862ba15a40b5aeafa0d5c86b1469f81a981c0ce2220ad236e91c2ca37fd0e028d3f06a3034f80d720dbf06e3038581aae3ac102b40eb456b02874c03aa8227c0eb00ebe076381da1d69431ed0b5a16d672883ada18aeba714200a2d38758a88170207010e42274ba303a8c2db90bc80bce16ff04944841a16b849e4b0b20802843e089b05a574a10c7b470b234fc0d58982e0ad20700435081ab5305c1ab00d5c982e66dccf3621063a30089d394347a7a3ced09f0cd26080285691d448ea65232086f4437aa1bd921008d3f0350835180d5c0dbe06e381b845fec0568024a216b9604c10050ad238595b74837fd21068d3f036f036fc1b8c056817fb012510b5c388944272ac7835ca35d91a7e0d4606ff81bd82320e166740ab66b0623a34b90d328652032c01944198c06621d3a01ee5147427401e7f365c6cdf0c7b45a705b4863da17f80b5a15d2080284195fef235518f70b6f42fc8515567dc0bff05cb226eced3415a40d5c8d5e46afa1ac51a7e06a106a301a980d720dbf06e301bd00d940df60703012510ad004461338945582d68c7b8884042002106044e43572357d1a7e0d46035c8e9090dd8049442d6ba38862ba1ae41c2c044e424a231ed1abc8b4e0f4ba1a8470fc16d10b6a85a60b3923d6089d044d469f81118cd5434fc6ffc1ab91a7ee2220802884e16162afe858660d3f06ff98a9883e844d849d8245d888413e192243ff81ffe07f8427f074487ff0389d09fc399a1a7e0d3e47930cbf4330a19890ca40cae032c01a340d340cfb034c8dbdc0aca8625431222ab80cd0066c728536994e99391c9b4c8e7cc20042db918acb9f246070303c0c64366b1cfe22f19b6441001188e8d2e434ca19480cb0065106630198871fead8273cc8e4607c301cf942f686d9469f834f873ce0f2e42f4394391e49a63824123159719c3944459d81678167c0b3f0242818b81d0c87e55ceb217a01e6eb57e72670b6e5cab0e3ac1e6eb84f426f0e6d9197e86604330a19895e0a06520653832b80cb007ae43468c58d0d020cfb034c82ffc72bc8aaf02ae02ae8483a8b7f4220015c10b98646a08008ffe1ccfa1a350d20a78f4329019600cd2067c03400349c1a5c0caf153d210250ac239a205f70a0542b8425b872f6854209ad0b6e5cb9219480ca2068818b1a2abc731e2a7a42c6219f9186e065805bfa19b012dce5ce08008b6e455d02dfd12dc397343352335d194e0cae034081a6072f68a87031221895162e05cc023b210542b84100116dc88ef447721054162e057042e60c479c8904d685b7219a40cf8068006970e1380f5c8bff1caf215701574241d45bfa1100155c057042e6017340c4a8a8609ad0b6e553d21595194c8aae065382dfd0d124db608008b6e42010c571157631634344a1948194e0cbf033e034b80d1c134442b2a2a1c155c27480c4938ea1c9fb91185b723159711e2dfe16dc8abb023504ce56da236d305570155816fe8af7061b8498458f4d6b1b50c120916dcb91c09a2232fd0cc2af050329032b8196e0cbb0344033ec0aca8aae02ab02dfd15ee04c818ae210910940225e16dc85421b4ca33190ca40669033e013550aca84c83c4908d65023040045b72e3b808128aaf099ca2ae871fc8652066301a340d340b7f5b7b8e3fd0cc48658034cb8ef98000482824122db9197e0d2e17ff09258122c8cc74332219540cb00d1e034e02dfd6dee27b3231d065156b82ad14c47cd6b1c6d410010904b8d01af7a1a351a3c86905b68a19480caa06580234032fc198e0caf1a4e091685b7a315d6afc358843022da846c7885f802fc8e280a72cd7bd08d4db460802843e043f8389d0e58040d0226a1ab91abe86b1469f835180d4c06de06e301bd01c2c0df607030e2d1178c35ef5c440dba46da2846a6c81040042412315d0e5298a95563a46e80b5a0e374a2aa31ed17fe063e038f2623c5e0a2f0b124b0da6456c4245a479286a24352a35180d4c070c06f79bce85b721794179e2dfe0de0b57c0de50a8711dd05a6029702238118e24ea0c320bb7031b2135509a88c1f501b05692d6706f4070b18a9820023ffc1e4e879444f702f1c6bde868d4347234790d20b6d143290329c0caa0658065f833780d00068a03388331c0cdc0cff06578da64159e08ef5c31010255ffc045a02210d00470b8b4dd4e9704005c21810880842383c453b09df8557811082b8417a073b42dbd18ae86054302217e40bf005fe05fd031ed53762e5a67e41e9a19740669034002db948a409ef05bfa1359173e05cd04b727018346a34790ca40655065f8331c6d32d91608008fff1baf8de2d10ac37a11bf9a2198086a23c95ac42d5f81a7c86a0435121a950c088d3f0350835180d4c0bf6035701b540db206f0037e0377c1aec070c06f7862a447d6380207f701cb40ec00fde03db23d796bde8a3702f302cbc6d0e068e5b1eadb451e9c8ca70201023380844042104f709dad0ce2053413bf0c575bfba245c2b6005b44321031ed0a720a9e4b412a390226c1251089a84460c7b36f6824121d381e760f37071b01e556f9284de051b82cbc6bde868d468f21a416da28652032a81960197e0cc706578df386fb40494424ab104835ca35d90d788d3f06a301a981bfe06f60387062a46c788420605304004241224ec122caffe50410f275b74b7c697fb0494851b82cbc6bde868d468f21a416da28652032a81960197e0672033c8331c1a6e0caf1b4c8dbdc089a84824223011146f5a273b122d05360929048247ff024ec127e093e024a215110d7284f9469f8ddf51bfedbc60a28379e079bb7818241228e81edc07b403a9038f8165e35ef5b68a1a351a3c86904467819480caa0658065f8331c195ea0f20904b71a1bad8db8d0a283781451d03db80ea40e3e6e8b048243a703cec1c6cdd1608008482451b82cbc6bde868d4347234790d2086520653819540cb00cbf03388331c0cdc0caf1b4c826dc47dc08ee5bb2010255ffcda6a0800842002110a3910a6213c216de8c5742f90d6203cf410010904b74b421e021ec1c6c8e5e04030d6210be805e605e38d7bd4f7c068d488c09c79ba38dcd90e9cb6d40ea50f3b5b6a0f6e9af7a2cbc0d1a8d1e4348219480caa0658065f8331c195e369911f7023b95050da6a080084825b76028dc0bcc0bc71af7a2cbc0d1a8d1e4348219480caa0658065f8333819bc0cc70337032bc6dd4371b13a5a22180884091651e584099a00897682412315916760b3f03f801fc41e6e87b4451d0d62129c835ef42fa022790d1a8440032901a000ae08ac615bf0c565af7a18480d1a8d1e4329019541a5c0d3a069b8dbdc188c861a031b22d19b6546adc62b41005088809370413a76782da42fd830242db90b7cdb220cb006906bdf35ef488123ee82fa27ca85b7a315d0d5c86b1469f81a99b6d4113916de8c57435721ac52ae20d3f035303c9d0de80e1607031bd284f7042ed2264271a147453961a0eb6cf0d0b068d468f219480caa0cbf06638da64477417d863fc186831b42db918ac8ffe07ff82df80c0c0c0e0607818200c12063206330399c0e6a076803c903e5c1f6e07f607fd016e81ff687f94747a194012ae04fe057b0da9c7e344248b22c2358477410b810ae10266d4407785b51817a079fc21b8c85428ddb4c45395479286a24352a35180d4c070c59c108cf122d3103090505e8079fad9ac6d0607b9451d0d5f9b4848f24a72c5395479286a24352a35180d4c070c06f7862a43f4c315d4eac85f903248c7b9b2e0d9a06ce8856211f721945194c86520653819d46c94868905278281d11ce2c7a080084824477a22bc2688c98a0800865106630d914204c1209094a04a66c9b0400465fa19890ca406580328833bc0d3204094623211a414f4143210bc04591b28a19810cc48ca7032c019d80d320a07453f8c468241223bd5ffc04a5054382459563cd2de199c06750697012e86b48311a0904a3cb0477a22bc48b463d82da43adc1f9cd8f60bd0cfca0fd20ffe07ff8d87d15dc072903f501f991efc07e503d2a1d050fd084fe03280d8986c54360619f9079a8200215b00884313f0813040042f40d7bd0f34b5ed434821108845c10010904b60842f40d7bd24b4079a4346a34790d20b5ee4329019540cb007e5065f8331c195e0409422081108082a07a267e9278f07bf3605826835ee8200212096be084d0092d0d7b90fca35f3433e233ed0ca40cae0328833180cc2040957ff010559fa42db9159cb4133c4932450f35115316dd07a545b7231596a568bdf02fa017d80bea35bc43f48d6f81efc35c245578d76c50148bc71ae783a19a00c120918ac8cfa467da329c195c068103308bff8681e8b3b059f856e87ff03ffc178c0bc71a00a1cb01d7c078907d303f791fccab4c03283588820022db90812b5a022070ffe07ffb5b887ff03ffc1efc35ab457701ca40fd407e643ae03f3c0e82878607cf81fa10ca0358855f627b982002d60008128caf432c01a406b461d0614fe281a16dcb59f05bfa2f1dac743ff81ffe073503b401e481f6e0ffb43fca194016dc8ffe1ac722f18178e0b7f47fda2bd9ac44d6300fca9fb216dc8c5646070303da31c18151bfe8e06469f81a981a7c06b111e4844e85578d00dabb437fd0e028d3f06a3034f80de806c511e493ad824122db918acb5661aa022cec167e056e434021a050ca40ca70346833e816fe8bc750150b6e462b23ff81ffe060606070303c0c12073503b401e481f6e0ffa07fda1fe51d1eb463432802bd8178c060546ffa1c051a7e0d46069f01bd00d8a23c909d6a28e80f728a4f022c8281908308cee46570cb685b7231596a6c8652034681a6816fe863645e3818653bd4120916dc8cbf033e0a029178e0b7f5a328d1e87ff0389d15ec399a69360f7e1a5983f3869a28aaf1a7981f946a3e07e905b724549a89c12090d1a8d1e4329019540cb20cc70337033fc08308916422d34fd9a81a1948197e0cde033e034b80acab50a453f274c847729258209c8664432c01a70162ec66e09048cc60336833f84f52091647ff89259159e066046538337c0d020d1613a5ad3742b8412091ffe0bc703f28d3610ca40cc60336833f8122c8acf124b21981194e065a066f81a041a2c041853a5a15c108b40a560b490d764848235180d448f2616dc867c069701595176c27ad45430624820022db908128651432a232bd0ca40655032c01978197e0cde0348834b80cdc0d37034809d2d14fe324c42ab0d2dc67e20b7f45e381f9588dc2db918ac8c0e06078c46820022db918ac852a1a5181391138e89ee02f8813710cda866e432901954197e065469390400466f2337d0ca40ca70328819805ffc10260904b46a424201214094c348307e701fa4080084825a00810250ca28654432901954197e0d2e069d0d1bd1a6e08ef42f3024b989c4100116dc8b7702de016e0178e346f4329019440d34040945578bff90cc2866246570196019f6069918d38565865f833385ffc08ef445789769a2503df81f9c07e503f4b462832a8331d88249e1c623c100109048b6e5a00810250ca286544657a19480caa0658032f032fc1a5c0cc7069b81a40122c8b7f425281798097008ef588d845e820022db916ee05bc02dc03df80fca340f05e38d04d685a04094557820b80aca8bb61a1821948198c069a08272c66d094a06994477a1960331432fc1a5c19ec11df0b6e462b219450ca88caf4e0c219480caa0658030c82ed80cbc0cbf0667034b81a740d37034801595623606364557815a86498064c14040c7f85b729de10acc8bb6383104004241219f119f68652065701944198c06610204a2459105c8f96115c2af35ffd0400424122db9105c04b905bfa1a351a3c8652032a832fc198e2ffe0477a129448b413e19b2417980c20174208b410265ff22dbe169c7a5e18ae8c7b42fe2ffd85a70297d77dc112049d42dbd177e05e20c09048259ea8c41108008b6e46632331d0ca406550334819501a3c04d553a3b36582002129811dca72b4334a19480ca2a0820d421b4a0800848247ff03ffc676033924334a19a919ac86520653819540ca20cc6067f0337c19ee0681068301025159e0aef11e582459110c052a19baa17d4096813921ffc0fff02210259c09ac86694335233590ca40ca7032a8331819fc0681068b03418159e0aef17ff0100109048fff048b2129411de882f022d02b790adc85f60b490400424122db909aaa74719c2010250990042211e582dfd11dc8d1e425318fa824123ff81ffe0651432a219480caa0cf6034001a08198e0cff057782b3c6208848244430129811de892e022c015682b74100116dc8cbf4330a1948195c065103468335d803c42e85bfc100109048b6e59a4a203c08100450022882438121e07620767011d9197e8661433121948195c065803468335c19f60699026aa9d1c16fe8bb764210400424122db9661e855002a8815481eec07d103eb01f6816ec0565433e233e919f6867e43290329c195c0658066301a6819be0681034b019840d30066c026b29438664689be04df815c1492c09164253324882412cc7c662a88864e7b0482462b217d80c6ca73c048b2129811de845806131f9a82412271914fc052a0477211a048b4100109048b6e59348cbe5095a095e077f03c3c09ac866943352335d0ca40ca706570331819be06611882222180a54138209048b6e462b2ca1065d232e642210259c09ac866a46538337c09c484e045ef814858dd431590c6a07f0637504004241231596586852103e281210090c310f182a2cb340aca8aae02ab02b5815ae328d59198194809aa8651066301a34081284c820f532ca026aa9d1d93fc19a50cd4865206538ab0519be05f52131040045b72315963748bdf02dc818b46568b27f026aa19a50ca4065106630c970204c1001651a86520328833180812b29a4330219850cc48ca706570196019be0696066b833ec0d32250e02b32159515ae055604e32309814fe18960800848251e582459110c052a02530271911dc8cdf42110329c0cd413560cbc0cbf066f019f00acc8565456b815586498271a09048b6e462b2291c0be2c6ea0800848245b7231590bb8084718620102516fe90740328a195117be05f1032901954197e0cde066389258122c888661b50b6e462b22df8181c0c0f192984f21930c925880dc10010ca2040959288263826ac10010904884604238135519ae8cae033088f2d9284259c09ac920f19af0916425308ee875b83e79924c29f8149e052a64230785648f092e11df0f7e07e701f9580b4100109048ffe18dd210f010f60489071321c600e480e5f039922018120e31fd42180c82d914c19a919ae8ca70657032f819be066104e3229f8149ec84616dc921f190382dfd15740c3702b2a15990aac0ad61908234bd0d3086994653832b80cb00cbe066f8335c0cc409c65287029f808bc23be63368624434d219300ca4c56a0bea04b413a3a628427141a351a3c8652032a833781a5c0d3708c7229580bec271a0e2ca27342cc81ca90aac121f03942c7b8637c868d468f219480caa0d2e069b999b85b7a176415740c3702b2a215821000b9658e8234b91a5e869843290329c195c0d26066f8335c63aa09a64271213180be80e3b45ffa79785b7a134817748bf60841942898cda1891188e869a469b234dd14f40a7f030901948194e0655066f019e019ce04e044ff0134850bc2db916fe85f5025a27a498878c63462e68aaf042f8110812ce0565426b219a50cd486520653833f80cb40681068b01a48634c1062176cc66e09048b6e462b2c67116760b3f02b8217d415742dfe191c18da159ec66618ac9ab70c49048245b7231591ffe0aba186c82dfd0bea05d042b8224b818fc16920800868d468f2c3110ca406550216819a419bc06950697019b84a1c2747026aa9504108e04dc02b2a15990aac0ad6056b8271914fe0a564f930482462b23ff8620a8b3b02cf02cf80f120fa607f3212140c5c0e8658a683b9d0860c58a62be10020800b15a4329019440d100409423502aec2c6c2db90cd206950697094384e8e04d545bfa1770176e05654623a15586134239844e6859907eb215586228a7424328a19480cbc0d0e02bf22bf90c2422ea0ca286544329019541a5c0d3a069b8b5c1231c85f5052b018380c9831fe16de8c5742b4836fc1b8c0e160227215a031528d5e46afa46110d420d4602d682d9c1c3e0df6063da297c508c0b9645fd145585b7231593830992d031b219180c32c0da16dc85654c8902ae9564cb8115afc100116dc867c433f219480cb006510346819b04e84c01e6174c192492c245a094ac3d608008482587a219a519ae8652065701944198c06610204a9258268884a6122d0400424122db94e8e04d545bfa132015740bb71229010250aca8651432a2155815ac0ad703290195450708cde0663819b808d004dc048b214a84e342db910be044204b38159509ac8aba0334a19a916fe86520653817d419fc065a034081a480ba08acf020c22bec2b8410010d1a86904329019600cd20caf13a10102512ce135a0800b0a14346a34790d208652032a819600cd20cde0697019b81a6e0caf08c729d0814ac05f6026b2259c0812989152a082b5c09b8271a16dcb08b45578217c0884096702b2a13591574066943352335d16fe86520653832b80bea069a066f81a6009c88a56231d040045b72c1f11a5c86984c8ca1948195c0aae05638194419ae0b7f4204a132026ac100116dcb06c13a10102531228aae05bfa1320186e04d54312219a50c980652034d118e85b72c0855ae0988f4563816e00968060e4f270b6e4e0b0c1610ca2ad704c47a19480b700aae025a018381a5c9e4e0800a7420204a2aec2b34100116dc8430056721599155c2ac14329019a409aa85dc0423a7c8862ba1bc10de28de646f3a34fc0d4206a4035301ae41c2c0dfa038101b7009288c7b57fea14b08d142dfd0c201896243ea22a0d728d76435e234fc1a8c06a606ff8383c0dec070e2db50401435ca35d91a7e0d46035701a8856f2113a16dc86514657a70610ca40658033481a404e8e04d545db8b7f97fd07a58200a1bc11bcc8d3f0352034f80d7206b00413a1251088811360db28db654178db793a38135509ac8b7f44b390ba849d8245d5afc9258122c84a6268b10b605b7a15a4883cb9e5395c301d17761816083424ea088c113618ae8b66463da9e046efc315d0b5a2fbb17f3831ed1c2c870e469f81a985d6e53b25fbc8dff4381234fc0d4806b906db8125114be2a7a5f880a9e436ca1b691b6c8db7436e234fc0d420d46035201a980d7206c10369036ec1bac0dfa070f8355c0dd80df603580379c092884955f11040142b48297c14bc0494435ca34fc0d5806ae5c15040145b7a15a40a8a2f97024a21ae50d748d7646bba1af11a7e06a106a301a900d4c06ac035701b240df20dff07078371c0dec06c8037101c380ad016da0a2aa2ffc17f409bb05cb211353b4cb826092a2ef9469f835580d5c06c00368836e80dd40dd7037801be40df80dff070f0100516de85690226a110008320498049b811180872a0a702db21080084c084e17b522ffc180e860442e8817e95e540b96437aa1bd90d420d4603660363c1374279e16de8c5742b48bce818f68e17438621c350d420d4603520371c0dd006f60371015f00ad00ae745fd02e59172e2f4b57a7818150be805d402eb2f1585b7a46400ba405880b39040045b721db50ed889ef15688102512ce04d64334a19b10ca406580346819f816fe8aba54f50c57577d813045e542efe578c817d00c80076d43b62142413de076e44b30293c3144943a18ae856905fd0301d0c08864002f4816710b10857c46e7a1ba10d420d4606e381b840ad09e6618aeaefe42fa019000a122f1103d0a78bc3d5412095e0a2496048b2331d4dea0cc64663a19480caa0669068f2827865fa19850ca40cae032881a3419aea09e0c0a8644431305ee85f78a118302c100516de8c5742b4834f81b3c0da706d7036fc1b8c06f40383038580ad00c7b45a70bb04104e884e0573a2ffc17f4053a45cb22fbc5da218a9438021c050e0486a106a301a901c3e06ec06f3019110b6c86140613859c85b7a4640508c8ba702e9030f81c3e8710575d21a841a8c09ff46af03698089a84980a130401420d0106412748d7b435083578226c1005084c0425144f06ae036c88f3854f43ff85d388a8e092d228d85d500e8e44fb0ba3039e42dbd18ae856922a304fe0852a34f90d408d3f035081bc01afc2e9d02daa11e825243ff8f8743ff85cdc07460747228bc5c6e85ae1745064d91a7e0d3e159301cf15d162e8c1ced138211ff2e794dcf2e2308030c574537814e40e78ae791373839d910ce043615788b0b157f405b4469f831ed59960dff2c8d0c564334a335d0ca40cae034681a680d302726031b230d8e02c315d1ffc05690852a21b808682e20469f21a891a8e854505378251c0a6c0d3f06a301a900d5806ae036001b240da206ed0378037fc1b1e06d00226a16d50b6885000224a11f00b3205a202d5218e00c84218104dd8275909849da6079f21fb50f708a2f3c170ffe0809a19400e188e8e4777a35180d44429618ae8ffe02b483b995c48894703a0a42951a7c8d3f037681bc01bfe05b542da216640b548638087587e8971007418433810d8413c2cd947643ff80ad210a5421a034f90d4086a2469f81a841a8c06ac035701b641bfe193646bf01c30128c044d4224a9ee1216c3fde089a84190893051c051f828ec0a3c7c8a1ffc08e616d20b65d0a28054a02a30b76c1f9e074143f42b7d05be48d3f069f08f256f9c2198564a1e6a0802856906ab01ab00d5c06c9036a837fc089a84190224a209d087286a24352a26bc14740d460353018110c0a870c06f7a60687ff016b85baeac551fef040156d90b7015b98841916dc835580d5c044d021d213415894100557f42c2c4413a34fc0d4a8d5606ff81a9808728def04d798a98200a3ff81d1cadb5420c811350d5c8d3f06b381af8572cb27a5858ada7469f8d568200a15a4084a084e0252235f91afe86a1035201b800dca5ac61ffc0439451d2bcc8200a3ff80a9a10134328038591fee0e8e43f4234fc0b5c06ae11eb2bfa82b48afa95af085ae04a30251c1f9e0741427f0b5f510cc23c9421a8b5ec1a7c86a04351234fc0d420d46035601ab81afc070c0226a9ee0224c1e690a34ac96080286d955be8db796b92496909fc09f6028d0a1c439e4b27458aab5be50842dba08028b6f462bab4840e828a3716a1234fc1a7c0d67035f01bd01c2c071215c128f240948840a020c81e69089a8d5e435821ac50d4206a40353037e81b6e0de60703011c5153c85b44643831ed51e40b9656a2217e00ba22a1751f5a8e58603a2ff9472c100518ae856906ab01ab00d5c06d90378037fc089a8a9e42da21064089284e915b6a321c14ae04e50603a181515f40f6755f601e695246043943d6a109817fc09e6463da9e043664100559d82d17073b2146852f48d3f06ab010e9081421da0802ad0f02da21bc11bcc8d3f03520ade16164100559fe2bdd0200a315d0ad206ac035701b641bfe044d454f21064089284e90643acef8200a315d0ad22b9655bba34fc0b4a06ac035701b641bfe044d454f21064089284e915fd0301d0bfc31ee55e205b4566fa8f25086a2bec069f21a9557f40d3f0353037fc1bde62a608028b6f462bab311081408361662aae591a7e0d87036c837fc153c8c871665813650c0885e202ff0aaa863dc17a8237486f55619a1a841b7c1582145cb2e60802ab82469f835581bfe086f562fa21380bfc2c3308dd060482002100508140414158c0b2811a7e06d9037e037fc153c88d6090f81874561808ee4e0c049841cf4853c0204aabf014ae073c45ffaa1786b381af808e2129214de0539029b0b15458ac0741439e228b850e20e765578816d1591e8d3f58f1040145b7a315d0ad20dbf06e301bd01c2c2c2c42b4046e818f68836041b815d131528641032102fe80e008b96435081be02ec410050ad20d5606c3837fc58be840a041b0b19d0dea86f64350835181b7c0dc70370815a1563c46e831528604426ca385d17f406a106c3099f8200a315d57f4086f463da21380c842c3308dd0605851bac54960c8fcf862bab1140f5aa87103cd28f2557d80d3e4351234fc1a8c06f006ff81c303a1816d208028c5756138afe818f6ac2c469f835580de00dff0707816d10c84060555f6010e5109c2c1a42b481bd50dec86a106a30371c0dc25ac608028569069f036fc1b8cafbe080284190226a1ab91abe86b1469f835180d4c06f4070b01c241c0c16da58230b6f462ba2f9817ce10b642ba237fd1a7e371a080285691602a34fc0dbc0dbf06e3015a00ae88ae645fd021382b04100518ae86ae06eb81bc0089a85b542da2106457f428ba18f7040142b48385d0e18870d4350835180d480dc7035101b88104e856804270ae691e4a40bc8dd42dbd1ffc056907fb83a390fd085ae051b8ae6c571e040155e58af5d1a7e0d67035f0ae090948840a08e3040147ff015a40d5806ae036c81135153c84190224a295c56181ee208028c5747ff015a4572cab77469f82be81aac06ac035701b64089a8a9e490f8106408928a5e052b813940f70a90815d203cf910cc23c9435021a890d420d4606df0371c0dc2070c02b4031ed0ae88ae6430005608200a3ff809a02989021ca3d7d084c2868537b89e687ff0496909f4a1ca0ca4068d16ff0b6f42b481af80dbc0dbf06e30a1a142d429bc0a720f5f543883cf9479286a0435121a841a8c0dc706ff01b85452c10051a7c06be0413a1094252434fc0d480d3e035808f58413c1ac11eb4100551b8044d420c8adbd1a7e06f015b685b4869f01af94ba415a40d5806d9037681125153c8a5e0b550d3e469f837fc216c8f0e11de88ae09a2040987ff0ad611fee8746432802bd809fc554e55de851402a502a5c0a8c0a8f15a4a3ff8569a0e8e42bc074187ff279687ff03f9915ec3a1a568e85ae568d2b2c03f2ab3a8329018393e2411390d5c86b1469f81a980de80e160703046e9596caccc566a2b36428f0ee6958e0ed782680ac707734acc4564e1e6a14742b0c1ecf0a3e051f8ed791f58604943e03a18562484d0158ea10c1592c15a558dcac600c3a08d6047727060150e2b024e811803198d0738451da25d86df837180ad0a5ca0cc4a774432c0325c186c06990c490e86073b2147814740738473d212095210061d046b08fb856002828047722459150e0cc64c018624833129dd10cb0069923110abb026481595163c850d42ab02bdd0cf08ca70d0904184e0c866083782a83c6f343ff852e20e86074721d050ca005ae02bc0ab85146c125a073b228b854d21ce20ad22aa0427b02a3824b489f6027e01cf11ceeaac5469f81af80dbc0dbf06e3015a156442db90ca28caf4329019600cd20690122909d1c5bfca9b955c42b992cf015d20dda06f002daaaaf02da4100116dc8651034687208204c15a4556e05aa42cc8a1c439c418f80b4a074242ab09fd00904aaa142210259c312e19a1020c222d848b415a41c2e870d435081a901b7c0dc7037101580b58c56114784a9240e70aa69073b2a9d914de04a2029c81cf113de04c413f98aa291a7e06ae035b01bc008fc848042da22c1c166c676a18ae8569036f036fc1b8c0e1602b4015d118f68ae645fd018f80ab8056042100623c0800a7420204a2abc2b2c15a4326c8d3f035f01b781b7e0dc602b4015d117f404a44573211b82b0415a454c21936469f836fc1b8c2a5542b418678251014e454aa8d3f035701ad80de0047e4240216d1160e0b3635a9040142b481b781b7e0dc6037a015a00ae891ba0bf622b9917f468ea0802856904730a89114de0539029b01cf150e20e765517a34fc0d840dbf06e301bd00ad0057448dd05fb115cc8bfa0380a35180d8a284309b50c5746eb81bc01bfe05b542da2a6f90b4a06420302a17b02ce4a7e154260e7642180a5e91a7e06d9037e037fc153c8a57150ba2ffd4bac2dbd0c088c0742e8a7c3950502a790db28db7469f81a900de80e16038119e582968295c53fe8d3f037e037fc537c85fe03022301d17ae9f0e18ae856906df837181c2c05680c338c7b862ba39e953540e7654eea34fc0de80e1608dd062a50e008701438121a841a8c06a4036b01b141b6e0de6026d226d9153c85b44643814c1507c9fba08028c5742b4835381b0e06d5036c81bb40de00dff054f216d50b688c8702d5214c10b040b0714d88a6f90bfc06044603aa6e9237489cf037aa13610d42042906e38575862ba31ed2fd89bd30e1906044603a17a817ae04e904e7820fc09b090354fbb0bff03022301d237484e6037aa9f893e042dbd18ae85690268010c052f48d3f036a81b640dda06f0037c837fc153c85b44643816a90a608afa14768487c52102989039e22ffc0c088c074273017e04f8085ee436722ef937cc100113de29150204a9de108b204b50e3921359098c066a51fe2329c0ada065a4dcb056906df837180ad029721438073c8200aa1a0413c2ffc2ba4120918aea856145ca194015ec04fe14080a5190b5c0b5e04a30251c089c8ee643f28424818f686ae4358255c41a7e06a403cd21af81b6e04300a1909ee0153c8f6743d2a2938190c04f81287225985006866942768194838fa8cc635cd28d0077321f94528214e50f3504301475a2be852788a6f51cb0c57548183d9d524607ad422721ab91abc86b0469f81a840d480d97070b01b581b6e0de6054f216d10b4a0530463da9f6517fc04e609e904ed04f781001243e2908148a810254ef084590db2212d438e4856d026323fc87ff82aec4a8298914334a335d155c0652065704e051a2e069808c405ac8328a623d0ca4064c060f9963883f8315d1b1c0d97070b011390d6086a406db82a790a5a0a57063da26e850e007ad45ff27c0830f017f13e3c100116dc991251d30598141905b583f2215594734624448a42747220928d6143807ad8200a15a4104e8d3e469f81ab00db2280c08930c574358257b90d480db706f327cb85378113935e886b04af7214b53e64315d2100044e543e21ab91abe86b04358a14e41a7e0d46035201a981c2c06ec0384837981c0c0c7b42daa16d12db405a50b390ffe07f301fa10af205ae145921534a75c2dbd0ad228a1092d0113950f886ae4537814e41a7e0dbf06e301bf80ad00574457321784300c3ff80ad22876143e213d813ee04fa07afaa2251a7e06ac035701bc0089885b54224a10502b0828710777a16640fda85560c4899318200a2dbd0ad206be036f036fc1b8c04a442b4015d115cc85e10214056085b7a15a4089c9b47435725ae542f43ff8151c0a6f1428a3d7d086026e74334a335d0ca40cae0328833180cc29d0208e0129216de8569036f036fc1b8c056802ba22b99177615821a7e06de06df837180ad00ae642ba217842b0428d8146e125a1428a1941403c3ff80fd08eef42bc92d1870b21c311a7e0d4606c381a880dec4db216de85d202e886448214899f8657a70610cb00c372b0b04be04bd053094140916848b2129808b023be194c86564653832b80d1206864e6906f04379237991a7e0d46035201bd01c2c0709038116da8517273b820022db94a82245204f78a03c204c1bc82dac11a8204c1ab91abe86b1469f835180d4c06f4070b01c241c0c5b6a082c0415026b21508477c1508477455e8b584135912dc2dfe09f025de14ae2a7a4e4c9fde155e085e159d0c1f12ed0af614020539476bc55bcb5842dbd15ec044e435721ac51a7e06a6037f038180c0a8c0745dd8602862b219514f007062311e9d0a0cfc9584432c0217c0cd8135612f69d724a802dfe08008b6e462b210254f1e277a432a22dfd0caa06194efd06a10d990b6f462ba323c0bc0180a0802882744cfa9db03504315d204e044e454f21ab90d628a5e069f81a981c2c0e06063da2ff8603c58fc54f4536c54f4420c302c3098312c9e3c5bfc315d18f69089192d064c32c70c5742b4832182fd429bc27a415e822742db916fe89764346a1948667442008dd4315d153c84a4452f1085881204d883070625862ba16800b4216d21ffc0af60fc50cde06970139114fe1892080086510346810250ab00b6e45bfa9e6d0c2090aa1ffc0fff07f7846e83fc4140028442db94f222dfe0af22b9e0a742a7a2106301e15ec9df60854209e117e12060c4a864c4f13192d030827898346a1a410ca40658033e032bd3bc43159263c7e6e1a5c86984329032b80ca20cfb4ef106a11c2f0c36032a834dc31b415e43f44141423f411c823f47060381a04004204a8fb9305411184ebc3159197e86624329019600d1a069a034ca72c83508d86862b21a351a3c8652032a8333819bc0cc70337034dc12ec1017431b222180bec9d2e08028b6f469f01bd0104e84cd172d0a57025e02a790db28db6469f835181a7c06c511e489b682a104e482722271d13dc1372186e2dfe09f004b409ad0fff03db214613974100110be443209048430139d82459119e8f2a080084a60477223bd08d208ae081308af11df0af7163d048142402118008c426e809290fff136d07b693930636827c0135909aa84b404b39c8185b7219300c488625430e11af85b723ff81ffe0531029c03d7913de04c4026aa19a50ca4066d03380339819de069404db827f809dc8a1742ed0bf78852828ec113c96b008480357d09288d46045f835bc240c878d114c221c2b8412511a8c35da13de04c4029901874313e13560d4c06e60aeb06cd43520d7f832a8654837b01c24232018aa18ae8d3e4351234fc1a8c0d7a0386024e9169e31ee08dc209e13de04c409ab04b505578418862ba1ae90d7886a1035301b300e1c04f4429c0c7b87ff894fc0eea84aa121f26d383260307c312c97c04c408917024a89b252026870c46a301a88214a424a478ca689134288f1416de8c5747ff899340c088c0742fa017441f7e8b9642ec82efc4be40f4e4297017e44d4c90a5421a023ec1a7c86a2469f835180d8006c9036c81bf01b1e070c12db8a9e862ba22790d5c8d5e469f81a841b1c0d97070b01b040d940dfa063da9a58098422ca23b70400420a022f80812920d4328a16880ca40d3a0c47a14a40c980c1f18ff06f452b8234fc086441fa4c82108305b7a315d1ffe264d044f21ab91abc8d5f469f81a841a8c0e1603650387c0dd8266c07a726f4516de8bbb060302e59174e8fc608008b6f462b2315d1ffe0a4f027c025984a1c8669433521948194e0651034d0337c081284420272217d00bec0605431b246401776064507dfa2e5918f6a2bd1310945687ff89011088c0f4e5287217d80cd28cd74329032b80d340698231d0c5747ff8429511f6047c069f21a891f7e8d3f06a3035e80db20dd706ff8383c1c3c070c0b6d08af4153c8649063da18f84c42093a4f4b890111e9c85f41287219110c1a81c2169e2cde0ad225ed52aa2429508680d3e435121a951a7e0d46035301ab00d5c06c9036a837fc1b1e070c06f78404c4c120449089b0aaf159d044d530281815139c97e216de8c5747ff82eec180c0b9645d381f990bfc0bff063da26ec14bc275a16de8c574b41018153b4c05f9379d04f804b323fc82100962c4bae25544852a40bc1ffe05690852a34f90d4086a2469f81a841a8c06f906ff8371c0dc2070c02b40404c0c0891900a2a87e6862ba3ffc122e049512b803efd4b6c90a5421a034f90d448d3f06a3035e80d8006c9036c81bf01bfe0d8f03860404c478c8c07447d811f00be82404115e824e9153c864211650c7b8200a2dbd1ffe056912cf234fc1a7c0dbf06e3038584b26882742b40404c088808be115e8483521f40c0742e882e59177c0ae70fcd04014357037fc113c844412022209d0be806a24603a3518aa4c10051a7c0e160413a404c088806044e4e089e87ff82fd84ace849512b8091d909048b6e45b7a3ffc0cd286520663019c00d1a0916522002e59172e0b7f426401f9917fe0f5e44f78299c0894277e080286f446f7a34fc0d4c06ae03528209d214a46464a848669432901a341a4c2556437b237bd1a8c06a606bb01c300d4a04944809842944a9e5ac216dca54b16df107f035c8385842ee901302a302a3c147e051c3abd244005cb22e5c16fe84c807ff83efd0abc061c17750fff48ed09ef2af706190c6d040045b723ffc493e250c4294022bc094c08ef465fa19810cc286520653832b80ca2068d032d019d819ae250e07a7290f84a34a5210204a10804a1e247312298b7f85b7212d449280441028222dfd0b9c106208008b6e528a092e00812a49416ff0b6e42100943c49de24f116ff24fe080304f804b304d68200a2db91ffe2412121f092481e9ca4a3125489349084024f105bfa93bd0de886f646f7a34fc1a8c06a60357035d80d4a04944413a2538088a1136096c098e09a9040145b7a176409900b96426a217e0096424dd469f834f80d720e160413a12512026044504a724328200a1b241bfe0c0742a48404d09d8870c4222835180d44209e08008b6e45b7a92e016fe85d9124a010250ca8865506638405d12760494435ca35d90d788d3f06a301a981bfe06f6038702e59202605f8180f04b6026b22a180a7c04004308818951a5c8d2f43290329c0ca206760204a116428242db91ffe24a005bfa12d848e8135a09048d1e523f248c87ffa45387ff812540950241207a721118487c243c521b247b8252811a0477412d4131e13520cd28cd75209a1948195c045947d104004346a34790d208652032a81960197e0cc706578405d081284a5022c88ef9213a1954094a63e608008fff1235a100848262416026aa27bd20a42dbd1ffe0b97025b02e5909ac8bfb04f78f5e85b7a910048cc0b9645cba450820023ffc48aa865203288331808129017422c8129411de87e64330a2ffc195c0f5e466ba45287ff819a4482889ef026304d5820022db91ffe0b7f4346a1a410fcc8652032c02ffc0cd20caf07af2102513de04b509ad0fff05fd07e687ff815e83f3490e52026a4351c2d24361219890c430241bd11a7e06ae089b242e0603a38190d4c06b1089b0b6f42e882e59177c907e0ba08d2f465386928346a34790ca40655065f8331c11dc88ce202f0fff03f3215a4089a86ae469f836fc1b8c056815cf0fff026287a107af48f54200413e012cc23f0426b219a519ae86520657033180cc28f32104e8d3e469f8355821cc3ffc0880044607a72293c09f009660c5104d6826b22db90cd2866a43290329c0d1a069205bfa1844155c17420a5c13b209f0096647c90400421602178204c315d38d40bfe18f70cc603308405d094a23be080084d64334a335d0ca40cae0328833180cc20409480ba1164094a08cf08e90419089b0669466ba1948195c06510663019851e6c24d8226c1025202e88ce025288ee8200a2198086a209e11cc8eea1bfe9f4c21070d3e435121a951a7e0d4603530383c0e180def2db5040145b7a3ffc0c40237142d101268126e049c087d08e543214089e479d21ab91abc8d5f469f81a841a8c0d6706e7036ec1bac070406b783efd090288fe428e07c8c1fae8b4f023921028414e057c41510c5747ff8215810dc04340852a3ce91f7e8d3e43512351d1a7e0d460352035e80d8006c9036c81bf01b1e070c037488a70153ca2ca063da2d3c1fae855602cb01848243e1adc0ebba1595162c15fa1ffe05691185234fc1a7c0dbf06e3037381bbc06f4070b042940ad0190a079d2420c1ffe0fbf51aa05b5d41f48498044f2357d1a8c05b142d9237d80bfc515608008401462b23ffc151e2327432288ce5117c04600413a3f5d0840059603090782d39340b460204a18d940e004b5042f81a6909ac8652054319638200a3ffc241a844002220209d0840044e46af21a841b760dd61053815f00b0c0b2707eba1558c95c315d18f6863e1191016c918a43ffc08c0049807eba22790aac059603090357940e006a10e480387c3d2e3d3a08028fff0906a1110104e844e46afa35181ade16ce11fd06ae06bd01b000d9206d9037e037fc1c3c044e42412315918ae8fff042b021b8086810a5479d23efd0d448d474352a35180d4806a606c781c300dd20def115e88a70153ca2ca0298831ed0c7c1e9707a72293c09f00966026b219a519ac8cd7432901954195c0cc6067781a340d34067a034c0405d0c6c8c9702a22127816dc8c360286a1889131e481216de8c5742b4831b80c92053803022301d137605d10261017e9088c13aa08008c56462ba3ffc149c0a5f0297031ed1e9c8645027c0259809ac866943352335d0ca40ca7065701a68197c0cdf033b01a600c6c864c060f817d80c4a8504427221658082a22ee09048c5647ff82a3c147e08f702f4089e412748440022303d39149e04f804b3013590cd2866a4e3ea1948194e04ed029901310198c0cef034d0337c317490174272224f80bec050d461b063687ff816883e460fd745a7815f1057489b4443a8ec707c701fc843c6890a18ae8bc6112da249c0a48052503ab03e3c091c21e31130221b83ba43cba34d684d010bc21470147e77a644b28ebf44570c5751228878c4452886e0852a34f90d448d3f06a301bc01bfe0d7602daa16d9216c06045118a1920122e428a41fe85e81d6d20f518af22294437042951a7c86a2469f835180d5c06ed0378037fc1aec05b542db242d84462891742fb049450dba251c151e051c051f9f22862ba16810364642844449f2a10afa16d90a380937437121b742a302a3c0a380a3f3ac5050a110121d600f7807d207d70878c4428062043d104320852a34f90d4086a24352a34fc0d420d460353037fc1c3c0dbe06e3835d80dc2070c06f79e3690bf0868843c607b507b781ec40c4021e84219042951a7c86a0435121a951a7e06a106a301a981bfe0e1e06df0371c1aec06e10386037bcf52c642842be21b742a302a3ce564315d0ad20a3b0f95016d50b6c85a110e6212380c72217b436ca1b691b6c8d3f0350835181a7c06ee06b7842940b5488c609030c5750dba7ca80a5805b542db224dc169c21b84852a34f90d448d3f06a301b641bfe070c054f242d80c9431ee24c8531e3e5405b542db286c4214a109042ef0c57469f21a891a7e0d46036c837fc1aec070c085b0125116bc0947063da321c54f4100518ae88a60453811500920049103b2024781d4c8a3b047fa1ad91adc8d6f469f81a841a8c0dde070b01b481bf40db6037901c040b6a85b650c0831ed0c9405ad054f2295cc7b4315d190e06410a11050142eb05a6086790a2862ba14900a4a2a7a204e2a7a321416b009290c574310085c10b400ebf40d9040045b72315d426c84ad025701d301dfe0f0f03c681e4042aa190a10af87ca80b6aa1010b6d0c57448b87ca80b6a85b642d3024dc09380b4e100c9f2f862b2215810dc10a543bd23c1d1a7c86a2426a234fc1a8c0669466ba1bc01aec070c0329032b80b6a85b6434d01a604270891702d3042891e1c864502cb1c91862ba42a5030c83e441fe213047c783cb910dc69ae18aea10f448b87ca80b6a85b642d301270169c21230c85080910c947e1e10dc04320852a1e781a7c86a0435121a951a7e06a106a301a981bfe0e1e06df0371c1aec06e10386037bcf554315d3e5405b542db2841110dc10a55030a1e780d4485a541c50c574c8501e7840ca8c87418f0401445303a790a3c086e0940848182680813841c20eb641db06b646b7a34fc1a8c0e16037901c04213e16d618ae87be0f95016d50b6c87e11037a1694418e90a54351235188474315d41b08524029281d583e440a9e436ca7ca06dbc315d4134a0c50f95016d50b6c85a51063a42951a7c86a2469f835181bfe0d760386042d88434420c216c423208028b6f462ba229808aa0764040b882910b4a20ae469f8385818f6a07102daa1bc51bcc86a10352036ec1bac0704038120a985b7a36e80dd40dff07038829c3f802c3e16de856908988ab785b7a15a40b6c86f14350836ec1bac0b0e42c322eb855bc100518aea06f444f82298114e0714075f01d900ed00ebb4309016580aac1e0b42d102d180b6c86f04378a1bc91bcc8d3f0350835180d4806f4070b01c481c3e0d6f0381023fd0a8c0a8f1038072400ea09e97063da7e650b5a1d723f42315a40da1f2a0b6b206b0f9505b690308420c216c2065454785ac0878443c1128c09470e3b16b0862ba15a410ac0432021a042951a7c86a2469f835180d6406ed06bb011940b548494464382518128e7b3e122e048c024707ca80b6a85b642d101270169c05a610162806d086410a5469f21a810d4486a5469f81a841a8c06a606ff838781b7c0dc706bb01b840e180def085b041c43c8007e540470c574fa721928404890a543f081a891a8c428a2106805e403690a5500b21a891cbe0d460851216b43944315d400290830325042d8877410c8214a8d3e435021a890d4a8d3f0350835180d4c0dff070f036f81b8e0d76037081c301bde10b6083882c9cf0647e1c1cdc0e7e074301d181d1e0e260fec27f643fe885a202d307c8c3a14315918ae85b6437821bc51bcc8d3f035081a900de80e160356835ec1bac0e1f0381031ed0c7c1e97073ba7f6c0e84861202cb01558fd1411803f7424ea0b5a1d060b6a86f04378a37991a7e06a10352037380de80e16038901ab41af60dbb06eb01c101c3e07020fd701d090b4c0460049d27ee8fdfc76a061742dbd0af8112b4ed122eb85874100516de8c5742b487a5c0890841e02c4a19000c280c074f488605862b2315d0c24059602ab0782d0b440b460fcc831ed3d2e0e774e48219a519ae8652065701a680d300636464b862585b722dbd18ac8645031b21a691a6e8652032a834b81a3c0c47430c01870192c8b7f42fe02e5c5cb47ca80b6a85b6449b82d380b4c7cbe0800848245b722dbd3e9c8590047d823d80b320e4e03ad01f781f8c0fc703f083eed0c3a19680cd0864090c240c47448b21ab90d628d2e4697a299808d80d3f035301948194e06f40703033bc0d1a06920286a1310131e098e03d622dfd08128b97025b01564172c85d045fd908483a027ca8fa5434fc1a7c42960b6a85b6449b82d380b4c0fc70f97a10c8214a87e1069f21a810d4486a5469f81a841a8c06a606ff838781b7c0dc706bb01b840e180def08388fba884182279216c10ee42d692028378237991a7e06a4069f01ac0214a113a0b2c782e1ffc0fff0ef4a215811f60479047b87c340f9207f84747242951a7c86a2469f835180de00d7602daa12510b5c1fa216de8c5747ff815a43dee860a060b8170418de07fa43a4210d0214a8d3e469f836e80dd406ed037802adc0b6c8b0f0b550c5747ff87b3d08640e6e039c839ec0e7c0e7e074301d110e8a07460713039d91cf4874042f406db50e8285ae02d6812510d7286bc469f81a980de0070e02db231ed0b440b27030e875dc0e84874142d2816b8238816da1ffe1e0a421a042951a7c86a043512351d0d4a8d3f0350835180d4806a6035601ab80d920dba037501bb40de00dff0703838781afc0dbe06e3835d81b1e06e1038601ba41bde10b60f5483ce91e5c10710f350fff0f5201ed90f6210711ecf0fff0f4181f10092884a4462ba3ffc0ad2044d4224a7a403d2e158818f70b6f42fc81911180e860542e902eec5cb42dbd18ae8fff02b4816a50c840c074302a2eec172c9da644dda2ffc3f34315d0b6a85b642d1079e1178c06044302a19200c841dd218f70b6e462ba78dc3ccc8b7b072f03e380fc08494483882d7818f6844d42d281100164e061d0c7707ec820022db918ae9e504256812b81dfc0eff078783c1d09a884944334a335d16bc06520657031ed0d340698031f02c9c8c7479341c9c075a3c6b1e4a439081d50f1ac315d09289071049d82d7818f685a50f0a079000e5078d608008482422801148121e0eba42c886b700c242bfe0f7810711f3d0c5742b4878790a4c06390f1185aa8527813e012cc04d64334a19a90ca40ca703368337c09b81386155c2dfe0af8044d42b4811253b4c768a18ae84944838824ec16bc0c7b4226a169408801e1047bda1f010b240556364d0fba45938783132403f5a0fc8861d3aef0fff073701ce41cf6073e073f03a180e8887450747838981cec8e7a43a0217a03be88d3f035c81af8092884a442d7074186ab01bc0087085b5420a02d580c3a0b2709308765515766d6e18ae8ffe07ff875890a400526039081d501dfe07bc07c301f111f1c0f8f03e4a3e5c123e0639039f23cb90f629d710ee8a17a03df410050ad207be4ecea1198089c86ae46af21ac11a7e06a103520359c1b2e06ee06f3016d50b6c8b5602d522be83b56047242100213c13cc061d05938498436b68f5642c7212d410be09ef057ba269d2406341e130e04c404f30f5682ea01748302c2dbd0bf0060545d389d68200a15a4185c11b7161f1b671a7d061d05938498438300f7f4ec90765516ac44be163e9d3142361c4f82002157015760409420a010050ad2044e43572357d0d628d3f06a301a981a7c06a80361036fc1b8c0df607030209d085485680a2aa2ffc17f4133a0c2405560d6e0311d0b02845c3233059002cc81ef90f8285e802ab0187435b8121f03090311d32329924422e0217cc5e43ff83abc8ff74aa9874687ff03ffc3a70073203b283c780f9007d807f303fd80ff08e8e479f21ee13a788590047d016640fc487ed42f4015580c3a1adc03090311d35ca99194c92224ec08b8044002c0a1688906c720c21e08ffe0da387e887ff8746d0f2207fa43a4274983d04406068f4489c0b188af74683a1a150ca406550697034dc188e8c1f231d0fc742f40747d0b2008f602cc86d083f74720c212004944da387ea87ff872b01cdc0739073d839f81d0c074443a2838981cec8e7a43a0217a0e85c251824a4423c302c73b818ae8b270c6e81d0539e20494435ca1af11a7e06a6035901ad80de0070e047f216d50b6c85ad063da16940e84846542ab018480828646e0b5c05b54de606f082b4823d80c3a0b2703a0a736908dc094602daa1bc10de48de6469f835180d4806de06df837181bec07022d750401462ba15a4092886b9435d235d91aee86bc469f81a841a8c06a4035301ab00d9206f0037c837fc0d680dc7037b01b200dc4070e02daa16d93152847242b402d580b5a042002050515518f69b5b444782ffc180c05a50557826ec0e84992b44eb99ba8e3b223d839060fff0e5107e685b7232bd38308658030e158588480125108dc0946022725b110d6286a61c0d0c564328a195138308652032a830d81a5c0d370c9686368200213e012cc09a6426b2263810be04094e40a19450bea05d0432906918e3b90f082af0b7f820022db9131c098f22090669433521948194e066d066f90ef84a3112f8e322164038cc0fff22130482425a8707910be0441026a2245931e019a616de86044302a2fec8d6c43c1368e71361ffe1c04471783bf81e1e0f1643c601de90efc9c5942f40f07883f234fc0d720494449d86d1c389a85990783a3c390c24055635cb040145b7a315d3846844e4357235791abe86b04358a34fc0d420d46035201a980d7c06c206c70365c0dfc0d660365035bc1bcc0e060252223f90b6c8b5e0844a19080b4a0c074232a2eec0c04840a020e020f8133c04ec04dd09e68878211390d5c8d3f035f1aef825a82abc10be04d44dae04188653865a8328a6748e0a42abc10be2b3a18ac8651432a219480caa0d2e069b9c06862b219f119f68652065701a680d300636464b862482002100516de8fff02b486f041fdc07f9039681d801f0e07d407ef03ce90c3a1bd442f4067500fcc9090024a211390d5c8d5f4358a34fc1a8c06a6069f01aa00d840dbf06e306f2d1bec0e0602b402d583794945545dd82ffc0ae204ce02150209d082818a308130fff1f7f0d460ded06044302a17e40bf00c7b42fe0b96869f81af82524315d210606044324041fc1bbc06f4070b062a42d846dc1178c107e469f834f80d5006b9035f01bd009289af0049d86ec91e7685e80fc1048245b726e6d0bd005e605e381e551e7e0e3603a701e581e6e0f2f079b22dfd0aac068d468f219480caa0d0e066386b7448b4100516dc8b6f42b48129121061aee4844a18110c0a88fa0227217d00bf20bef07b321f341f8c079946af21e91172c8bce02f201a84149e04f804b3017880bc20b7f46a781b041b76042a0346a1300156c08274329020fd19bc044009c91b6607dd26d1c878416d50de08d3f035c81af8094812521a7e1bc236841b5421e10aaf042f83d9d0f5a84b504f78106109ac96f10cb5040042412489c33a804094228811482c7411390d5c86b0469f81a900d7c0de6025226bc92112859902d285b682d2908982d701139094886ae469f86be824122db918ac8afa02ab06c551a7e06b9035f0125112761b2645bd0319c0c680e5e03b103ced1edc9afd430e81848188e8d2e4c922194808820cc6122d1b0e0d9186c587b3c120918ac86120d8ea2cec167c647e080084824d72a10f01c6c861d0c77a16b8252410050d5c06b2035b0227935ac190311fd0482462b214840e400ea707bb01e590f60861d03090311d32368d2f422e012d4194e06760a090b6e45bd039780ec40f3b47b7264640c3a0612188f0f6743091ae58252216b83f24166409488c57484184225089c8605432101ac1238416da110c245a080084824cd086b7035ba09164228011482c042d1cd36c34391a1e8652065381a681a5e666e35a8844e0e730b6e462b2676834d61a6145e301798178e1ab6428a028ec0a3c0795479f81e581e6e0f2f079d83cd90c3a061205bfa1a351a3c8652032a834b81a6e0c46464b94ae8d3026210d59c34fc69f4100509048b6e42b4855e81cdc0e7b073f03a180e8a0e8f071301d0916fe85560346a1a391a3c8d1f43290329c0caa0cae0687019e0198e06740d3fa34fc1a7c06b906df837180de80e16024a215a01276091645a3869b41cf499e40413a1d05315285ae0380a2b991a8c0429036284da8200a1ac80d6c0d87036c811f909b489b644c3820f808ca85010283027f8153c8a2f030e814c450bc1848116e160618ae8524029281f300e7c8f2e428f02a790db294e21b6d1a5e02270e768264850d828f0621008028b6f42b4864281cdc0e7b073f03a180e8a0e8f071301d090aac0a2f0cb4066840e82861d0d1b234fc0d7206de06df837180de80e16024a215a0237405ae02ba22b99315285e102b0210a40e02909709b504004200a120918ac8c5742b481ac80d6c0d87036c81bb40de00dff023f2115833d60494449d816b8122c967302da22d1c153c85aa4321014c40a72063e0302a301d2fd885ea05fb01bd50dec86a106a3036f81b8e06e102b402b990ac0842902100102809b084094232a12f008820501073ba14a833de86520673033bc0d34069e04ff046390c6c850c4697a325c191c858a06538343c57f419941a5c092f4543862486bb21af11a8c06a6037b01c38237462a608c204be023f21ad90d708d3f035201bd00d8c11ba136d04d002f4028d8339e8556022707428328a623d0ca4064c069706248227039b81cf6073e073f03a180e8a0e8f03a4038980e828742490f8624432628414042f815950ab80aba0cd099b982210e778cdaa147032c4193b321304824c6ea28ec3352197d422b022d808fc8916435b224ec8e1c1ae424a4120908840441073ba245914ae093b0ccd04948663219910ca40658069701a70325a463a08028569035ca1ae91aec8d77435e234fc0d420d46035201a980db206f906ff81aa41b0c0dc7035101bd80dc4070e054f2209d0ad018a942152515509e456aa16dc99734697234bd0ca40ca703468196816fe896e08310b6e462b24620325a06364c4b834dd0830865504b7034785bfc1945311e86520326030781a5c189608028b6f462ba15a432760494435ca1ae91aec8d77435e234fc0d420d46035201a980df20dff070f01aa41b8e06a2037b01b880e1c082742b4062a508548ae64a2aa178816ce05ad060302e5918f685d202968644829b016b8094886be469f81b640dda06f00b398a9e829b14328200264640812988f432603078312c10010c2419240312a1930311e189731410d2f4c8ca329c0cb4626a0c3a63ba0afc861d0687a4814623c64640c3a311e08008d2e434c21948195c0651067d990b8200219a50cd88652032c019440cfc18910813051e2af50494435ca34fc0d6406b60232847e820e0465848b8123831128514051d81478089c63760ca41a360caa0cc7122d0fff02cc8fbf85b7a315d0ad20b66463701920883c194866341ca00800855603090311d1a5c8d2f434c21948194e0cae03288196819f6189a0c4883adc1f3c102608008fff073701ce41cf60e7e074301d110e8a0e26073d239d90b32074243a0215580c2405e8030e8487c188e98910697234bd0ca40ca70328819681a1e0409442f8626908b80ace42b6058187ff83d391ebc8a4f027c025980a6404c404d3219a50cd486520653819c019be09df484d04e485b7a315d0c0a860445fd017f88d742aeca13413912f6e19aa313410260cd286520673033bc13fc285e10be04b5022e0418832ca19690ca40ca7034d034bc8c7410b4157615960ca286544329019541a5c0d37231d16dc42cc82cd80ca018834227074882b485b85089c0e6e039c839ec1cfc0740474301d141d1e0e2603a121558309616e0469f834f81b3c0da706d7036fc1b8c06f40383038580ad0186642ff05748200a315d18f68a5f05a7016d10de48de646f3a35180d4806a606b7837d80e0406dc023f25fb0153c88be045f8209d13fe145545ff814e92dd02b9a08028c5742b482d5816ce05ad0bfba1bd10dea86f646f7237bd1a7e06a106a301a900d4c06b603600361c0d9206d9037c837fc1c3c06a9036a036bc1b8e0e0e037081c300da006a5023f215a018f68456024c022f8093208bf089b2209d1cf489ff0210018480a32180245fb02ffc17f40571021521cf10a748c3e04c384f501cec85e804f7860202f6c06054bba85ee855d030dc17748c4746932194869742dbd0c088c0745e3017440bf2121f04c305bc01cec92d809b10c574b9605fb02fde8d3f070b031ed14be5f7e0d6c047e424c97df85b7a315d23740605430222fe8172c8bef02eb031ed136c8e16469f8d878200a2dbd18ae8e7642f4028d8243e17a90bd9031ed2f908bfa05cb22fbc0c0a85d20322238791c3e8d3f0350834f81adc5eae16de856903022301d0ba20b9642ec85ed808fc86b6435c234fc0d480dbf06e3037dc0ad05156194e337e08ac08bf073d21848bc9410051c2c870c469f835180d6c06a2023f222f8413c100516de8420020505d851a7e06b603648387808fc8456024c022fc1cf486120bc081811180e85d105cb22efc177c17890855063e02fc839dd149e0966098f01411231c92050ced05690354a1aa90d420d46037001b900ad05bc216de8c5745ff82fe80ae2073c45cb227bc2eea060545f7817e0bb742dbd18ae8c0605d38174809d80644073ba31ed149e0966070ba14110d42067643548329c0854866a04c389a685b7a315d0ad206a806c7036fc1b8c0e1602b4031ed2e92047e46b721a840d5a0d7b070f824e9089085f90302a301d0c888bfa20a50b6f422b01260117e0e7a430905cf40c088c0742e882e59177c2b9e16de8bff05fd015c41376073c45cb210a913de0bef04c3818150ba406444388a1a901b2c5be208028b6f462ba15a41bfe87004380a1c091a7e06a106a301a901a7c06a806c7036b81b7e0dc6070b01b281ade06c506db815a018f6847e452f81158093008be045f844d9104e8e7a4210018480a3216e4073b217a0243e16f045ff82fe80ae209bb039e22e59085489ef05f78261c13ae0e774527825980a0889a6433b2329c3354100115ce855c09582159508d8085f0a1284098200a2af808520c3e144f11ba026d24db096bc11383a0c1ad80de0047e424d05b487ff811383a2446400c0a91b60c091090024a23ffc089c8d5f4b66a35181ade04804b5c87e68200a1ab91abe8d3f06a3034f81ade0827445f048182b4811390d5c8d5f469f835180dbc0dbf06e3037d80ad059ea080285690214011390d5c8d3f06df837180ad02b9a08028ffe07ff815a4122e166f423701288128c044e4357235791abe86b04358a34fc0d420d46035201a981a7c06de06df837180de80e16036b01bb81ade06ec06fb036dc1bcc0e060413a404c153c967307f781fe10ad0167e0240a11842d0491902cf70b6f462ba18152b8418121ffe167742cd01f9928aa8ae645fd05608b3aa464059bc1815229e181218ae856902daa556c2da43ff81ffe10900b3483fdc2a941fe22bd68650083f252b50b320b36069f81af80d840d8e06cb836781b4e06de06df837180de806fe0383038582aa60c5742b4815a02c7c1645022721ac10d6295ee435201a981bcc0e0602da21908302c420c089c8605430221ac12b6086a41b6f040145b7a315d2c3890830844a251c0b5c0b5e0227235791abe86b04350835180d480d6606b7836dc08fc8a9e4a1902978190c09ff0232a26e8180e840a05dd830f80c048a2604cf09e68200a2dbd18ae844e4252235791abe86b04358a57b90a8a05360350835180d4806a60280035980da406ee06b7836dc1bcc0e06023f216d10c8410ca43208301d15cc8bfa02b022e5908140ba70507846586b7235bd0d420d460377036d80de40701086505b482b4835792aa41ac21ffe0fef083f815a41a7c06a8035f01b081b3c0da706df837181bbc06f40383038580ad010130227235791abe86b04358a1a841a8c06a403530387c1ade06ec06fb01c241b6e0e06023f212012b5606054302246d82b6056f6190c0c7b4298217f00bf02e5a08028b6f462ba12910a720c7b45f782e590bc405e102150209d08c42cde18ae8947032402a79190c31ee232056a216de8bbf099d040145b7a315d166e8462046302c1c0b08082744ff8565009488545029c831ed0c8885d105cb22efc177c10aa128e158905b7a16c128aa8bbb02b882ffc187c042a451304ce87ff82d7c3f3431ed0bf219120d202dfe0800867c433f219480cb00651033601025085a04c509ab0ffe07ff813402a9089170ab783fbc0ff0844e4357252bca724315d0ad2155a425102518089c86ae46af21ac11a7e06a10352038580ddc0db706f30404c0b6885b5454f2321c886c41f91a7e06f4070b0404c2a98954d484190b6835081a900ddc0de602d505b488dd12ae87ff03fdc25a21fa20e18404e210615290a52054e920fe550a0b3211961ffc0e160809854f01fee13100fd110b6098814ac87ff03ffc1fde07f848480125129628d3f070b0404c29c813ad444f21b19093006a4035c047e87ff03ffc212410130a9103fbc29ca1fe21ffc05690a7503c780fb00ff7084801251089c86ae46af2357d0d608d3f0350835180d480d3e06b3836fc1b8c0d7b06b781b141bec0de602b40531d26288ffe02c802cd808f007e24a74215700fd094f5062ba2b9d15cc864805b3831ed14be24ea08028b6f42220209d15ce884f05dd81361174e17b60d7812522124404e0ca010b629cb14b64a6f21940089c86ae46afa34fc1a8c06f4036293ad87ff03fd82120536a190e16d20ad2049448490404c20fc8d3f06b3836fc1b8c056802272357d0d608d460352035bc1b6e0de60a6281205093416da08028ffe02cc84ea916ac05b448d601270169c10ee454f229b808e4842802bb07e887ff0420c262014a40a5607e8835701ad891e443b0809c193031b44a0424041940237412140302a1811222e8d3f070b11a1837a21bd91a7e0d46035701ad81aec48f60ad206ae46af2357d0d6086b1469f81a841a8c06a40353034f81ace06b9035f036781b4e0dae06df837181bbc06f4037f038581a9e0d6606bd81b481b7606ee06fd0387c1ade06c506fb036dc1bcc0e060809842d80ad0147143fa84eb479bc2dbd18ae8fff0a0e03ce91e7e0e3603a701e580f40144f024a24ac408fc8480489b21268093205b44325031ed16cc945545fd02e5917de060542e9064485b7a181115ce8c0742e882ef82f7424ec122e12b105b7a315d08fc8480422b016641e6c85560a178119528648545029b014e4128e0500063da16d10c840641086521815180e8a0f45fd02e9c2f742a790948852d21130400420a011840f2a86120a1285098204c18110ba2301e08da4ac209048651432a219480caa0d0e066381605168e245a08028b6f462ba3ffc0ad213ad4303030580c180734076783e580b820b870637818e80ff493be45e304f70104e9402448b84ac408fc846227830c5642b481251117c04440240a11f90b320466023922ad80fdc883f42ab012c8135c097a025f014490f5287ba42a28293c0a320612049d249ad0b44061a061b84c780c6c864c02fb0189518fe8d2f46538d3b89e301251092a12b049e9011980fdc8599090108df04cb8a2785178187425608466023604a1c20a287ba4663218480ca40d2e188f0569048b811b80900859902d5016d10b5c1faa08028569026d226d90c0a860442fd225e8139e0827454f2265c08520996029d21809128e2b9a237404da482589b68200210051ffc0fff07fd81ff80e640e6603b281d981e3e07c803e481f641fcc0fe707fb81fe11e7c9364455702abc0aac07ed49bc81025084013810777a14780b32044e43572357d1a7e0d46069f035bc104e8462090311850de50b6e451b811a824d68c3705bfa1a39223a347e16dc8ca6432b232bd194e0cae032c01a240d0c0690057b82dfd186e163208028b6f426d226d90998099705cb225fc413c100116dc8ffe099483bbd146e133942f302f1c16fe868d4347234791a3e869043290329c0caa0cae032c032fc0d120cc70343032bc268410ad425304d100812885e045708ef8216011a84774100108d004a502c6a11d511dc8af7422d010b0204c100116dc921f02b2a10b010bc04094328a1951195e8652032a819601a5c0d37034811b487ff014780fd092d109589310830d030dc0c6c8b7f469ba195468f42db90d348d374329019540d220d1e05bfa17d42e842d9c49d41005250004da44278472822721ab91abe86b0497a834fc1a8c06a4094001ae41b5c0e1606b781b141b6e0de6024a2404c0900847e426d222f8226c849a0816816d10b5a14ea08028c5743572357d0d608d3f06a301a901a7c06a8035c836b80de80e1606b781b141b6e0de6024a2404c0900847e424d022f8226c85b44413a192825ac899704cb053a85b7a136108548ba705df0b9685b7a315d0ad2091702d7011390d5c8d5e4358234fc0d4206a406df837180dfc0e160377036dc1bcc05680809816d515cc857442da216640bc205aa46370321c0c028a6f153d0466051781874935c10050ad2129d469f81ab00d5c06b2035b0361c113c8480423f226d90838044942cc812f0232c100516de8d3e037a011391abc8d5f4350835181acc0d6f03628120108fc89b6426d21664107c08274232a133412fc2e5a20fc8d3f035c81251117e047e48118d6f893f041fc9354100516de88df083f234fc1a7c06b9037a0209d09288444044f2357d1a8c06c504db2136912fe04cc172d1261163f06b90929a1251117c0444023f222791ade8d461abf0b6e4344a489d194e05e605e381a385bfc3ff824ac89fa027f0f3e87ff03a3913f639da08028d3e035c8209d09288997026d21b150d8c8d4603520357c0d7048f21bfe87014703234fc1a8c06a6035c835bc0d6204944896047e89138487c163e8564423402abc0aac0b6e462b2487c0acc9227058fa163111ae0608057ba10c51a0e86520cb906884344a1948194e0d2e069b046390c98189216dc8c56433e233ed0ca40cae034681a680d30118e431611b3862ba18110c900b66483f8dde8623a32b834c422790d5c8d5e469f81a840d720d7b049d049486538d2f83088b7f832906698200a2dbd18ae85690357235791abe86b0469f81a841a8c06a406b381ae41b1c0d9706ef01b040d940dfa06b78379809288b6642db231b80c900937024d0301d0c0888fe42e8811c90bf4881e02050213c098404f504dd84ea82272315d0ad206ae46af21ac11a7e06a1035201ae41bbc0dfa06db8125116cc8c6e032401928180e8a9e429705fa83782429824a41a906f3416d50de48de646a301a901ade06b0225b0b6f42f502f5c5cb4107855bc2dbd2288315e231c864c031221895186e060e16ff0c7b45f78b96862ba11390d6086a406db837980b688b4e024e031ed0c922a7a16de8c57428f0464d0bac104b05cb213690bf806c5463da35180c8406f20b69051e081209b68222089e889c0b6f830e862485b7231592310063646070303c623c325c0c3418922308113a1a8c35be08028b6f462ba15a40d5c8d5e46afa1ac11a7e06a106a301a901ace06b906c7036781c2c06c1036501b481bf4070406b7836dc1bcc049442da224dc0938049a05a702a7908fc8c7b4324814e014dc0c0744dd811c90a0005d1020502e590bf4861602f5013a90a10130a178e05e616ff064002ea05fa85b7a315d0d5c8d5f469f835181c2c06ec038482cdd147e113e05cb217800bf8062843200c7b85b7a315d0ba80bef03142323c63dc2f580bd22e5a11f40499153d06a106af044e884b0cde82ea82e98302c44202dac126088f412050930227a0b3205b5437821bc51a7e06a1035c837381bac049442be011800b4c161a126e161a194e0cae034481a1815ee16360ca4337a18ae8569035701bb40de0089e42da216d5126e064202cc85aa82168409830e82bdc2c642c9c7dfc40986f34301d0c0885d10bf5040945bfa32bd0cb01a421bfe8e06469f81a980d7206b121e50dff4703234fc0d4c0d3e035c81ac4214a0494449b889e88480494826e04e0862ba41f0859434fc70b442951a7c86a04351234fc0d420d46035701b640dda0dfe038602dbd18ae85b442daa166411f610cf063da42890c840c870302a301d153c8bbb05378602862ba15a418dc05aa449b844d85b7a315d0ad2049442d5231b80c840c870302a301d17760602453782a7911ec129213dc277a09901026090487c603f8891685b7a315d0be40be6180f0569035701bb4113c89370b55048247ff01f201fcc245a0b4a421a0b4c16da1bfe8d3f0d7304014219010d0413c315d1aec070c20c105b64302a18110c84064818f70bf62109064a153d04b409c30d460d8b06520ce1048247bb83e9848b411392050385a20fe1ae60c8431ee1aec070c210d107f21130409432c0caf862ba1ae41c2c049445af0c7b82fa0c07870321a980d62113a0de88d3f0357044e849b8494869f8385863dc120916dc9074048b21fc00fe82dfe16dc87c503e50b7f85b7a41b10ac08bfa05df060482b4815a016de8c574573216b420bc0c7b4302a181117de0bfa172d0c7b45a7049485b7a315d0b5a05ae063da125114be0b4e0573a30181776064442e90b96824123e580fea245a09048f7e03f289168200a2dbd1a7c06f4081e8209d083a097f044f22e590d6285e203530381830242dbd099a044e45cb21ac50bac06a6070306058200a2dbd132e04cc0413a2e590d4a86a61bdf040144cb0209d089c8d3e469f86ae86dba1a900d60113a0d8a8d4606af844e8200212091ffc07c803ec03f9808128916432a21954663c12091ffe0f8707ef0916862ba3ff81ffe100807f781fe10ff407c407ef81934193c31ee18ae8ffe03270327c0ca007fe03e483f9c1fee31ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17618 21713 == pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17618 21713 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 18] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 10] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [52, 32] (by decide)), (m.upC 48 0 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 0 (by decide)), ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩, ⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 23 0 0 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 10 1 2 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 22 1 3 (by decide))⟩, ⟨(m.bitC 22 1 4 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 2 (by decide)), (m.bitC 38 1 3 (by decide))⟩, ⟨(m.bitC 38 1 4 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 1 1 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 51 1 1 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 1 2 (by decide)), (m.bitC 61 1 3 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩, ⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 25 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 55, 65, 77, 78, 87, 121, 142, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : assign p 39 = false := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b39 b43 b60 b71 b77 b96 b100 b107
