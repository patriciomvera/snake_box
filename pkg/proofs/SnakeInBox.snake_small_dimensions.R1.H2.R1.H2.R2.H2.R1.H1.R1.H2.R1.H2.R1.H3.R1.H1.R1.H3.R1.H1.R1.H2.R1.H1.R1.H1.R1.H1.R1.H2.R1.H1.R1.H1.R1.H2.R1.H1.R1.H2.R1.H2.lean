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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 101715094462601)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 101715094446217)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 91882494582086001678942224)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322647)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 127007486173319) (leaf 137221566992417901101244610))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 44535120453701)) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 44535120437257)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 131406606491847)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 101553901350691461298454544))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4210951)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4210959))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4358437) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4227377) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4243795) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4506031)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4440531))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (leaf 131955623329876)) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf1056485f445b22096d0f2082a4c5ad223698f4c8f5a62d320ae496b4c7db411b20aa10f2e85f742d3931698fb687a8c196a1e8905d682e44175617ab043587f2c1856092b0fed858ec17f6168705dd87b6c2cf608b51c80835b42cea097504b683334187a0aad0bb18784c18061f650bca4c6a6166221a98fa28370c75912ea98600832d46e521fcb04d582eac14d60b6b0f0d85e4410120bf10b6c8270419220ccd04f4834c26e530c010fb685f2c12f60b910bd587eac1856162b0b3587dac1a36080905f885b6415b20ccd0be0879041a620d990bf485a7278532fc10fe5833ac12921fd105f88c0a671021f6a9014cbf247f822ac897e4c30043eda1fb117e087f2c2f960ceb04bd87904129209110bc887eac2c560d1b0b6c82b643fd209990b4e4eb2661921f8c9564c33ac729209490be88244417e224c98bc887dac2c561faa9864c5db419163c890f2982cf43c7a0b8b0ff64ad262ffe2d490afc82fe42f9d2d498bff85c5c3bf216e69ca4c30042f960ceb0f20825243d320ad9068d82c6c2c56092b0fd5823ac4f112c498ffd8301c2c0e1fcb0b1582cac19d61f6b06358de2612922789934882fc277133c891f8487e34126a08b10faa82d542eda16a31f8482cd479121f8d04c687ac411061ef506308782c14a609d29e44c222c19160a530f2985d2c2d962e3104c98248a7e13176d0b51827cc3be60a530ba98362c159608cb17188268c736125098f518240c1126166d1fe085eea7c131e230ba98232a6c13179105d585eac3f960c2b0675877ac2b9209489a04c794c3e952409862187fb270130a5306594a02618021f6d0f51832d4175617ab0fd5821ac3f960c2b0b15824ac3cd60ceb0b8d87a6c2f760c1b054d857ec3ed6167b04a4859b416da1763044987b2415921e03048185fc418ba0a71057e85e0415021f21050c8edc61af21dd9055c4cdc6172223718f51832d4175617ab043587f2c1856092b067585eec2bf61edb04a4859b42ec6089305498780c2f2a0ba5057e491c610f6387196508252250e3092b0b3d4c1c61ada0a7b0b3d858ac12561f6b04358da4257631f6d055e87af42d393db185e087b525b631f6d122887a8a4b632e311cd8c264c12460d230f618fac617061fec9758c778c6d631f7d0b4e49ac63d460b910435824ac3db6167b04b685cb4139238b18ef18a2c6192617949858c7db43d460bc51c9882d747482169d056c827f41a361de30b158284c14f6096c9c98c2f14490216d89898c24442f21213191c887db27c630dc304914b8c62eda16a3111882d8c2e061f030f11488c63d260ac304914b0c648620b909a18c58ac3ed52431860087db43d460cb505d585eac3f56086b0fe5830ac2c56092b0f35833ac2e36179b0b438306c15360a5b0afd8241c3ed61edb0b3d8252412da1ec904e482b242e5a179505f88778c192608e50bb28780c3bb20a710402831741502169d057e82d0c157a0ab904428286272a31e3d14a8c2cf43fd9315184098257415f93e518fb687a8c17561fab0fe5858ac2d0e09bb064387b343f8a245197c885a74107a09fd04518204c3bc52f918fb687a8c12ba1f7d045187c4c3bc523918b5e832f42d392d918af8833242f292591861585eac17212991969085eca63230d5d0b2e8340a7d23221106b64ba4611922f109b48c30244d2308c90bc84ea46199a0d6d043d831ec3f960c2b067585cec2d76094904fa820c4165a0b0c9788c7b24161937118f2985d4c19160b0b0f7a8363246230a530bd94f4463d460cb505d5836ec10f6179104b6835b43d920a131b08c33341559261186d08320274230dc30f7a8263264231e4d0fef488465902167a9e08c780c12060c5d057e49046190238118ff68a0463ea608d30425480463ff616070fe582cac19d60c6b14f04af863ff616070fe582cac2f960ceb06358d28453c309490f6485e4243c3212104a44fb8613b208389770c7a8c4f8229a09370c7f2c2d0d3ae19a5085f2c10560a2b0fe5830ac2c560bab066d836ec2ff609871fb0c7db43d46096d06b6833343be23e610ef18a28414261e1306818780c2f2a1ddd0fb28280a7cc31ea3065a85d8c155a1ec906c84a9863eda1ea3065a82524155a176305098784c1a061e030eee8280c3eca17950b78824a2774317790bdc4ae8611320c8099d0c2824163e0c7f0b444b6863eda1ea3053e859f43c0529a1865a82eac1b7617910f6482ab26d430a090bff8227c2cfe16889950c34b4584122a1859682db279431ffb1650c7f2c19d534a186008298412c21e409450c7a8c2dd6098710604fc8616da0d03048189c86142608930ef14ac862dfa24209990c2a4c2f29232184b4830e27a43162b068d4b48614a608729a90c28243dde165f0b444a486172222810b43484867f820cea9f10c284c3bc52e218b758261c584126219fe08c88274430c81046987d4a64431ea3067585a1c584309491a10c5eb43bc5242184be8780a704316070595831ac1721202184bd8ff063f962fc185d582e426f831ec904a449f063f9616870ef14af061412176d12e085a2410fe097f0ff6497062eda0d1f054f87fb263831f6d1360820d42bfa17dd048149b06196a08b50fb687a8c2cea0dad17a08778c1a0609030fbe857f42d3920c18ef185cb412912f418fb687a8c1b5a0bad0ef1825243f4a172d0f3a8580c3bba091314a0c29742d393141850485a7c1afe16889720c28242fde0d3f0b444e90618021f6d0be5825ec6f021e4106e087fa42f22169d0635828f41656160704814de063eda0d9905c885a7418d60b5d05958581c1a053581860087db43d3209990f2085a747d030d2b059587dea6d030c010b4c87904172217cb1140c7f2c17553c818f6d8b2061256086b05c8492061a3638818b1587eac172130818400828242ffe089f046f859fc76030c810b448254c46030d530f194f40614121fff0f0f85efc2d1139018f5185ffc3ffe22010fbf823fc15fe091f0fdf8364c2f261de29100c7a8c2ffe0b930fc98214c17fe0c9f0f3f87bfc3bc5) (ReplayFast.packedGroup 6 0xc2b0b15824ac2cd61f6b0f6d82fc42f2a29850bd28584c3ff20d310aec8780c15021ddd0be18280c2c8a17990b3c49c3618021f6d0f5182e44125217ab0fd5821ac18d62ef5068a82d941856162b049582cac100a166b052d82eec3ed61edb0b3d8581c17e2096d05098a98418261e030b3a857f4106a169d0540879743e0a0d309efac5dac3ed60c2b0b1582eec2db60a7b06038a98412d92ef5865a85eac52aa086a9d7ac7ffc3efe3fc1065a85f2c11560beb050d85e6c3cb61fdb0b1d85eec12f60b070b43822d472020b910bd587eac10d60c6b0615858ac12560b2b0fc387dac137616fb064387b6c2c0e0bf104048ead41a06090316d8886d46f6928758b098778c10ca09fd047e85a726f6b0c010fb687a8c12520ce50ef187df42d3a0a3d061e82a843c820a310f66486d63d461e2904498dad62f2a16130ef14ead6426222b4955ac7db43fba0b98915ac30043eda1ea30f66828c42c621e0d0486879043ff2253504948345419ca1de30489831742d3a1fdd0bee82a824a6b1e29191a87db410da35450eee831d43ffa17c3055085914173132358fff888d63f5a0b3e9e1ac778c19fa09129a1ac212c3fd924358400827cc17e60a5304698314c13660c8106d08ef561a320d5895eac5ffc3ffe0859112a87a247daa1f7f047f82e4463ab0bab1f52893927dab1ea3065a8ad541452162905c882eac2f56086b0fe5830ac1256168705dd87b6c2cf6390104b6835b42f2a3b558f098d84256ab2fc10fe5825ec2d0e3901132a8d95472ab382116d04a5561856092b05dd859ec155a096c9b2acaec45d5126558bff87bfc54ab3169045f4c956130e3900912ace084652a24a515ca8ff0450a938558666834c250ab17ff0b438e4044f2a1eff108c822fa4f2b2da1108c89a92572b17ff0fff87dfc11fe212104a48c6943f9616871c80893946d721791058d82324125608eb05f84ca562ffe1fff14908e404512a1f7f1a72823fa512b17ff065a8ab942f1e08df0f7f8848412920b9105d585eac3f56086b0fe5830ac2c56092b0be5879ac3fb6163b0ef587dac1a3616fb0b3d822d478ca25190bff821342d9a08f1051f88b9413aa08bf1af289f963d461e750b3a8224c3cda1de30fd2857226bcb0c010fb6824443c821e750f908777411b21e5d06de49b9613d609489d72ca48472012ae584298b68469c922e596d28bd9410a634e585c88939617561fab1472c7f2c2c56097b068d8dae25ecb17ff0b7f8848456c93b658f09825b256cb0cb504a48a48472022fc10fe5879ac3fb6163b045a82e443f56086b0b15824ac3ed61edb0b3d8d19478cb0c09056482db268cb0c010bff83334557216ad04b689ac41392172d177085e542eca0a71045082dd4117d2da58bff8e084423224a51352822fa634b0bab05b589e227d4b26e11c804ba9613260b629b52cc0a4101126a584298aec44a120d0304818f4443f96168718584929612f60b7b0fe5858ac17560b6b0b758de226e4b0cb505d585eac3f56086b063587f2c1856162b049582cac2f961e6b067582fac2f361e5b0bad87f6c2c7617bb04bd82fec2d0e1f2b0b35877ac14b61ddb05dd857ec3f0e1f6b068d85bec3db6167b0b038e4045b4208b518e2835fc6d721ece98e2c7db43d461fff13828573c3f9e16c705cb82d3c105e3e4504a48c6a417e2080916c882b241992096d05498778c2cda35450afe85a743efa0d0316a2c2974122535458fb68240c3cea1e03062e85f7417793e458ee487a2463521f6d0f5182fc410120b51066685b3c16aa3e8506988a6141a2a0b650672878a4100a1de304b68284c18262a6106818780c3e0a15fd0f2e82ef2530b179504948369464413e8584008250418620d4f05218d214590a0c809142c240c18ba1e029642c36c44351348585048314c12a60a5306a985c2c3c660c0d0f1685a224e0b0c010fb687a8c3ffe0cb51b5c82c0c2d06098304b387cdc2d3e0c1d0f0e87d8c15c60aff17dc858f44ef21e41140287a2463520bf105188c1e2500b16a3065a825242fa20911060482fc4199a0b31053885b54177e1fc105aa829a42eb215e905f482914195e0aef068a87c94198a0a430ae48eb24145a0ac30f618bc6416c6099305be8348c3fc61f4b0f298772a4ef32c7904a48352443522979059882efc199a080892bcc7ec43d321e4494bcc7d141b8621a90598826c4785231410577858cc14862279852985d2c3c452c79865a87a241762080906668c1e6155a096d05d682afa5f730c01065a82b642db20d03048182bf42bd21f390f2085e543d320ca10b4c82b9414061e290b3a4dae657620ad91d2085b6255730801060085ffc3ffe1dff05ff8299c2cce0d37059b87e3c113e0c9f066f859fc3cfe1eff047f85f3c49b217550faa82d541b7e33d906408208460721f7705e28333417220bab0fd587f2c2c5617cb0fb58790414620c08941ccd0c414f530398bb687b1415623ac90f6187fb4171637110fc54cf662eda165305a987d4c3ca6175304698322c1616084b0f7a87fb46db31ec304c649b6618021f6d056c85b6413321e990b4e87fa43c8124d9840085db42ffe32990fbb87b1467320b3d0f1e87fb41b160b8b0bc587e2c10960a530f298354c2ea608d30fe98322c3c660b0b0fa98a1646d420b29122c832042f4234598ba887dc248b309a11c2cc2ac42ee128598400822c41a520d8d06b885dc43dea0ad104d083202673308010bb68fc241a6a09a10bd08320418a609530fa98294c1aa608d30ba587b2c109625b0994cc5ffc178a08bf18b48c6a442312499856187b0c16c61fed0f658fc661aa6178a978cc5db415961ecb05298354c1896178b0ff6835f410b935198f36857224a330c01101482b643e420a70908cc2e4417561fab04358d7a43f96162b0495880a419d6175b0b4387dac1a361edb0b3d825247202080905f882b642fa22d9105648da0412da0dad05724d7a618021ea305d587eac10d61fcb0b15824ac2f9608ab067585d6c12f616870fb58346c3db6167b04a48e4041012)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa530f298362c15a61fed0bb48230273a7176d0b51888c46d260b631e9187b2c11820d530bb485e2c3fd922d386298f88c14a609930bc18e34e2e960d229469c30043eda1ea3065a8ee4c12920ceb057585bac3dd609eb0fe5830ac2c56092b0595833ec3ff617870655878ec14560b7b051d82e1c3c8208b5195182a842cea3545051e879b41b5a16030b4e8778c14ba0da504894ee4e16ca0bad049482fac3f962d93866d836ec10f639cd0bca4a64e16ca298498c9c200466260c811f118da4e1326178306914ea4e10020a4312498348c13263e231e918828a49271f4b19898794c15a62b229049c370c5dc53f1385fa8370c3e1634090f114ec4e66262b1386e18788a662708010ba58232c14a617530629877cc742529138400832cc13660a5304698314c17e63a1398918320254270bc515ea4c84e12920ceb0fe5829ac16d60d3105f84e04e13820d309409c7a241712322304a287714178a0b911bb14ef8e14a60d8a95f1c354c67c71e330b4448f8e3ffe0ccd0fef4b78e3eda1ea3065a859b42ec608931e084878e14a616329f71c229c5dc7080105aa8290c3c46174b0fa58232c14a61e530ba98314c15a61df315918c48c3dae179f06404dd8e10021fff0bb38339c3bce17e70b0b8245c1a2e16470af385b9c199a0a17040b82d54148608bd06e18fc243c4631230ba587d2c14a61e53062982b4c3e160c810fd08ac8c13a227a38b9a8ee8e136a0c0c95d1c7ffc2e5e17af0f92823e42cd20a65048c8596419660ab305298794c10e61fb30fdc8ac84127132a38fb687a8c1a0609030afe82ff45d6138a38eea8b212514709391851cf6f4156520a39591832027e470cb30529859cc3ee617f90f424ac8e3f420d6904e8823027a470cd305698d48e14a61e53056587d2c5c61312386d0877541a693e2386298254c14a60d530ba587b2c5c61322393b6833342d9a08531c118908e172208969c11c32d461da0b910bb38339c3bce17e7040b8585c1a2e1f170b238285c16aa3a43107687f2c2f96179b0f2d85d6c3fb6163b04bd82c1c2d0e08b516618f30e17fa09749661c30043d461de30fd285cb412da0a7b0b3d879ec2c56092b059587dac2df60a0704ed82fc44dfa17950be887f443c821ff91aa287ff415ca22ed0b3a4e90e18021ea3065a85ab43cda0dad1efe825ec1af60b7b0bbd87dec3f960c2b0b15824ac16560b6b040d8786c19360cdb067d87fec2f0e0cab04ad87d6c3c761707061d8261c10b60d2b05f8822d43bc60b51046485f4419921fd116c8879042bce1ff904108290c198a28030b7e87ff42bfa0c7505508279c15ca17c30f0c895e42dce08bd0fbc8880c5b7a0d031aee82ef2440715d50f61857743c46164b1c01c294c2e9528038fb68240c3c06163d062e833f47e12161910f685b9c46d208d89efec7a8c4d3a26fd1f7e87f2c2d0e1de30fd28fdf27dfb0b6b05f8833247ef926fd8fb687a8c57620d030481857f42d3a1f7d05ae8778c2db216870fe58786a7efb0c010fb687a8c2dce08bd0b628fc24657a29bd0ef1889f42bfa169d0fbe8340c14ba09130bc387e1c3f960c2b0be585dac7579227d8fb6832d412061e03062e85a7419ba2dbd05f882dac11d61fcb049587f6c2c761efb045a8d5127b7b1e530fd94b6f616a21fd10af38290c527929bd860085a1c130e1fcb0b1582dac14563abd85f885f443c8132bd860087db410420a81186e87f2c16d60c9b0bc382fc416a208c90fe88579c1486303d04818780c18ba169d0fee85f74647a0aa0949ec2f8c19fa1ee70f92859a45e32090517188d02416e5323d865a832ac15560c2b0b15820ec127608b510f64c0f63eda1ea30ffe857f418ea09e70b4e87de46bba0d030fbe823f45db935dd8fb687a8c2c061e5d052e826e412262edd8f738778c3e4a16690f438241418560b7306558794c15420ab30f0c8596261bb1f6d0f51832d41156171b0fed858ec2d0e08b50ef18c97417e2176b0615836ac3bd61f870ae48224419fa0d030f018244c2bfa2940992ec7db416a208c90fe88579c1486379d04818780c18ba169d0bee879d26f3b1f6d0ffe857f418ea1dd904f385a7415421f790fbe878641a060a5d04898311c1256169b11f649a7618021f6d0f51832d43ff6080706038281c3f960c2b0b15824ac2f9608ab0b8d85d6c3fb6163b0b4382a6c3ed60d1b0f6d822d43bc60bf10fd282d44119217d10fe88b6443c8215e704108290c198a24ed0b73822f47e1221ed0ffe857f418ea1dd904f385a7415421f790fbe8786447db1eb90f7387c942cd209050b2c82dcc63db1e530559487b610021e7504ea886a41a6a09b10fd08d214190122ed860085f54194217c30f22493b657620ad9136c8f5a261db0b91060b483b616d6087b05f882b2412d9276d8fff82e44122d2b6d90988340c5b6209029eb6c848412921fff05c887eac6cda162b0fb5820245cdb33ad059f4d9b618020bab0fd587f2c2c5617cb0fb5879042fa20c089236c32d417220bab0fd587f2c2c560bdb0fed858ec2df62bad845a8af32675b0c01065a8228417220bab12d6c7f2c735b1fdb0b1d8c6b6116a167490d6c30042ffe1fff065a87a247d9a0bb10514858a417220bab0bd587eac10d60c6b0fe5830ac2c56092b059585f2c17b61fdb0b1d825ec2d0e0b5b05dd87dac137616fb0f6d859ec2c0e1e411c8085e54739a1f7f047f822d45f9a0c0906188a0b442623bcc9416c7db43d460d03143a8240a5f9b1fff1ee682b34779b0b3f15e6cd5142cea23cd8afe820d27b9b35cd109887b326b9b0d031f288240a739b1ea3065a835b476aa096c9f66c5ffc3ffe2121196687bfc54aa08fe9966cebd410a62fc11b52833342d9a1fcb05f58286c2e361e9b0bcd8796c17b61fdb0b1d825ec17f60b070b438e5543d460cb5045a8be34689a0b910435831ac5dea092b0595859ec2c0e096d1626c284c1a05344d9c1082e441a0609030435886d47f1b092b0f6d4be3618021f6d0f5189c34704232210f1482eb42f5a0b910bd587eac10d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32a30538822d42d5a0dad041082a046a8a1de31dad87c443ffa1603069687d543bb20a171d4987ae4576526a796e385bc4704e1fff145382cfa794f176d0fa988c1c11a609c31a1a4a29e4242094905d8858a41722246d1393c31ac165616069593c5a8c18a6095311838294c1aa616c30ba587b2c624f369305b14849e100208f90b348596416b217190fd083204604e0c5306be8217414a60c4a9c13cf71c43c1282785ea87fb2604f08010bb685c643e3224109be3c32cc15660a530f29836cc3f663ee09ee3c58a47d212dc7926382134598e1fff19084a71e14120d69178387e84182209591363c5a2443c60cb29563c7db412060d030efe8dac2598f21e11e2d8d91a498f1fff120387d1c2fee1f0f0b478263c15ee0bf719a3822f43c1d334797e087f2c19d609490ee48f16c6c8e0ccd0f0785c3c7c8f0a4305aa8d3aa6c8f0c010fb687a8c710e0b9105d585eac3f56086b063587f2c1856162b049582cac17d60a1b0b8d87a6c17f6166b054d87dac2cf61607049485fc416da17ad19108284c1a5a1e0306988777414060a8104e085f042f3209b90aec859e2710f21e105c882eac3f960beb1f754bc1e1ad21f550fd0825644eb608c09983c794c15a5230786298a5cc4a0d2d078faa87e842e6925078b518314c12a60a5306a985d2c3d962c069b03c5a8c13e61df3052985d4c159608cb1603c2d8c680f1e9304914901e10020c010fb687ffc196a307b0bbf833fc1b4e08370f0f8257c2f7e15cf06e1895ec117a2573059f8848412920b9105d587eac18d61fcb0b1582cac2f9608ab050d87f6c2c763a7b0b7d8581c116a16ad153d8d5143bba1ffd063a82e6415421e4104a08e28c1901257b8fff87f7a72f7162b05bd4a5ee1206317b8681885ee19fa08fd173dc778c13fa169c933dc7f2c74f70beb04944a9ee3d46382104818224c7f8217bb04bd85a1c6546086c983dc876c2c7a2fc10fe585f2c11560ceb05f5825ec129221eb0ee48a6ec3b9e08bd041f4a6ee1412176d1d9d822f4167a1e3d06a787f3c2d8e0b9705a787b3c3e9e16cf0ff682d541b16178b05298354c2e161e331bb585a2276770c010bb687db4196a09291c108bbac644209030681857c41722097d067e87df42cde0d9f0b1f8333c2f56092f0b4e85cf4127a0c2b0f92823e42cd20a3d061e87fb43e560c1b0eed82a841b1608190b6a8790414a61fc10bd982044127121db966d8577c78b621e09b6dc35b410f61fcb067582fac125209489e6dc7f2c10f52cdb942d8956c43c124db8faa87e843cde0daf06b487de411820b5913adcc7b415a53b5b8400828247912257306408314414a20b8c92adc2e441756086b0fe5824ac17d6167b04948a7ac64420ccd069682db244b70d2d19104f16e175a0b91049482eac3f960bea942dc28242eda16a30afa82d546a361fcb067582fac12921dc9164d857b43cc609630bd3828dc3b9e176f1bf58370c14861e230ba58924c14a60c110b1985a2259372e1b1c4d8b46c3cdd389b850485a8c1486371b0ee685f347e25371b84008282469d609e10b638370c7dc62d1b85d6824a26a370c0105d5829ac16d6179116b58e04c2fe12e1b850485a8c184a08270f2b85bbc169e086f06e18290c3c463b130fa5827441ad21e5305b9824126fd7176d0af685e9c146e1dcf0bb78cc4c1b860a430f11497ae3cde0a431a754a7ae12520bad049f487ae199a3eeb84948bbae3d463821191082e441a060a1304358a1c416d92ceb8b0885a2269d7080105048c2cc4ed6376b0b448214414a2080c9bb5c78b46d95276b8b8587c2c14a61e53056587d2c76652d6b92b582e4419cd256b8bb685a8c56e63acb1865858f4167a1e3d16d5825143b8a0bc506a787f3c169e1ecf0fa78773c2d9e0dc3052187fb41b16178b05298354c2e961ecb0b118f6ae3d262ea496d5c832c484639aa92d5c7f2c2f9539ab8600828242eda0cb515ea85d9c3bce17e70b0b8345c3e2e1647050b87fb416aa0d8b05c585e2c3f160a530f298354c2ea6170b0479878cc12e63fcb0fe585f2c19d61fdb0b1d825ec2d0e0949045a877242d121e2d1b658579c49e61e41060b8ca8c175a0c070b3a858ac19420d1b056c4ff2e18020a6b05b58786c19b60bf1056c85b643c3217c1069883014160a17f90bca87d141b860c650f424db2e14861ed106064eb2e3d46092506928267c17ce174f05e285e5471970cdb147285b6a61972f4b1065c2e442dcd3f4b864c836125e970bc51211830043eda0cb5150985d9c3bce17e70b0b8345c3e2e1647050b82d543e8a22d318598305c1b862d8b0fe5833ac17b61fdb0b1d825ec2d0e0949045a8aec4175a09750b3a8ca8c187a2b8b841a83284180e3d21056c4b62e10020c01050485a8c3d460cb5053582dac3c360cdb06dd821ec3ff60bf105a88ebcc12921dc905d685a24739a096d0f1685e54155a0a1306328339417c60d030f0189bf4157a16fd06bd82dec1856162b0bed878ec187608b50b3a820d41942082105408236419020d3104f483044180a1ee705528fbcc14a616730fb982b2c179617f9171882d8c130a1f4b0f4985c4c151a1e530f8585fd27de70d330ba587d244de71e1504914ebce2dd609eb0b1582cac16f60b871a79caec4654524f3861882fa417e20b6b047587f2c1256097b058d8aec42db12b73842c822f42d8a3e7305aa82e44142d257386298f88c52e70a5304c985d2c12453e7385c885d9c3bce0be70bf38585c1a2e1f17044b8591c182e0a171f848c48c632609410fd0834d413aa15d518598ceca57670a110f734cece6b6609c514698ee4c642535b385048dd8c3b8a32b31be982d442da20bf10b4482dac3b9238709559c33ac129132b385048284418221ee70b4487a943b922b3304a44c2ce2c66093305298234c2e9609cb1d99cda4c5c612b338600832d419d60aeb0b7587bac13d61fcb0615858ac12560b2b066d833ec3ff60cab0b0d878ec14560b7b051d82e1c2f2a1e41045a8ca8c15423545053c8aad26fa7176d1ce985d2c3e96) (ReplayFast.packedGroup 6 0x8a6bb00c7a8cc00266019c1082a4cf4032da117705680614c234a10be5820ac14560d2b0fe5830ac2c560b2b0ffd85e1c2fb61e3b0b75830ec130e1f7b16d08c7043c9a260eb000cf0fc2ece17e70b0b82c5c3e2e164711bf8cdfc4bfe0a2d05968e27c142d25ff8b5187a8c16da087b063d859ec3f960c2b0495825ec2d0e0dab0ef585aec3f0e0a070ef182f8c7a5e1ee71dbf8285c14860b4d05aa8a2fa76ff083115df8572266ff0dad060b48dfe1ada087b063d859ec3f960c2b049585cec12f616870523836ac3bd61ddb0b5d8241c3f0e0a07175f8285c165a08310ae48aefc7f7d207f915b85d0a7f7f1f6d04fa8ea44516e175d0b864aefe18021f6d0f51832d47a5e089105e083234102609430f018c4bc1a052ebf8b5187a8c14860b4d05aa8e83c145a162d199f8778c7a5e1ee7145fc849c617f0cb30f598294c2ea60acb04658ecfe16c62b3f8f498348a667f176d0fb685a8c1a260b63056587b2c14a60d530ba585e2c3c4608c304e185a4c3fda09fd0f4e85a72787f2a9f161fc35b416da1ec90b9682cb47d3d303f8400828242eda1f6d172f821343be216f1066685c9c15ae0bdf0b1f878fc187e1ddf06e188b4c6166281305218788c2d120bab063585d2c3e96166504d887f2c16560a530f29825ec2c0e1f7306c58292c1b0a09190f8c85c64135e1fed064087a7416d20cd50b4e821743bfa2420972fc205c553e2a5e932fc7f2c2f9634a0952fc35b416da1ec90b9682cb43c7e3e9f05308d284187e17cb0415828ac1a561fcb0615858ac16561ffb0bc385f6c3c7616eb061d8261c3ef631c10aef4fa7e7042179116d08bb841b5a2808954fc21ec2cf6229f8fe5824ac2f96086b124fcd2841721389f85a68e83a513f17ff0fff8cbdc2d421df1067887bc46c3e0c9f047f85c5c694217cb051587f2c2c56087b0b75835b412922e1f85d6822fa6c3f1f6d0f5187ffc196a3def054187a0c183a1f63057f8225c12c234a10be587f2c2bb60abb06dd821ec3daa0b6d0f8682ab27bdf1ea30fff8f9bc14c2176706738779c17ce17e70b0b8245c1a2e0b170b2385b9c2bce0817045e8db6c182e0bad06d68252419d609eb0fe582cac10f60b8705b68778c145a1e4d06e18f75c142e0c17069682eb448e20b6c9f37c7ffc541e09611a5085f2c10560a2b0f15834ac3f960c2b0b15824ac165609ab05d58326c2bb60abb06dd821ec3ff61e070bc385fac2fb61e3b0b7587c6c18760987065d87dec5b4232af0ae785d3c555f31c105674cabe3ffe24af05b7831bc695f31c10f37492be3ffe382f048f8252412521ea30fff832d41b220c9110978f4bc446a1de29e97c7db419fa09130f018340c14ba312f8eee85a72425f1f6d0f5187ffc196a0cad05098780c1a061ddd0b4e8b2dc3bb2242f8ffe82cfa705f1ea306b682db4145a23cf0b1e8240c1a06089305098a5dc3bc523cf8bb687a8c7b1e2ccf0ef685e9c2e3e083f04a48c7042f5a1de306c8834b410221e4d06e18bb8c137d2ccf840085db43d46214f06d482ea42fee1ff70f878783c12b20949065987acc2f5a0a530ba98778c159608cb05f1879345c61214f9b2785c9c15ae358e9b27ca93c184e09571ac74a93e3d46094918e0877242f5a1de306968943c409e08a71ac74813e10020a090428829443e1215d7062689dac14861ff49ec7c27bc5b1f31c10bcf4d63e3d460cb5178782c9419c6388f05564fa3e3e4a08f90b3482d6419660ab305298794c1b661fb304ec830e2491f17550ff64e23e13ea0d91065a83244596e28b69787c7a8c129231c10ee485eb43bc60d91069682044421e250f8ef78207c149a0b55164d4843e2bbe1e4d13078824c2d7d260f849f8e83e1b863dd69507c7ffc2ece0ce70ef382f9c2fce1617048b8345c3e2e16470b738579c102e08bd12fb87f2c19d60beb04a4824a46bef0bad060b497de2d56087b0470835b4128216ad06e187934619235370eea8ed6a65ef1ea30bff87ffc51ae082505928309c12ae1ff704f78587c123e171f0f8f8327c3d3e1f89067182f9c2e9e0c6f18eb8c5dc52ef08bd05f74c5de18020cb505f78dcdc16620b9105d585eac10d61fcb0615824ac3cd61e9b05dd859ec1ada0b6d0b5682ab42bea3ab70538820843e42167906e18793461923b5b0b5782e341ad21fa10fbc87bd43cb238090f054eade3c3209190b3c85aba456f095d052e8340a596f1f6d047e8340c3cba16b8945bc3004196a17431ed887c325e6f3cdb0be54dcde1b861e4d186488c1c3fde29371a9b85ab47d2135378fc68c65c13623e46949bc200413aa1dd50640825046c6f0c01065a82e4417561fab063587f2c2c560b2b0be5822ac14361fdb0b1d85bec2c0e1e410550822d46a8a1ffd0afe82e627baf0a4305aa89dac3c460c0d04e88cc4a63af084d066682fbc183e08bd05aa8370c4ed63f0905218788c6626249304e887e844f4528d78bff8bd5c3dfe3955058b4bd5e2ffe1fff11cb8299c1a6e178f044f8237c2cfe16ff047f85c5c2f9e08ef13cb821342be20ccd051f836fc117a0b5506e189dac14861e231a758cc4c49261dc904e882044181a0a2d1b0449e5e704e21e10bff8f16c117d23978fff8ec5c189e0aff044b8b25c105d2997918085e2a632f3c8904c687bd43c160d0b05298354c2e961ecb0f1187e0c5c612c978f1f822f47e2e084d0b788333450b60bbe9f8bce09c424209491e2d82afa762f1fff135385d9c19ce1de70bf38585c122e0d170b2385b9c2bce0817045e8e85a6c2f162904a44985e7c420d029d0bcbb9c3d461e4d1bb18305c63ce09490675827ac3f960b2b053582dac10f60b870bf8835b416da0dad0ef1834b4142e0d3105aa8290c12823b1298f3c2eb41ada267b043d4bb9e196a16f106e187934182e2b6705d8858a41ada087b053d859ec3f96162b049582f6c3fb6163b0b7d8281c57592b67860087a8c196a0949067582bac2dd61eeb04f587f2c1856162b049582cac13560c9b043d833ec3ff6096b0f1d82dec11360a3b05c3835b416da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e510bca953443bc61f2d0f5f82d54169a0a431f8489dac7bae0d350b4682fd2c7631fff065a950c43f9617cb0fed858ec2e7617bb04bd85a1c694208b515098573c70421fff0fef92ac47ada57c1046485e443f56162b0636829b42df66ab185fe8d51295630801060085a8c3ffe1f153c988344cce6217d10418879043d7e082105a68290c741e2b270b168320416c6438106b487e8415960b5905298585471a56731860087ffc6c12081104888790410420b910bd5830ac3bb616bb3ca0827d4161a1e4d0f5f82d54752579318f518778c17c651310536928c2a2631fff0418823243d7e179105aa82d34148617ab21c0830ac424e1f871e9785cba94630c010fff8d82412221e4105c887eac2c561f6b173685fc2a8630bab0af58206c19360cdb04fd87fec2f0e0b91050485a8c3d461fff0b5085d8412c234a10ae787f7c14561e2b0695858ac12560b2b0f8d8261c19761f7b37a8939442f2a54d106328778c17c63d2f0b9787c9411f2166905ac832cc2d661eb305298354c2ea616330fb98362c15960af304658f40416c61e93048a82f242eda16c306c28288c3e322408aa68c7db43d460cb50bb18324c11ca09030f018776418ba0a19057e82c4415716f51840085a8c3d461fff0b9287e94174a1de30b978344c11f2166905ac832cc15661eb305298794c2ea60acb0be987ecc16e608cb05b18264c3f060b7d06918241412720b4d06a0877429ca30a090b5187ffc3e2a1fc50f78822f4cf2215c9040882c442e5e1f25047c859a416b20cb305598df1c14a61e5306dc82994123216330fb982b2c3f662ba31e80824e42f920b7d06c285b0c16c567918fff828b4713e1ebf0f96827d4ba817391b6c89b8443c6e171f053f9c784a1216d918f51858f4ed221e4904928349416ae1f1f05c49c7848322176114bb85d3a83233acb042c91e84dd2309c50fe28cbdaed2366910feb9d442cd231ea334489c784ca2217611a5085f2c14561fcb0b15821ec3ff616eb06b682db45b42090331888224c3d1228a0b448dff04117a16d6b848daf043d455091b28885d84694217cb051587f2c2c560bab06dd821ec3ff616eb06b682db45b4263110f449be82c62309493db0878a43e2a09c50fe28a27aea231ea3041693602ca232a1328888aa7cfd420b6d04e29c4463d924760a888ded84162a1f1504e287f1451ad6e1185429404411ae09ef052f85d7ce3c24a1104119178294230a611a5085f2c10560a2b069587f2c1856162b059587fec2f0e17db0f1d85bac187609870fbd8b63aa0235fa128b09c7841ade1f6f06378208c8bc20a611a5085f2c10560a2b069587f2c1856162b059587fec2f0e17db0f1d85bac187609870fbd8d2ba8bc32a133f509ed84162a1f1513535c7863d460cb50ee28aa7c1ada0b6d06169338417120ce33bd08336c15b616db0fe5830ac2c5617cb05dd87dac69420aad0b188302299c31ea33db08aa7c134a0d6d05b687b242e5a47611a5085f2c14561fcb0b158336c3ff609870bca8b68415261de2a3b0c932478c97b61954f835b416da63611a5094d8642427ba0b1b0c7a8c2f960a2b0fe5858ac19b61ffb0b758261c5b4209490bd6878a43bc671618f0985e52a2c30c010f51859443ca20951042483124126e17890b2b877143fe20b6b0bb587dac3f960c2b0b1585eec2d0e0a5b0afd85b6c14f60c0706b682db4c0c21de30549836b42f2a1ea516f1581863d461e13060982212bf430c0535d05be86165a3e6114505de863d460925069285e528f433c810bca5ee86542621ad04a45ae863d46082321d0820b43fae4d80a1d0c20042eda1ea32d90836a4175209970ffb87c3c1b1e084f35508a84cfd422a9f06b69808416d97ea18f5187a24553e0d6d05b682cb43d9209c90b96998047d3d6aa18b5185a842ec234a1057b8783c2f960a2b04ac87f2c2c560cb30f59821ec2dd60987052985d4c1ada0b6d05658232c8e421e8905968a2842e1e0d1305a68c49a8e431ea3195098602b64367c13fe090c843e3e174f3190c5d84759543218f519f0843d122a9f06b682db4165a09c90b969c4845426490105498f0fae243176105308d284179e17cb0415828ac1a561fcb0615858ac16561ffb0bc385f6c3c7616eb061d8261c3ef62aaebe10c7a8c553e0d6d05b6920842ec234a130c082f3c14560d2d28e0520863d462a1305e798086d3021e133c605ff06180216510bcb82f142ec257c1981483022cf8308592e40987042dae6dc0b5e0c2dac3ed61fcb0b1585a1c14f60c071f90835b2db831ea305f78aa7c1ada0b6d061f9f6041a5a78c11a50828aca383162b1710587063d4646c104928349416ae289f0bca95b0619b6229f0f6d51b063d46564134608aa7c1ada0b6d06969e304694217cb051587f2c2c561ffb0b758261c5b422c20bc60ce0845b422620b460c30043eda1ea30b2883544126e1e8124a0834b4ba821fcb0b438778cc7020d6d063d859ec1856092b0eed85aec120e0a0732a0575063eda15db055d87fec3c0e6541bca09150640fe1f0cbca0c7db4196a31910f6a525063eda0cb505b6831ec18561ddb0b5d85c34161a175d0f6a5590618021ea33ec087e442ca21e5104a385f5c126e08b70eeb8290c169a0b551d07828b42c5a0b6d043d831ec14f6167b0fe5830ac2c56092b04bd85a1c148e1f870fb58281c3fe20b150f8a90e04424e08571e978778c667e638186d68275a870330bf0b515f606db022a9f06b65b606eb024d81954f82db2eb0361811c108b684d3021f1510d688782d30321e10b14878a45b8e21acb0c0c7a8c196a16a1053082584694217cb051587f2c2c560a6b06dd85bac1a620aad04a48784c2c521e291f37572063d12098905c48aa7c1ada0b6d0516827242e5a0b2d26809d80414c234a10be5820ac14560d2b0fe5830ac2c560b2b0ffd85e1c2fb61e3b0b75830ec130e1f7b16d08c704409e0d3f3880534063d462e5f05499240469420c3f0515858ac514149019c109e802e20376011a509680414561fa70b158a2841b5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53e90b9782e9419fa59591a50825843be217cb051587f2c2c56081b064d8336c13f61f1b04c39eda42f2959598f5185e44175617ab0fe5830ac2e361e9b0b438306c153615fb0ef196964143254d11db856966100209410be8832046c120c5305168294c2b963e2306528264c3f061fe2b22cc25ec87521fcb05308bf02d0b360991c1087db43d461fff364c85e44175617ab0fd587f2c1856162b0b4382a6c3f0e09bb26cc85cbc62f663998fb6877742c06169d0f2e98fc29b3308010fb685a8c3d461fff0f92823e42cd25c29065982acc14a61e53062982b2c3f660c810508824e412fa0b7d068182d8c42621ddd068987f7c2d3a1de337a8984645a896c998fff920241622172f2e1482df419661eb3052985d4c159608cb1718582663d461fff1a50877c413e217cb051587f7c3f96162b0af58336c3d761ffb0f8385e1c130e2b6d37a885e5419261de305f1984642b923d2f240485cbc12fa5c2904898360c870161198f9687b3282330cb536f492aa4694209610be5828ac1a561fcb0b1582cac13560bab064d8356c3ff61f1b04c387dec720264193a0cc32441b2154198faa85cd2c8330d91340c8340cb033173923f45a0663eda1ea30fff877742c06169d0f2e82cfc17fa1ffd0ef1877642f4a16b8a3f4c7db43d46282d06818b2dc19fa2e7aa9f4c23e42cd24ff0a1f4c2084e8d27ae936f4d2aa469423e810fff832d4694217cb0415828ac3f960c2b0b15833ec3ff61e3b061d8261c116a39010481884c46a8a0b3ebd74c7a8c3ffe1e8906a490ea43fbe5b691a50825842f960a2b0fe5858ac2bd6081b064d8336c13f61ffb0f8d8261c720258f10f01877c413e2097d24049bd442b92179505099eda6a9a21de2adb4c30043eda1fff065a979a43f9617cb0fed858ec2d0e72690f20822d4720209110be89bd446c122be10f01831742d3a17dd0f3a82cfabcd30c0105d587fec2f22091124048790412fa0a2b0f01858ac64a97269860085f2c2d0e1e411c8082444120627270bc85d1a63ffe16fd3cd48352487525b89050485db43eda1fff06598294c2c66087306c585a248112169d0f4e87fb411320b3f0ffe85ebc3ef21e65054887ee287530c0104bd87dec3f960b2b05d5834ac3c8234a118985e6a6a1520cb305298362c2c965aa905bd87dec2c560b2b0b758261c1a5609491c808d284f95221acad54c5db4e9521f6ca554cff04e5530ceb0b439ee8472027ca9858a87c543f8a09c517ab5d2a68112169d0f4e87fb411321fff0fef82f54138615dca854c7ffcb71160a98fbc8ef5281530cc305b15fca61002176d0fff9f924985208a50fa882ca43ee21fd30419830cc14a61e530ba98314c1b160ad305b987accb852172f2f84958a4c2520c8104109f0a4e71272890ff6584a62eda0d69252483044120a1fed05ce82302ac5308010bb6928a48e920c81252487fb29453176d04109f0a4fb9263c90ff65f0a6bf920c00ae14c23e42cd20b58a614c30042eda1fff290497c24a492172f38a499524a592082131e487fb4fb925fc984bd82dec3ef61fcb0b1582cac175616eb0695825243c82172929e4c34441b2163c985b485c6412b17dc9860087db419ba08990b4e8256411fa0a69376487f2c2f960ceb0b438790412923901068885ca4a6116ec986008326c3ff61e03064a8e404137209870688858ac14561e40a964c20042eda1f6d23a487fb419ba4a4906408254c1aa61e331e808772412920ceb0b75827ac3f96162b059587fec16f60b870b4e8e40411fa1e02a3a4c2da416b2161505f28200418860d230ba587d2c14a61e53062982dcc19020cd10482595262eda1fff20a487fb416d24b8905ac5c5261412178b2fc49312282931fff39445f9263ffe0d490454948242e5e0b112f8493c24b6127788ad24c34a411621770a524c35a43e320958a924c32cc3d667209052985d4c19a245f0a624c20041b16178b04258294c1aa608d30fe9878cc3ea63d010640834a419a21f70afc4de4241aa60d2919f15de2610021fff3ac482804e4125b89ad048356497131f7925045ce263eda1fff0f4e82da42d3a0b590efe87de42f5d75898fb690224b312169d0f4e90a22b31308010fff9aa2414a60c530b19832047a020cd1069487dc4167e0c330ffe85d4c2f5e1eb329445aa263ffe0cb33944d2824a5131f79058c83562851308010bb687ffc3fda0d8b042582cfc14a608d30ffe832cc3ea617af064087de41ad20b58a044c7ffc2bfa0b3eaf84c7ffcde130af5059f53c26ce123901358485a1ace135b09398498c2412055b0984bd9ac263f964b0985d583642e6135d092984c780cc61316070595831ac1b215d098fb6831742d3a17dd3f045542610ba1f4b0f298292af2130d8b0bc58294c1aa61fd30f1985dc42e623d00bf04c7ffc167e6e09865a8364417561fcb0fed858ec116a1e74ad04c7ffc1a324a09921785ebae4136af104005482611f2166921f882d6419661eb3052985d4c2c660c332678510263c8217cb0fe585aac19c148098fff820441622172f0f92823e42cd228a305ac53fc616b2176d065982acc14a61e5306c58292c3fda0c430baa82172c7e30ba504dc50fc611f2166924f8577c6100209a10bd083202ebe31ea3156385ff43bc545f18b19830cc7a0269f1869487dc293e3080105ac832cc3d660a530ba98314c2c660c3306408f40419a20d290f98825c2b5e30cc106c85abc619661eb3052985d4c18a6163306199b3c2b9e316c906c85b3c619024cf19e809d3c62e6254f1869485dc2c9e30c010b30835843c8158f18b3895dc2d1e31ffb132f8e082e1e317cb0515834ac3f96162b059587c1c130e1f7b15b655dc618021f6d0fff8208cc7620a2d056487b2413922be135388a84c2f2215cf05d585eac3f561fcb0615858ac3cd6173b0eed85aec120e1f6b0fef830242fe209c51c4f87afc3e5a0a7105409e50413ea4540b538c7a8c3ffe16a10bb082584694215cf0fef85f2c14561e2b0fe5858ac125615eb040d8326c19b609fb0f8d8261c1976) (ReplayFast.packedGroup 6 0xb59058c82acc9fe21e5306da82b4cd3b157a5865a87f6c2c7608b529d29ae96870a09e6a5d2c30048b0a1e40a9d2c7ff412e963a5850487a8cb50a6745042985bd417f242052c5282eb42f5a16290f1482e442cee0d3f14908778c1756086b18ea87f2c12560acf05f587b6c10c2298523bc85e543cde0d2f0b928584c11f25c290b349c01419660db905298df1c2c662ceaac52d0b142cee0d3f30528d394159d60a584309d7142bea4f250fb29a7129e4b1ea33812879bce24a0daf05c882eac2f56086b0fe5830ac12561e9b0b4382d6c3db6167b0bca825b41a5a08650ef199be42ffa0b3904bc5c4961b721f7904008fc24884a6a25064091ee419a224db06b48a71c1b6a0b1927f85a8963ffe1dd530548c48c19661eb30baa8294c2ea630390f458232c446209aca212c314c7c460a5304c987e0c71a570259fe087a8c2e361e9b0b4382e4410d6092b0f6d85e541b4a1ea50ef185764870a0daf0bfe903e2a78b0bc304fe9e3e2878b08010bb68a44ccb896dc5846693716a60a0d6cbae2c24fc16aa59c4b2e2cc48ca51278b9120856716b58a69c5a1c2836ba938b0c01065a879042f961fcb04d58336c980a0c90a762c7a8c10d62ef5049587b6c2cf674f8ad62c7d94172225eb04358bbd41b4a4cf8a162c7a8c40420b9127c282eac3f56086b0635833943f96162b049582cac2d0e09bb0643859ec2c0e1de306b6825b456da5745869682732ce8b17ff0b3f822fc19ea0bad29a28365475c953458fb6832d4c28a2b4905c893e1417561f65067287f2c3fb6163b05fd9a516116a09750b3a830f4180561458bff832d4b70a4f8505bc87be415f21faf322287f2c13560bab043d826441ada0c9104a0890d4c70a1f770666836fc16aa544598918c64ac88b0c010fb6832d417d60bdb0fed858ec125208b504ba859d4187a08a1041a53e163eda0cb505c88f16c175633ad2f4256e162ffe17150fb298a14a70b1faf31c2c2184870b79d9065987acc14a617530629858cc186640b8a2c2c21c4125179858fb6832d417b61fdb0b1d822d412ea16750eee820d2bd0b1fcb05ed87f6c2c765685845a859d412ea0c3d041a56a162d8a1ec515a498a1410a67804b142c5ffc117e1f77067a8c5a2d90b168704c387f2c2c561e1b051582dec4db158858fb68297418ba0912b842c32843f3150858fa988c1c11a61ec31a1a57c1617d215e9043253c168a0a1688bb82c5a24165208d10fb851c162ca60b530f2985d4c19160b0b259c54c1610f60a7b0b3d9f4163f96162b0495825ec2d0e0c8705038adb28a0b17453b9c5e4161002176d305494a243ef27c0506405841614f60d6ca082c2ac419017e0585d587eac18d61fcb0b1582cac12f6168706438581c56d96a0585a08350416b20a150fb858816142a1770a102caf5443597c0585ac970162ed21fecb602c23e43dd14c058f5285e52e80b59393dfc550163eaa17a10b9a510163f0616e8bc02c5bd4900a34e50f5b520167daa21acb802c7db42dea0b9105d5831ac3f960b2b05fd8581c1a061e030eee8280af7f316a304a9901e4460d4bf99f11942e2e7f30bf3121a8234c3f4209b306ac577e63bd24eb8b6fcd02a43fd94df9840085db42d460c813e3c95ee412a61fed06a98330cbf7151f986158266ac3f31f6d0f5187c4c107a0a02b77cc30043c821f9926dc820aacdf31ea31e4082e442f2a0bab063585e943f960b2b0b438581c3bc617fd0f01533e67f1a1794ba7cced942f2954f99c108340ac9f316430691513e6f8f21fecbc7cc7a8c3bc632210b49523e6132638d2b87cc7a8c196a1613057e503e63eca0978bfbcc2bd417215f798bb687fb42dd20d8b052985ccacef3202115d851de63d461795049485e9468414b79924082362e6f30b83069154de63d46082d0616825b2faf317ff0b7a828fadaf317b30ba5824e43fca0922b2bcc200418a60d8b06408235492f3176d0ff69d9e410865508a0bcc5ffc3ffe1f7f15d8823fa9cf3080504425d9e62eda62790ff6599e619ea1e74a33cc2b942f297a799c108780ab4f316f537dc5a9e615421e40a53cc7f441811727986918264cc8f162799b498210cc8f17c7986c58212c14a608d304f987d4c8f7164798b518bc64767d78798ba58232c14a617530629877cc8f716079861587a1a80f316c306a997ee63d960b62b7dcc33d4117d4fb9868282fc2ef730a7105f855ee6460e360723dcc200419025df12a0c5aee616221eb8a5dcc5a8c3fa60a3305298234c1b160acb0665934e29b730c2b0b0d5d6e62d460d8b0bc58294c1aa617330bd9878cc17661ecb0b748f40416c6161105be9d2e29d730c010fb685f2c12f61e4106cc85a72b5731ea504f485e5419b616db0fe5858ac2f960d1b327885b6299730a15049c5d2e612721e390bbc8276289731ec30ff65e2e611f2096905ac5a2e63ffe0b6f0462974e2a17308010fd08984281730a0904309dce4de731689279cc7cc4a9e17739840082ca42ee21f71065885d4419016b398fa887dc296731ef50bc65cce6181208090418828c48bb20948ae9cc7ffcadb20b6ea69cd64e416c57539847c82d641ab209690f348c09ab273176d04c98248c1a4609c31f58584e62eda17ff0fff8319411ca17af0fbc824641ab20cb30529836cc10e616730fb98252c3db217f905dc87a1415ba1efca61ccd2843b8a179110d6884843f5609490b1587f443ed60c08a81cdc784ca2160398f08821d2807309493fecc58ac2dd55fd98fbc8246414ca0dc31f9183562cfb30b2b059d835d2f7b30d9b049587faad7b30d5304a952f6616f60c87109882a8ac7b31ea30be5828ac3f96162b0af58261c2b921f2d0ef15176617621e40bcecc7de412320d58b4ecc35a43eaa08c0b8ecc7a8c15d609eb061582cac13360b8704bc823943bc556d98fff9fca41aee0aa92f849cb62d5b309930fc18348ae5b343e9208c87a241a9264d91c808261c2c560a2b1a508a482c9b358f1322c9a164d1e21f6d0f5187ffcd93209030f01825f418ba1fdf0b4e833743fba))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb066d827ec3ff617950b588fc241b864c350bb888c1c619215e704f2832049faa1ea504f387ff4f429414d8f3582facbc9b0c7104945b9363eca0ce505b29aa34b51a0c1704f385d14c70a16e731ea825b4f89a1fcb23c65f13618021f6d0f51832d43fb6163b04bd85a1c9a1a08b515d88778c2d821ec104ba8ca8c18260a130afe8201c2d3a0c2b047d823728f1b0c01065a85aac3c361ffb3f4682a042d82798d06bd82dec1856162b0bed878ec187608b53c6a5e636576232a30481833643d0e15fd06158586c3f317e8d860087a8cafea1f610ef185c841426730d15d88340ab51b1ec525465aa36cc1a1f3ea546c7a8cd11a0daf31c282b3cc9e24df50be5828ac3f96162b043d87fec130e261704b65a23618021ea33c8695fd43bc64d0d0fe585aac10f61ffb0f83825b414260d0326fa833842e42560d3986c32d41af60b7b0615858ac3c760c3b18d65343618020cb50be587f6c2c767df4bc86c300419820d9105d587eac18d61fcb0b1582cac12f6168706438581cac1b2b6d3106598363eda1ea30b3e879f45b4209750ffd948363f96163ab106c3004196a680d0fe582f6c3fb6163b045a9903612ea16750afe85c841069680d860087a8c17561ebb043d836441ada096d066095fd4ae8a1de2abfac3004196a1e8704c38361c1856162b0495878ec14560a3b3efac7904116a17210b3a537d6c9e23e8115d8557d63eda17ff065a87bfc2e2e08bf05d687b14ecea7c7506009d3d4f5ea6ef58fe5879ac17d65075049482a0418e17af5860085ffc196a09ab05d58336c1b2217950660832443d4a4cf5a61a823bae9eb0c010f5185ffc196a5a753dda87f2c2bea16ab04d582eac19b60d910bca8fc2419820c910bd287a941a7208ef2212925d42f9e16613278820ac14560c2b0b1585f6c3c760c3b04c3822d43bc609750b3a8200c10694975860085ffc10b26465067087ebc164245853dec859e2eceb17ff15a482be4a709467585298362c3fd95a758fb6832d417d60bdb0fed858ec8b0a5684be3ac7d9419ca1faf31c285f3cc9e2082b0515830ac2c561e3b0bfd830ecd2895075860085f2c17d61e410690824a2df6b1fcb049585f2c10d667b5ad78879028f6b086b2d785eed618024ec506c883304fb6a1fcb043d9b6d412d97db58be582fac97496db5865a826ac19b60dbb064885e542f4a0aacacdac5f2c3f961ffb16d09c3c2a36b1f710ba8906d648b20c80bf5ac5ffc8d6a1eff058b8214c2dea0bf91caa51ad6fbaa0945054a87a54162a1f15325a98ad62ffe6cb53e5ac5c5c11ea0c16b65ac5ffcb4f14cb58bff859fc2dea1616b25ade2d4175a58b4bc5ad34d4b16b0d3f2b9a5a2d614a60b83247c5c2d617220bab063587f2c1656097b0b438581c57626d34ab9adccd4d66a5b3505e2859dab66b4e350f5b5acd610b24e350b3b5ccd6c66a7935056758cd62b8a4c350f375f4d62f8a1fc50f5b5b4d6ebe20902a69ad3e142c2e5235042c9b8d4f26b0861349a564d6196a7634b49ad18d41b8616b10bb888c1c3c2a5035205c578d670061632b71ac239c9c6b1dc537485d8d63fb6163b045a94e928c6b0a3325dc8234c3d2616c306658248aa46b16170b7382f142b8a08e70af3930d61412442506e185ac4bbe24035228285dc42d121e15281ac58ccc06b38030491500d614664bb904698332c44614fd58eea832641a6a178d06c282d543dea08f30f298242ae7ab08c11983820cac7ab087b3e0a859eafbab17ff31d28585c2e2e0c17042982eb411ea61d50b628ad242dce174532ca8239ac3ab0cb520aa82de42e2a2b490b7c827e413ce1ee7346a87f2c17d60bdb0fed858ec116a44d4b16ac5db418a61f5305298234c1966084b294499356f1721feca26ad76548ea978d58b3a88f3412e968d586dd821ec1ada4f5504b6583561002176d06298362c504e0c80a7aac32d4f6aa0aad066691d56c70a08e6bdaac2f8c1a5a0a1705aa92fe4141261550508879a47a4630b3046085b442d115555865a87a1c1b0e0c2b049585f6c3c760a3b041a8c6b2c2ab243521e250556c92a08e732ca85b9cb72a1f6505148339413ce1f79048c9cfe4a8aa1fcb05d582dac10f60bf10404825b43c1a16cd15b9551563d460cb505ed87f6c2c761687045a825d43bc616750afe82f8c13aa083504108f88caf2b0801285c832043eaa0d34adcac32d45b261fcb05f582f6c3fb6163b045a9765612ea15fd0494859d417620834b2cac32d4c32a2d930fe587f6c2c766a95045a8f30ac32b0a2906729aa543f960bab05b5821ec17e2080904b6878342d9a256ab54ac3004196a0bdb0fed858ec12f608b504ba8aec44dfa16750afe8ae2ac92b0c01065a859c4922a1f65067282d9413ce63850b739f4543f960a1b0fed858ec12f608b504ba8aec44dfa16750afe8301c2c560d1b384282b62fa2b1ea30f5d821ec3ff60d6d04b697d941a5a0a130681826f413994915a3f29c8542dce08612bd287f2c19b609fb0ffd85e543d4a7a150ffe9ae92f42b1f6d04818780c18ba70f8b90ad50542f2a0cdb0f6d9f0563f96092b04bd85a1c140e34f2aa0ac36943d4a7fe50fe5827ec3ff65f6505fe8240c3c061ebd387c5ff963d460cb50fed858ec2d0e08b51e618778a8fcb1ea30af3955942dce6ee50fe5825ec2d0e2bb119518201c180e0a070615858ac12560b5b068d87b6c2cf60ad90b6c85e5412da1e13043297c14bbf16ee5860087a8c196a172b0f0d8356c19b60dbb043d87fec2f2a0d6d04b68784c155a0865050687834c6ca5f6505fe8240c3c06576515d887ce41af608d90615832843c760d74afb2c7a8c3bc626fd3bb2ce5ec130d576584818780c157a1ebd065c87ce43f8208d91ac09bbe2c6cb1ffd04818780c57620b3906bd947e481f155658fb687a8c196a0859043095e943f960d5b066d836ec10f60cfb0ffd85e5412da1e130556821942bea6dc51f8491094c8ca09e70ffe8240c3c060b39047e903e4177a0b9b0bee99f62c8cb08010fbc9a894190247b90668835a4538e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edabc01de2e41ab20b590ff6879a4574150038ee487a24fd694003ad2485a24bffb0b291a2c5bff65b424ffd8fb6832d4782157fdb3ce9d4e2cffb1e030eee8340af7fb0ac10ae456ff616220d90b5fec7a8c2cda1de3303c87eeac7fb1ea306d69ddf4f3fa1de30b4382e1c3f960b2b3dae89b92f3fb5efd0ffd8281c3f96092b067587b6c12921fa50bca57bf691fa1795066d82b6c2db61edb04ed87f2c1856162b049582cac19d60c1b052d8776c2d7615fb0fc387aac137616fb0435879ec12920d49223e523f618020cb50fd285e9412920ceb0fe5826ac1756541cbbbec30043eda0cb5068a9e9f412920ceb057585bac3dd609eb0fe5830ac2c56092b0595826ac17560c9b067d87fec3e0e1e3b05bd8226c14760b87045a8adb46a8a1ffd0afe877642d3a0d91165b99072f4fb0d4933ee87f2c2d560bab040d8316c2bb60abb0f5d821ec19f609fb0ffd85e1c88fb0c010fb6832d41b2208110660823243d920b1106709e50416da0821059085c84ab7a1ffd0f018240c18ba0afd2a9e85a741af60b7b0615858ac13361f1b0aec879e2ab7b1f6d0f51832d4ae7a1de30f438261c1b0e0c2b0b15824ac3c7608bb05bd828ec13ea08b50f3a857f42d3a1e9d3a5e9f2f41a06097d04ae82d74d4797cbd8fb6884c414ba088d04e65d2f61002176d06db826dc3ef262d50640879a416b20cb304d98294c11a60d8b05f987fb42baa5794ab9ec7a8cefba0c192a9e97f74cc7a097d0409836dc136e0c850fbc82edc2cd21f251451970a2aa7b1ea3065a857f43c0609030409832f4139a088d04fa87cec11760c2b0b15878ec187608b5333c598f63d465fdd04be8204cd47b0c85311e830bc7d1e0aaeb11ec2824d07a5a490b44878ccd7b2743d8b19878cc14a60d53065985e2cf209683d8fe9830cc14a6175306298362c3d667904afeec340c12260b2305de5df763efa5885068159f7618021f6d0f51832d42f96179b0f2d85d6c3fb6163b04bd82c1c2d0e08b50ef185cb4c1ba1e410b90879d43ffa15fd057285a743efa62dd19518201c180e0a070615858ac12561f8704dd859ec12260b6d04a18790c139962dd8fb6884c4b10a1e5d052e85f0c3f0e08472bae830ac2c561ff90bd58596c1b2208c906425837618020ac1066097d762b921deb061585eac1b21575d860082c841a421e44bdaec2eac19b66b5dae7885e5296bb17ff272e85c54569216c522ae85c5c2df24c5d04f35d5763eda1ea3065a8c5428abb0bf91a5085f2c10561fcb0615821ec2fd66e5d06b682bc412516e5d8bff8b87a9cbb17ff2ece82c5c2e2e1f453d8e82eb4a8ba2d930fe585f2cb26a09e73a2e931742dcd6c5d941c87fc298bb679d3cec5d176e23a0c00aa2ec7a8c3eca0ce504f399e74f3b216e70f3082d84c7aa4d0d2bfa825b43f961de33a6687fec5899679d8b51832cc3d660a530ba98362c159608cb2c9c82d8c2d863406aecec7a8c2ffe0cb51a5085d8412c2411d0be5828ac3c560d150fb2878a416ca1fcb0b15824ac13560bab040d8326c18b60dbb043d87fec3e36085b06c8835b412da08050648827c4199a0a2d05568238c142660610eec85ae414322cb70be7836fc11de1f451d075fc762ffe390104298261c2e2e1f770b15828ac69417b1d8f5185ffc196a1677248e878a4182e34a10be587f2c1b76087b0ffd835b412da0ccd05568238c75c208bea48ed0474182d711d8f3082d843c81611d8b6693712823b17ff065a8d28412c217cb0415828ac3f960c2b0b15826ac17560cdb0ffd8b64c2fd609870b14836441922477916d087bfaa83b0d91320ec33041921441d84e287f143b8a0bc5144f520762ffe167124b69e9b4128a0a95058a9dbb43e7e0c17045f92fb4a7da1fcb0be5993c4e7d94bed8b309cfb6d26a0acea9f6c3004196a16ab04d582eac19360d5b0ffd8364419820c910f208338414560d2b0fac857142c560b2b04818340c130e1f7b2c0c5dbb62ffe0bad3d769aa343dfd7aed860094db481da4ced066099db42d560bab06c882b8410b25234a676c3004afea4d0d0f2087f2c1a5616ab0ffd82cac19c21f7b0fac8ca8a81db0c010bff85c5cd6da0cc106c882eaccedb1fcb0f3582facb4ea5e4cb5b6d3434f2da1fcb0b5554db618020cb5069085c84125217eb0ff5830ac1256083b069d8c6b2f2db17ff06708571499e9496d860085ffc1b2a3901042985a1c3dfe1717045f87f2c175a0bab2d7895fd2f4db0cb52afa91eb4175a16290f1487cfc182e0bf937d685984c9e20d613bd685f2c10560a2b0fe5830ac2c5609ab05d585fac130e0d9123bc83242df5b0acf05629a4d2ef5b0c01066d9bed43db547ada9d68ad2417f216f9056298e1413cd53adb7269aa34fb5943ada84285db2fb5b0c010fb687a8cc25a0c170f62942b43f9617cb0f3582fac12f616870523941d4c9e20929054083304159e0d910bd5821ac18d60c2b049582cac2bf61edb0b3d8581c18e2179504b68784c3bc653c50b4e922b411fa0c5d3d0a9d7c4d38948ad8f0185ff4d38950ad860087a8c196a16ab04d582eac19b6087b0ffd836442f2a096d06608324419726db50f0987a941a721e030681857d43cde4df505679c49419c20daf059085ff42cf21de3303c8266ac25b0c0126e69e8b42dce0ac52bd287f2c2d560ae1054085b82f45b0c013e16825b410f6167b0fe5824ac8f6a4d0cbe16c3004ff9a6ef52616c30043d460cb504d582eac19b61ffb06c885e5419820c91065c8784cfb997fcd860087a8c196a5a753dda87f2c1a5a09ab05d58336c3ff60d910bca8330419220cb93ee6d5fd43c066dcd85fe8778a9b9b63d504b69fb34c9e20d6126fa85f2c1a5657f50fe582cac3ff641cd8fbd8ca8afd9b0c010fb687a8c919a0a810b609a334b4ea1fcb0f0d8336c3ff617950f099d33419b20903051e82ff4aaaa1de2ba66c2af457620d7b3986830ac2fb60834b466c5d14ce9948cd8600941d43f9616ab0ffd87d84fd1a172105fe9cc3457620902b3a6c200418020a8104a0918d4829a) (ReplayFast.packedGroup 6 0x1f09051b85cdc16e21fd30619828cc14a6175304698362c3d661df3066583564f1721fed0f6e9084ac9670801050485db4f8660855062a829542dde0c5f05af82b7c2dda0d3504f9857cc3be60bf305298794c2ea608d30b1982b2c3f660c0b05a5830cc119609b305ac970a4e26617d90fec821d4b492168905949124ae2670a093f199a8cc2c226f38bf19c28242d460b7d05b193ce42d120b290fb8823442c862b3eb519c28242c7217e5055285dc411621688be19c20041412176d32c999f4c1b5217a90bfb87c3c16b20cb3055987acc14a61e530ba9858cc3f660c33241185844154a0838b3e9c28242eda16a324299974cb3a60a110f3482d6415661e530fd9828e410721fbd061295d8acba716a306b1821fcaec559d38400828242d4670d306128347c12120b093e1192a0cd9a60d350baa82d542d6a1eb536299cc4c14a60d590629858cc1b160c81044c8af02d9a754d306ac9e2e4ff2554d3865982acc14a61e53306a87ecc1afa2320b869c20042eda16a32bb187ef419da0da325a99fe4c1ab20cb305298314c2c664e93064052d4e10026c5305298314c2c660c812b29820cc18660a330f2985d4c11a61fb305a587acc3be60ccb2e1482cd41a6a1eb505aa858e42c861fe506915594e10020a093a7885a242c220aa50594858e42ee21fb305108794c15660d58b629c2f4c3fa617b304f982cd41a6a1eb505aa9324c2c714853850485db42d461e25063e95d8aff270801050485db42d4609dd0f109230c19021fed12e08314c12a61fbd063e8294c1aa61fd30bd9878ccb49216890b0895b0acb27176d0b5185fb42e061f033949889e4c3255193ad248ec02c3270801062983204c526171906ac53a4e10020a090b10878841ab21eb30ba9830cce9e24292b949c79a416b262939f0487aca85271689059485dc2b9271ed70bcf9924a992717e50f9282a94c425649386879e24a892717490fb85e24e2fde173f3449c34fcb40548938400828242ffe576304f0877841912164704638249c3f4e0a670b0087824dfc608613a099944ae6270ab30f598794c2ea617d30fd9830cc2c7217e50f929884aca27176d1f849e04c3fda15d50f61834d4166a0b550b5a9084c3e9608cb06658794c2ea608d30be987ecc3d660a330b1c970a42fca621385e887dc284277663049182b2c13260a532b515d04e1afa09693c5c8c28c1471781386c585e2c14a60d530bd985d2c3d962e310b5282df42c716fe385a39ce44199a0aa705aa8fc24114e5de32fb18362c2f160a5306a985d2c3d963b32aef1c7db419ba15d50f61834d42d4220210b4e90b8c2e961f4b04658294c3ca617530b2587ecc3d666ae30b2c828e41632097d0ee387ff4f4f16ae38fb6829642bba16fd1c1088a1285c7766304918788c159616cb0f65857943fca0a4305298794c1aa617b30479879cc107217f9052c87a12bec7176d0ff6835f412d24978abb1df08cd8c673a30faa87e8414221e69069a82d6419660ab305298794c2fe60ad3060585a2c1496596304605e58e2dba7662acb1c28242eda16a32731877343f9a087506be9798e2baa1fecb731c5c4c16c54e638f9a9998aecc716a31ed58248accc70a090bb685a8c3ffe15d5336187fb41afa085d043a85d242fc6092cb631c20041b16178b24618294c1aa60da1065985ecc1a96174b05d9970a4f1720d5930548788413b20d35059a82d542d6a1eb50b1c87f942d4a64f8b9d1c28242d4617ff341187734179a17cd06478597c2cfe0d0905d18585cd9461e7704309468ae3477ea304005468e100256a305299fa8e18a6088b064093a8e15621dd506c655a8e2eda0cb306a585d2cb85278b906ac87fb413ba1edd069a8788c16aa1642b651c59c4e7220ccd0b5f82d54944650b906298294c17a6170b05fa85fd4148615d0bf91c314c12a60a5306a985d2c2b961ecb2391d0eb45c620d7d0b5282e0c13261fe2a991c7db43d460cb50fed858ec2d0e0b91045a8ca8c2f561fab1218830ac2c560dad0f3687e1c2df61de30fd2962142d3a15fd1aa25d88e2eda16a311838da4c16c60b13066196c0a9447176d069a8a44c2baa64d4a111d2074fd697c23840085db413e60bf305298234c18a60d8b04d9942e4f0056823aba19260a90475a490b445c08e1a526bc2a811c200414124bc3065987acc14a617530629858cc18660c812d2489164d7870b290b4452f0e10020a090bb69e2e41ab21fed044c857543dba52890640834d418a6095305aa85ad43d6a0a5306a991c142f661e3305d9822c413b216892b61c2a942c7166c38bb687e8414221e69069a82d642baa0cb3055987fb414a61e5306be85fcc15a60c0b0525821743e6a08c10efa821d29187080106c58212c14a608d3065987d4ca1720c810f3482d62ae87080130a18362c2f16084b05298354c11a60cb30bd985d2c17661ecb0fa98b8c4a17216a505be82d643cd20c811891982a43d6a09d90b1c5850e2eda74430faa87e8414221e69069a82d642baa0cb3055987acc3fda0a530f2985d4c1afa0acb0fd98232c127216a517185d10e1002176d27c185d2c11963313052985d4c2eaa1e35062987acc3fda0c81044c835629f0708010bb69360ca1720c81189185d543fda08990f618356412460cb304c98294c15962e30a6c1c5db4c20643ad1f11878d411da096905c19c9e29307176d168391a0c18a643ad1f118294c11da175504b482e0c2e967278a341c2004a1720c810eea82cd2950708010bb6821842e6a0b350baa9835414a60cb306ac827743c4244f8a241c7a8c10f60c7b0b3d879ec3f960c2b049582cac19d616870afd8281c13b609490ef19bff4134a28b0ad81c7fb410860d22a581cfc24a8897303867585bac13d61fcb0b1582cac3ff61f0705bd82e1c56d965038600833ac2dd61fcb0b1582eac145667b505c85840e2eda0c530fa988c1c14a608d306598212cf1720d593d01c7b743fd95a03abfe834bad4070c01043d859ec3f96092b0be5833ac10d61e4104a4824441b215403866d85b6cfa0a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x465b845e87f3ceb36705b067785714bf56425ab12dd93c469c9425b9a72993c414560d2b0b1582cac130e1f7b1951832faf0b71ea32d5c833f419261de2b82dd3a6c8b364b9b051a977c418a6165305298794c1ae6549b064587c943c0a1e710bc652e6e10020a090fb887d4448b25192becdc200418a61633344d83202eb370a09069482ca4d935459b840087f4c14660a5304698314c3ee60ccb06408588c196215e504c253a6e2f420cd1314d820cc14661e53046982dcc19961e050ff28588ac5370a090fb897ff41a526c9b8f0a85a24bc6a7b4aaa4dc5ccc1ae6174b0574925ac2c45689b85049d3c43ee21f510b445826e5bc6096ca04dc7b5c2e7e6f1aaf8dc22f4a7e56f1b865f93c6e2ffe1fff3f0d85dd4194e0abf059f85fbc1a7e0d2f060b822fc17f208532c8d9546cb03653f305675546e100209b505089fc8c1901591b8400822f4fbd60acf36f58212c14223a20bf0dc20041412441b045e9f7ac56920acf06c585e2c10965deb05298354c11a60d3f0fe9878cc3ea60c810608828441a820a2f25f95106ef8f217ef340d5606e10b25deab40dc2004141243eb042c8ad24bbd60d3f39f5827cc3be60a530ba98314c2c660c33064097ff41a824bf2b9f5c5db42e6a720b124750faed1260acebef5ce5442ed95deb86979b7ae2eda16a33a9587ef412fa0b7d06be93dac197e5f6b0bf7943ac3eaa76eb2a02878f4f9d6161730055dbae141216a30af9877cc3ca617530605830ccbffa7c0b0ee687f3417697ceb8bff87ffc2c7a1e3d30058269c2fae0c8f0b2f85efc2cfe4cb50429911aaa1d708010bb68320482d63810afb5c5ffc3ffe476aa7b5c5ffc3ffe17ef3ab591dae2eea0ca7055f82cfc13ae1f3f060b82c3c3f3e08bf0429911ac9ad74df533bc5d5ae1002406b064087d4c11a6084b38b58305a92d71fe50b025c5ae2eda7e6b0ff6905ae3c7a5c6abf35c5ffc3ffe0d67045b8293c3dbe1dff067f8214c2eda17ff2e35858f43c7a1fed0eff85bd488d55c6ba635834fc9bf14c6b8bb685a8c2e061f0338c5511ae1a061ffb0b0387f2c165617cb0635981aec9e20b90a035c7d54e0165baaafd5c7fec180e4fab8fe5858ac2f96097b068d993c46d715bab850485db42d4659ab2055877343f9a0bb504058302c14a61e5306c5857cc3fda1e3d2a02566ae2eda16a30bff87ffc160617030f818320c1ace08b7052787b7c2bfe1dff067f87c5ce31608530b7a858f41a061ffb060387f2c2c5617cb04bd8346cc9e236b90ae2833bc3e4a0cd10b02823042ee617530b69502ae2eda16a32d958294c1b160acb0ff682d8c3c7a0cc32bdc56cae1412176d0fe9827cca80a1e3d0ff69a62c2f155d2b8bff8791c2dea1666ba95dd92c2fde734b0b9f98b2c3eaa73cb069f9f8ac197e176d14a89c8aafc570a0906c585e2c14a60d530669878cc17661ff3046085a2415a26fcab915dc0ac14a61fd30bd9827cc2e960d352a1585f949971542b8bb8969245c82093304698272c3d1a7662b815c28242c660db30bf9995e42d126fcb8fff969243e6a08330f2987ecc1816168b3a5c9bb2c10e973cb850487ffc3c7a0d3f23658294c2c660db30bf985a243e6a5a4904198794c15a61fb3060585a2c118274b9043a82b44dd9716a5049653b2e2dd621212b65c58ac145664f0a365c5db413e6174b069a85b74daf21615049158b2e1002176d06408314c12a61f5305298354c11a60bd30fe985ecc1896174b05d987b2c109674b90ff29324c16aa7b4b31f987fb43c7a0d3f3b115ed2e2eda16a30b8187c0c2c45734b840085db42d460aa538a5824e43c721779063e827641b660bb305298354c3fa6095327255c52e100217b30fd98294c3ca60c5304199392ebffa0c80bb25c2824ab160909068482ca4e096173f065f820041412600b06408314c12a60a5306a987f4c2e9615cb3ec587b2c3ee20b3d0ba491c8ae09708010bb687bb413da08ed0f1e9f62c14a60c530565832043eaa5ffd0619828cc2ea608d30ef98332cf2c60d34bec5c7f4c2e665ffd0fb887d442dd1558baa4585fbc2e7e0d3f065f9462ad3170d530f199208ae31778790f115462e10020a090bb69802c19020c5304a987d4c14a60d53046982f4c3fa6174b0f1987b2c109616890ff6834a4167a08e90fb89d88c17a1548b840085db43dda09ed047685fbc1a7e7c0b0f1e9c82cda160c810faa85d041a6a16dd21858294c2c660acb17209d98c1a520ccb0fb88234c1465430b8fe985d2c4de61f70b685c5db42d460c5304a987d4c460e0a5306a98234c198616dd05e987f4c2e66174b0ae587b2c10960d353b1182d8c3eaa0ab526498264c880a1fe2b905c5db48f720b350b6e88c1af81708010504827cc3be60a530ba98314c2c660c33064085a242e8269f0b805c5d44e7aa5ffcb005c20041412176d0ba0833a43fda0d8b0bc58294c1aa61fd30f1997ff497e71f71069485a22a7e708f924d958fce167a0843042e5f7ce15a20c80aef9d9ff43ed96df38b968f4ba9be71ea30ef1827f4dff965f38b9687e94efb979f3844885722b3e71f6d0fee828f4120571f385049abcc904608010bb6858cc3c660a5306a9832cc12a6178b06ac9e2e4d3656af3840082ca42ee2753906598294c18a64104ae79c30ac14b56cf38400828242ffe1fff21b9949cc19660ab30b598294c3ca60d530629858cc2fe61fb30f798302c2c160c810f9a87dd4e9e216890b0882a94d7660d7d04b4824e286e717ff0fff828443cd20b59065982acc2d660a530f298354c2c6617f3060585a2c2c161f350fba97ff410020a090fff85a241a521f710fa082b442f6a0bb505be824b2a4e70801050485db41ab278b924398320411320a213a7887fb42ee2178b05948af8a90e70a090bff87ffc18a6095305298354c2de6080b0505878cc3fe61f750f9a9208cd7670a090b0882ca43ee21749046882b5417695db3840085db43fa60c33052985d4c18a60d8b0f599e00ad3672ba10ff6526ce10020a090bb6992cc3e0208810428831442e12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5aa73ae387b3cf90e0bd92db387f4c10660c3305199a0f414a61e530ba98234c175e0d8b38d18302c3be60ccb0ffe97a9c3eaa09d50aea9b8243fda0811043a8267456255b67840085ffcfcce0d8b04259f1e414a608d30659827cc10161e4b0ba587d4caf2a0c81061a9459c2efa6a05043a5459e2ed277a720b3c285416b17e678bb694e9c14a60c5304459c68c3eaa7c672bca8263417e61ec3046987fb41366176939d35f19e1002176d0aea87fb42ed273a7055987acc3ca6175306058232cef4e1e1504918348c3d1a099d05b88350410e977a7840085db43ee2177106a087a3410ea099d0f115ce9ea44e0b58a9d3c5db4196609f3040585d2cb90e0baf0ffe97a9c13aa15d5370487fb410221755043a826741b3a0d230b0a82d62bd4f176d2bca834d42ca617550f2987fb4191636d8ad53c20042eda0a01275187754e3460c8b05298794c3fa609f30ba582e2c48b20d350f0a85d5489720922a453d571ce14f7f2731135429e2eda16a33e2387fb2fe4f176d0eea82ac4673262db396d85d5416aa1fed0f7a87b0c6192178cb993d35acc2b55327850485db49c4e24590fe9830ccd07a0a530ba987b4c3ba6088b0ef9834d42eaa0b550ff687bd411324ea30490820a43d214e278bb682854ccb616330529832cc13e60d59069a82264491d52278b5898812c44f08010bb69771c19021f5519cc85754bf8e0a530b198362c15961fed3ded9ff1c146608d306659f71aff8f4003050457f1e1412176d0fe985d2cbffa5a490b44878cc12660d53046985e2c13961fed3ded9f71ee6f22e30aee3c314c875a68b51f115d71e9ad656c6aae3c2004141242c73ef58362c2f16084b316d8294c1aa608d3045887f4c3c661f53272585a22ad8f1f6d0f5197eac88d6090330ad93c6c11fa0cfd20a38d392858f7deb055898b6ab98f0c0105f087f843c8e09a706c08364417561fab063587f2c2c560b2b05ed858ec12f616870b7d8581c968e163d3ef59111ccbb662db05589026a968f0801050487a8c194e32a33c6a8aec41b5a1ec71aa28778c3ffa0be305e38f88cd07a743d2d249996ca36a1688a0a3d93c414560d2b0b1582cac130e1f7b173d5991e2eda0d3d0f9e87fb2b48f087b27d5829ea948f1e150bb85c91e165a0ba50b88878c42b917c47866187b7416c60d5904ac87e0cd8096447865a8e6b2888f097b0b438ca8ab08f08010fff8793c129e17790f1e9f7ac1b160b8b0bc58212cc5b60a530f298354c11a61fd30bd98202c15160c730f1982ecc3fe61f53332d87cd43ee25187064097ff415a20a11300593a1cdd9674b8a8c3c2004e10e0a21061093c1c2dca1fb8a743c7d5414220874ab43c22f42dcd66878fb687a8c1a060903067e823f417fa15fd3143c778ceeca169cbe43d4fcc165d5c878ae9832cc1016176d294487de43fda0b590fce836742ed26038b843c362c2f160a5306a987f4c3c66665b344d53c1e10021fff3f5d9d1ec2d42617b39fd859841ac264f1223597eac2f96082b0515834ac12061fcb0615858ac165616fd05d58356c19b6087b04fd87eec2dd609870fbd8ca8cebe250070bbf8369c106e17bf05b785ebcfbd61ec5059e87d34f0b60b8b378d98b6c2e5e1e53050085cc414420c210bbc9d6e418e609650fdc5401e3d467bfb0f44886d412da0a130ef1833942f2a282d23fdd27141b217bfb84a48364416222de32ded5cfee14120b970ee787b3c2d8e0d4f327d82f643d8a1f4d3ef58362c2f16084b316d8294c1aa608d30fe9878cc3ea65cfb2b7d825241a924822ab7dc33ac2dd609eb0fe5858ac16561ffb05bd82e1c65464f1b04109940ab9f708010504877242d125ffd2082593ee3c9e65db2c7d5e3eeb7fa0948ac7dc7b143e9a7deb06c585e2c109662db05298354c11a61fd30539833cc3c661ecb0fa99996cf7b60d91050482c441a226d7b3b9c85a22baf70b6504a45b5ee141217ff0ee487f242f920949048a833ac19f21fcb37dd87fecc7b5617b84a2979ec3d9e607aaf3dc28242b8a176f04b78295c2f8e1f4d3ef598b6c1b16178b042587cc414a60d53046987f4c3c661f5327825d1ee1412563b3b5d9c76c128a607b0ae285dbc14ae17c7345d581ee14120b970ee785b1cd1756fbb8400828243d8a1f4d3ef58362c1716178b04258294c3ca60d53046987f4c18e61e3305d987d4cccb61ed92ef885dc493760c812ffe9596a93770801041082884938a0c65043c5faee3eda1ea3053e911ac179d76bb840082824e97609e10ef085b1c2f4e16012235825f4167a1e3d3ef597de41b1623110f1c5d2eef1765b3b05cb92b6c14ad78bb8ee792b6c2edd68bbbef587d341b16178b04258294c1aa608d30fe9878cc3ea6665b2ef885dc48a0a565aad9dc200414124ddb0f6282cf43c7a7deb0fa68362c2f16084b05298354c11a61fd30b9985ecc3c660bb30fa99576cec7674b90b08828442d1274f106405d8eec01616e8ab1dc28242d461dcd0fe6821fc18fe1ecf04b78571488d624e53ef5825f42f220d8b04088294c101608750b1a87ed2b07716a33ef58290c1b16178b05298354c2e9615cb0f659ef6c2c460ac305b1858b4a9b57bdb9ed585a8ab7b70c01048887b243c822f3704b658f6e2dfa0902a1edc5db417da44daaeedc234c10967deaa6eddf7ac50225df0aaedc25f4a9f165db8fb687a8c17560c6b0fe582cacadb571db85c887db43d460bab06358c7543f960b2b0f2795b6e12f616870b038a5eaf5b717791dd08a6442c714adb8ae28d392e5b71e0b3e6d8342ac5b70d8b0bc59f36e14a60d530fe9878ccccb61770aa6dc2df43fc564db856182d8a89b7176d0b5185ffc3ffe17ed058185c0c3e06088306418298c2cc61e6706b3822dc149e1e9f0f6f82dfc2bfe0aed0eff833fc3e2e08530f5482fe42dea795b0b1f5d56e5242344caaadc5ac42ee1655b85d087a841901795ba8ad823dce2b608bd0fe75c56e2ec22a12a8adc7b148cb5615b9a72993c414560d2b0b1582cacecb7098720e65596e3e621688b32ddc08c1411) (ReplayFast.packedGroup 6 0x9af067e823f42ffa1dfd31435d33e2eda7b4f332d91d3c3fa60c3305198294c2ea608d3056587acc19967bdb06ac9d98c44620d230f6e9f7da8e9f597704005ed3e2eda163304998294c11a60cb30ba58272c1ab2766317189ef6c3dba3eb106915953ee3ee735720a79653eb31e1f5304698212c1a9a44d72ee35053e1a9a7e4fa747824bc11f25e7735279135cbb665a48a327c3004b21e0a8133075a93e89ae0a092ed99c7cc3cd25ffd136382d62b89f17ff0fff85dfc3efe08ff067f8369c174e0837061b85a3c3c3e095f0bdf8245cf51e1695055485ca411520d7704a4833ac2dd609eb378787f2c2c560b2b0f0d87fec14560b7b05c387b141a0632a328c78573c931e1fdeacc7d956c1001698faee383202931f08bd0fa69543aa31f64f13bbb5863e3ffe715b0b628573abd1f58f105b75ba3e129a48a6a747d680ced1f5e77332355a3e12f61687258751a3e88120c00bd47c7ffcb11e15cf38ad835dc3d8a257b2147c7d34f91f48a72ef89b23e18a61f5305298234c2e96084b3ef59d012b11f1fff3e8798c3c2d420a610b62835dc3fbe5f0f84a69179ade1f0ceb0b75827ac3f96162b059587fec16f60b872587c340cdeee0902a987c32d4b6ad630f8fff9b43a861f450f21025f43e3ffe4d0f3687dcd5c167d4d0f8fff9a43c167d550f84309724aca1f09452287c2c543e2a441cac87d940c1291690f860098f5c806e67b4a887c7db43d46755d0409825743bf60b430b158341aac1f0b110bc85983e196a0949067585bac13d61fcb0b1582cac13560bab0ffd82dec170e179106818240cdeee0c90a207c7a8cd7fa1de331eb92f5c2d0e631733435803e3d460cb5057e9c3e41426179504b6878a45bc567f78f838321c150e1fcb0b15824ac12f60c07058d90fdeeeee0d02befbc5db42d460d8b056587fb417060b62b2fbc200414121f5106688ec02d3ef176d124c85a8ae3ef382106818240c5f821fcb04bd85a1cdeed4ef7840090bdc14a6174b0b119ef6c2d961ecb0f298354c11e60953367b50bde10020c530fb99b3de7e960c80a67bc78cc7e321fecaa7bc2004141209e10af087784138e17c70ee387c9414ca7adaa07bc7854ccb65e3506915bdde3eda217b0f515ddde3eda0ad90b6c967cc16ba169cadbbc7a8c196a1fdb0b1d85a1c116a1de305fe829d2baef5dc72abb5b5de16da0d6d05968896aaaef080118599996c92ee59778bb89ff1c820949778fe9828cc14a608d305658332c76655e7784008362c2f16084b316d8294c1aa608d3055887f4c3c661f533fe383202c4ef08172b439c29af8ef587733439375c3ff6096d0fe582eb419d676d73c7d561deedae773704a09c2dc1a06090304be85bf43ffa606b2f9b82004141217ff0fff962dcc16e7ab704978333c15ae163f05ef820fc11f24b570b9e9135c1b16178b042598b6c14a60d53046987f4c2de6080b0505878cc3fe61f530fba87cd419026bb30b9885a22f56f4ab705cb97c6c3f2d4ab7be5b822f487b61dcf0f679611af96f6cb73e4387b3ad96f176d0b5198d5c2e061f0306418318ca0ad58b78517877bcbe360b4eb85bc3004b5e23820b05bc783c15ee5f1b0f7b57cde3e9e0d9f2f8d858baee6f0c010fb687a8c196a1e4106c882e44ba2e172106d6918dc3ff60807060395d5c3f960c2b0b1587b242d921fdb0b1d825ec2d0e1f8704dd82db4116a1de304e6999e42bfa169d0fbe8250c12254637865a9111c1a061fcb04d58576c15761ebb04fd83244f282755d0f648232416da09cd0446827d411760cbb0b15824ac130e177b1951500de2f960a2b069587f2c2c560b2b0ffd9d96acfaf087b0b3d87f2c12560a07222352f5e3d460cb506d697d5ac7af0bab063587f2c1656160722235375e196a65db334387fec180e1fcb0b1585f2c19d61fdb0b1d85a1c3d5660d7045a98b5cc0d676d784cb8355c3f2208d70beb878dc116e52d6a56bc778c1b5a0d6ca96bd229c2dad62d78f5198e5c1802172d346b87a0417020ce105c85935e98ba0c56a26bc5db4127a173d0ff65a35e1292382105d694f249a1960d7860082f841b217f57869690a5abeaf1de30b4387f2c13567418ababc32d4100e0c2b06d59d062b6af09ab05d59d06296af5db336795cd5e7042431705c858d5ee14e1f2f0ee7823e4c9656d578600832d4c8ae66571098825ec1af60b7b101087f2c1856162b05d585f6c3c760c3b2dfe822d412920bad32065995e18020cb533439976c3ff638210fe582f6c3fb6163b045a96ff412920bad322385c84f1a96457867585bac3f96162b0ffd82dec42626686a82bda05ceb361e230ba58332c14a608d30629858cc14664b9706778571481721fcea5cbd3a6cfb3573978ef185cb412d963978ef190e5e17fa7d9786d6825d2bb2f0c0106609eff29b2f6ab10ef15d65e3eda0cfd1aa2977ccf32f1ffd0b4e87764596d4997865a82eac2f561fab063587f2c1856162b0595833ac3fb6163b04bd82a6c2df6160704a4822d4162263991aa250a5e1b5a1de2be4bc88444042382105c882eac3f561fcb0b15833aca12e09bb04a4836b48e2d50978f51833ac2d0e0b9104a48778c2f56172d1e97830ac3f0d471784b6835b4165a09ccb58bd6bc417214b1786c887f2c16222ab2b18bc7f2c3ff5431785d587f2c888d5d17860085c849a1a57f5398687f2c3ff632a2bc8bcdf041b2159178ee487a2484454917847c9224ae22f17ff0fff823fc17f20916bf0bc5ffc3c8e0bf90b335385e3f9617cb32785585e3fa60c3305198294c2ea608d306c582b2c3be60ccb3ded834d41a4609230baa822cc136650a6b20bd996c532e4e26bc0bd996cb02f73e704005a05e2eda16a329f385c0c3e060a633acd93f9c2c7a44daa7f3c20043c46174b06658294c11a60c530b19828cce7cf7fc720da54f9eb3ce16270b0f82f9cef420cdb0fe585f2cf3ce174f22f3c22f4e14d79e7b2788e32ab3cf0a090b519731c914e1dcd05e685f343f9a0d0905d18585c1a7e5ae7045e87b3cf5cf5fab399356b9e2eda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e21316d9cb6ca64d76ff84008320418a6095305298354c3fa61e33332d9556aa5ff4c7f04a694dfc14a61fd30b99832cc1016768f0400828242eda0d59047c828543ee21741122c8320412a60d530f1987fccb492168932fb87cd4f6ff174905a487ba42eaa0d9d043a54dfe18a616330f058222c1b16665b33239645cbcfe1ef50bb685ffccfde08bf393f85ab49d4671a32bca85da4bcc55e7f840085db416aa779f061985d4c3be60d350eea85754b80a0c80b93fc30041ada087b11089a80c3f960a812686531fe129a5e7733238256419661eb3052985d4c18a6163306199e05ac0ff7dbf275f87d1c198e0997067387aa43c1e16c535df82134129a53beb5dfdcefcc77e0ab6b9dfd57bc1a1d53bfa10f82adac77f08613de78343afb7f1e2706938235c2dde17e70f548367c2d8a49bf375f87d34837d49bf8426906fc10ee55ef0bcf506fe2ce208613de785e7add7f7391043b53afe10020a093f9f834043dc208890b238251c2f4e1e670f5485c9ce97e16c5265f82534c97d4cbfb9c882d1ae97f084d0b62992fe117a40bf32ed9bc3c114e66870ffd87f2cb7fa68d6a05fd245c138d7f3f8bb685a8c827e17030f818320c18c60a630b318359c2e6e08b70f8b87aa42c7e793f042690f6c2d8a653f047b957bc197d653f8430914fe10465056bc9fd84fc2ce20ac5043082534f79e0cbeb09fd087c11ed413fb22f85d9c3ece1de70b0b8345c3c8e16c521af87b9cde1e62ef2b77908fc3e520ca904a4508fe8dbe084d065a8205cf3be0a1705aa95a1c182e3f0913b592c0cbb8e668718918b41c3ff608072bca9a47c3f960c2b04ea8579c3fb6163b04bd85a1c3f0e1ea5045a9f77c3cda69debeefc7db43d46096d06d68778c19fa091306a19e47af3bf0ccd336f8239ad3bf0cb5050b82d54ad0e0c172ee38fc24cd0e50b9069a87fec13aa25acb36fc21848bcd46dfb84882db41ada0a2d3e6f8239c1a9a08170430989daf9bf1671252f9237c165a081704a49143c2c5208092b439a37e2d426b5ea46fc285c102e0b55206f5837e3d12555ea06fc3004ad0e535f25af85a84d6be0ac90ff8834843c82094125815ad7e9cba0948a5afd400c78ca0948a9afc7714713e15e6a1afc23e4d4bd7d5facc787d4cbb8e08d304259135aaabf0c0104a482b241392565f0ff885e54fe5e0d210f438261c1856162b04b592f64188a0a70ab2fc7a8c3d12172d04e48cc84d7f96a5fa92f9297e3c9a0816b92fc7d34102d525fa12f95a1c102d425fabfe9b17c91260816b62fc5aa411ce0861040b5517e3b8a0c08b22fc30043d52611f270f87e442ca2095106ab85f5c3c6e429f05629be7eb29e5a9ea7cfc58541a45779f8fb882344839d679f8bb687854142a665b207b858cc3c660a5306a9832cc2e96178b05ac835641246179d3d015967e1002176d06298362cd365699f8bb685a8c3fa60a3305298234c1b160acb06659ef6cd5b27663069182d8c19862408ad4fc35342d625e77226b96b3c8c6a6204a14fc2004152e511f0426833343bae16d704eb85b14117a0b552ee38fc244ed650b91891834d42e6a0c8104ea9a47c2cae1dc53d8f944bc10ad7b1f8fb6832d4cd0e1ea50ffd8201c3f960c2b0fed858ec12f60a5b045a822142e0a1f5d3c8fc5a742bfa1e74b48fc290c752609d11dd15447ed83e5160b08fd835cc7ae0ca6bf0fc7a8c16da272106b65387e983e084d3d0f82b14129a43eebd0fc2824a43e1709064b9c87e2d8a7390a90fd087c2d8a681ea10fd57bc2d8a17ef39c85b07e118a7390a60fd007ca03e16c5340f957bc2e7e4def22f75a07e2f6e0b770f3b9d3baa03f0c972af787b5a803f1671056290fbc10c27bcf0f6b85cfcc7dd67ef84f9877cc14a617530629858cc186653efb32d91d3ac7df17ef22f750fbe3bde0ad705ef820fce9dd4def8bdb85fbcabdf40371a509cd5a8bdf74ef3777879dce722084d05ef822f4bdde71f731778d282bddf512f05975bbbe2ce26aef04a682f7aaddf087b0b3d87f2c12560a072b475abbef9de71f70b509ef3c1a7d62ef8be598c5cfc5d7cef8597823e417be08bd32e95d3beae5e1ffb04038301c140e16070fe5830ac2c56092b059585f2c19d6171b0f4d85e6c12f60b070b43836ac2cd60c1b054d8296c17761f8704dd8321c3db6167b06359b2bc2ce2696f1c109fcbc2d42084d3de75a5bed8de0b6d06b68e0842d42766f3c8b979be18020cb50f4495072ecdf78fb0f44929bc64420d2d04a6859343bbd4a6f8f449af3c64420d2d2f3b8777c89ae5d76b637c30043eda084d05c885a84fc9e78fb0f449af3cfb5e09cd2f3b9135cb59e1f7904d787d941b220cc10f20941d416421e6d1910835e419fa17a50efe8244c1286169cbed7c2334b35e1e6d1910878a419fa17a50bca85c8c122559af860087a8c196a096d055685d8c3c260a13060995abc198216c104dc55abe3eda0931283a82c543eca0b65045187764100a1fc30b5c98184103a0a18b657ce084180234a1053b859dcfe5e084d285787a24d1ae5af12bab542bef1f609b7047c9f0bafe5f1ea305b6835b4175a0dad106055cbe1a06090320979ce44109a792f1a50825842f96082b201b9f8bc3f960c2b043d827ec3f76442f16f18eb82f25f71f739ab8577c117a0d2f2897c23e4aec5612f8f4490c3a825f5c2f33175f8be14560d2b0b1582cac130e1f7b2587598be2cee73570ffe99a1cb05e0db704db8213414ee1f793e17c22f4aec55c2fb2a785a84f05d4c2fa217825245bc65bdb06c8510be3d12530ebc17c3534af9d582f860087a8cc7ae67d705fe82db41ada0a1305d68364419821ec9220755f3e979e6bcf2de79ef3e104656ceade7d473c9d1d6bcfbb479645a979f6acf3d6794f3ebcee44d6b1e7c7a8c196a0b6d06b68284c155a32210fe5836eacb9f0a0906298254c14a60d530fe9878ccee0951cfb2ed9bc3cf1f541cf840082824ccb616890fb89d3c4fbe556cfb1eb99f5c806e7c76bd67d79dcb59f5dc73a675ab3e3eda1ea3047c87de4125e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea3065a8229de20249977630a71841ada7f2f06d6833ac15d616eb0f758778c3f960c2b0b15824ac19360cfb0ffd878ec16f6089b051d822d4eb2d9c61a58b821ebd8c30b870595827acf1f58c619098825ec16f61fcb0b15821ec2dd609873f978229bf0c31fff7fd085dfc19fe08370b478787c12be17bf37cf6c1863d46176505b28778c12920cfd0f968244bff4397a10ae682f5c111e0a1f052f829fc16fed7a1043085f7baf436e8f0bef65e8797421f950fab8283c3dde165f0faf87b7cdf3d9ba18f51834b410260d0ce5d0f0e84104a09570ffb827bc2c3e171f0f4f9be7b8743e5a104d487a5c101e160f064782e3c149e6f9ee6d0c32d41b76087b055682db3ab430d033f0f8240bcb4317ff5f5087e44132e0d57046b85f5c3c6e0937059b822dc196e1f67042985bd417f2607f0b1e83534bb8e598f2d4f6fa876d42176706738779c2fce1617068b87c5cdf3db6a1b15a85ffd154208530eff834dc2f1e089f046f859fc2dfe17ff051fb2a8610c25f0ec550ed0843c1e0d4d5c50b728416061f370b4f85b7c1afe09ff3eaf7728615ae0bdf06cf9663c3bde17ff051f820fc2c7ef8a10b1e9771b494317ff0eff85bfcbb8df8a185fcabc83714317ff6b90858f5e1420bf90eff834ddc141f0a18bffb3c8487b6ff217050c227c11be167f0b7f94f3bfe43af210b4f85b7c1afe09ff29e76bc86187e607ee790c5ffc2c6e0d370f9b981fbae430ad706cf858fd6a421def05ef820fda442679f699066c8619b617950f5282694a61d8b2184a482c443d92609ae990c20041412679d4910918d42ee21f712ffe87cc42d0a17410b4482d642c661615301a6d48610020a0105ef877bc107e08016090822641442679f0bb887f4c14660a53046982b2c19967bdb3b318348c15867df6e090ef884cf3e9e2177106f88611f25db3591067886d33e3858f710d79dc15625acf0bb8858543fa608330619828cc14a61e530ba98234c15961f330f598332c5c620959069182e0c3dd1b221847c9c7cba443698f0400648861002176d33ce918d41ab209590fb8858542e820c8106298f29c14a6179d1c696d0862ffe0861501087be415f20bf90eff834dc2f1e089f046f859fc2dfe08af0fd782534ed1e683d316a9d0f4a7dda021840085db42ffeebc106d482ea42d2e17f70f878363c2f1e0c4f303f858f412b20cb30f598294c2ea6163306199996c129a555af5e0c20042edaee017f608215418aa17570b778317c16be175f056f85b7c120216ed3edf858f4129a0d3504f9857cc3be60bf305298794c2ea608d30b1982b2c3e660c330465826ccccb61f710bb897cdc17b27bdb3b318348d0382168504ac60706140a1ee8ff60c5db42d4686c1058185c0c3e060c8306318298c2cc617370aff981fc2c7a094d229f61b062eda16a3452085ef43f7a087d0f318258c146e09ff06768368c3f46607f0b1e8200414121fff04a699fbc2e7e082331abad5043baaab410fe9820cc18660a3305298794c2ea608d30629858cc1816168b05a587acc19960c810faaa9d043b9216094ba082d0410ea0a2d0496857d4932e908106c882db4162209cd04a48b2843d75974185ac858547c61a741850485a24a3fe0c1106b4821d43c5a164315896ad0610025a4971a0832043eaa7fc710f1ace03c6830a0906298254ccb9e0a5306a98352c2e961e3343409996c2d126b390b216d5063ffe0d3505aa87d55dc825a4958a095e542ca60b530f2985d4c1916098b0585826b47421b14185588916559020b71050a82ca481ee0a5305e9832cdd9020bd0f720c20043fa60a5306298782c19021ef5041082ac4e346ac810b5687724f30a6503350187f2c12921ebb238b6290610020a097c208214418a217090f84858dc3e6e1e01303f858f4129a0b710fe9828cc14a608d305658332c446256173ded85754fbee0d22fc20ebe042c7a664706c585e2c10960a5306a98234c3fa61e330fa98253414125a494fc0824241a120b292c0b67e0667423141322f6be06141216a35f8082a24144a1625048482c242f46086304a6b6a05eb021f5575c066e0611f27c22f5c0ece0414a61f730b588370c1309b381840087f4c196609f30ba5834d5db020b590ba090c2c3d1a0b70f6c0c28542c2a17710f468248beb0308010fff8320418a6165304a987d4c14a61e5306a98234c2ba61fd304f98202c1516174b04c5878cc3fe6084b0f9a826b5dd020b550baa8cf642baa25c0f740c5db43ffe0d352511857543c222bc14340826741086092d043a61a063c460d230f469291bb5030801050082ac43baa948105aaab20414a60bd30fe9832cc2e96245905b887854142a0bd10691bb206140a0b58d640c7ffc3c16088b0f4587bd4135a0d8cca40c5db4624633131489827cc3be60a530ba9830cc48b21e15050a8348c1ab20b590bce9967b2103087b0b3d87f2c12560ceb04359e3eb7e030a090b51a24043b9a0bcd0be687f3418fe0d7f068482e8c129a7c8705ecaac04e3460d3f052987f4cb54e5b66d580c20042eda0a010faa834fcb6ce1fd30419830cc1466683d05298794c2ea608d305d78314c1b160c0b0f59877cc19961ffd2bca827542baa6e090ff6820442ed2087505ac826749f3dc90185d29aee31203094d38537c406175a0d6d043d859ec44221fcb04959343410d6de00df00dac5c1801de01860096bc44421ee018bff877fc17fe0d37044f8237c2cfe16ff0f7fb28051401c6018675827ac3f960b2b043d82e1c16da7f5706b672806109a48a6c500d4bfc129a768f04009645caffe0c5929bf8294c3fa6173304f98202dc0024a835a0087884c82e2458da00c20041412176d06408254c3ea60d530469878cc3fe6084b332d87cd42ee21f710458997dca0467b7f1840780061002176d0faa85d042ed20d350fb88277499ee665aabffc20042ffe61ff050087d54117e51ff0b5882464e4fe16ad2aff8294c3fa60cb320b385dc2abff0a090ee9858cc16661691332d85a242cca0c28a8ffc3044e01561ff84009dbfc1442) (ReplayFast.packedGroup 6 0x20210b62984bca0720ccd4c5888783f1631ea3065a82ab5372198b1dd98adcc412dafd914458c32d43e2a09c50b78857c41722360905d587eac12221fcb0b1587f6c2c7616fb045a8d8dc18ea3544db98c7b242e5a1791177085eac17fa0c2b0afd93ff376630cb505c882e9417561fcb0fed858eca12e08b521cb74cc62ffe1dff0533834dc2f1e089f046f859fc2dfead30ce98c5b343f8aca50d698c5ffc196a16c5045e87934c25ea4a11f84942e5ec2208bf470888844115e0b9105d585eac3f960c2b067587f6c2c7616870ef582524fe5e08b50588833341b7e0b55258189dac62460d35348f8275411de1fd113f2798c63d4617ff065a85a8412c20a611a5085f2c10560a2b0f15834ac3f960c2b0b15824ac165615eb066d821ec13f61ffb0bc385f6c3c761fbb0b75830ec130e0cbb0fbd822d413eafbd10eff8299c1a6e178f044f8237c2cfe16ff0b62822f43c9aa4a11f84bd844117e8e113f97822bc199a09f10ef8836fcd6be0b550f4482e9416220d350bca8572413aa1e6d14508324c14e9fbd1b03f8c7044262163d1d7085b1567a21e892287a1e4367a31ea304a48b78c2cda0ba50bb182a4c2f2a1dc50ef887bc4e7225d410bfb8207c3c9a0b55170d7574618021f6d0bff87e442ca2095104a38265c1aae08d70beb878dc166e08b7214f9447c2c7a084d066685b342dae1dd704eb82d542d8adf512ee389dac62464b03168395e54a172691f4708827542cae08570ee287a9545a21fcb062d833ec3ff61e07044282974177a0b43067e977cb45a30cb50fed858ec116a1e750ffe9935b39a371e17668c5b14ca21acd18bff82adc3eee09770fdb831dc19ee0877047b85edc192e0b770f3b85d1c152e08e705a38214d0ca216f5303f858f542a216a15aa8879359aa216c577a8ab943bea3176d5b0885a8bdea316775da882524932eec614e30833ac3f969f610f8a83454c7fa4c2d04b66ed461802f10105d6acd4410f61fcb268682a04f309b3518600825b506a21fcb322385c84f30983518f5185aac17561ebb5f00827354ac20ce0e6a8c2d155ca26d570b3b6d5463d1216c50f26ab9441622e9516ca8859dc932e0d90eca8c7c8cfc0a0d90f4a8c7a8c1046167724cbbb18538c20b6d06b685cb4852da1519010884c42d8a9e510f44879359ca19e518f269400c43c1ae51a897826db9ca35dc71f84bd8451c22167704db82e94f92da6518b5487aa411cd8651853ba6944102dba519e328d85c10119a518bff9f5e5a4a20a3ee528caa7c42427ba15928dc44416d9d25184298783d04a21def0f1f9c87b04a323e30b6685c9c3bde083f0b1f8367c3c7e16c521f7858f5772234a10530877c413e217cb0415828ac1a561fcb0615858ac16560bab0af58336c1b76087b04fd87fec2f0e17db0f1d87eec2ff616eb061d8261c3ef631c11fb0879b50f221e8945908b78c174a15c8c3c8c25243c52411cddc8d84bde72221e0cdc8c778c1b5a096cd5c8c290c2cd243810b2c7ce461a9264597ec882c543e2a09c50ee28c0fc2cddfd918fb687a8c70422fc10fe585eeca6462c310b368224c3c060c5d19b8796462ffe1fff0bbf823fc19fe0aff06d382e9c106e0c370b478787c123e095f06af85efc3f7e091706bb82aa5ad2239010b438261c3f96162b05d5828ac69427f79059f75a463ffe6f09454879a462f960a2b0fe5858ac19b616eb2ebd85e5335231ea30bb285e14c0c21de2c548d713c2c7a618f7a4885a84c25eac9106a4a724554221dc51814929e339231fff0426b32435923450f29b0732463fbe5dc7285c7d2463ffe1fdf0fffaf444109a68b90602877158e221e890fe882694bb8e3f097b08a3844ad82172f0bca82c451422bf111a5098f641a266138df88c5e446c120bab0bd5858343f960c2b067585e6c2d0e0a5b0fc3ac1849cf1c7118fff82cfca6c2bb11865a8d28412c20a610be5820ac14561fcb0615858ac2fb61e3b0b75830ec129208b578886f4463ffe0cb568889143ca6c234a104b0829842f96082b051587f2c1856162b0bed878ec2dd60c3b0f2682524116a68b9059fbc44736421e293c6a744463ffe1e8906a4aa8443c9a5dc71f84bd8451c22172f0588930e59c236b090be56384611f25742fb08cb41c8d05b61184f9877cc14a6175306c582b2c11967bdb3b318348c6d26084336fc6a8463ffe5e8ee508cf4bc3bc58a118f51832d43fa264590588ab044172234a10be587f2c2bd60c9b06dd87fed0821ac118f51832d42f560c6b061582cac3bd60a9b05dd8581d082315c931cc822b414261e02cc08c5ffc3ffe16710562a3784172a099563f085dfc11fe0cff057f8369c106e168f0f478787c123e095f06af85efc3f7e09172f849713c2c7a9de10fef71f862ffe1ea90bb38339c15ce1de705f385f9c3fce16170f0b8345c162e17170f8b8225c2c8e62b5303f858f4102e9de18430a2403dbc31fff0f2387aa4174d8de1dcf087b841a8e0cc705138349c134e086706b3b2a843e4db9e18400828242ffe1fff7c3083404160217010444832242c8e094704638309c124e1ea706d385e9c3f4e0a670f338259c17f208530b7a93afc2c7ac6e1043085c9b8dc3a8e10b9387d35e1c20ba50bd2a5384114e6d570f51832d47e1299614eb08252419d60aeb0f75827ac3f960c2b049582cac19f61ffb0f1d828ec170e08b526cb653863d4608a778808252419d609eb0fe582cac10f60b87256b6a387dcc2084d5870bc386817e1726d870e4384daae08a6c870cfc242e4e08a74cb0a7584932eec61258ba7d863d460cb5064d833ec3ff6e3612dfe8252415d616eb0f75830ac2c56092b0f1d82dec11360a3b0eec822d4596e759705de8778c13fa7d96f1b0c7ff43c060d91067e85ce4162271d904a4675863d460bad5cb087f2c1756087b05c8af80412da468f52b0d5fd41a5a536d06728778b72c35935262e8771b32c30cb505538273416aa1ebb04dd834d43f96162b04ea833ac3fb6163b0fd5822d4f1f69e6185d6859d3dcc38c610b9387d34817e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b04ed82e448ef25e6edfe4c5ffc130e29210b159047414561f773278adf27302217ceebe4c5d847b8e36a4f3e4c7a8c64421e2938b061f2616da0d6d0fcf82eb41b5a09491450833ad2a12162b0fe598f3c2df61ffb06818208c177983c98b5182b2c17966e62eee4c21ec3f960ceb0b1d825251b939e610fcf7d7263d12a6c905cfa0724128a0b150f8a827143b8a08bd161f831ec2cf60c2b049585aec10d61791174882c4410be1e2f05a6944bb03933071476487dada412162b0b6d829ecacbe0b6cc764cf1941812167b0464824ac10d61790d364c5a84173e16c56c64877143f8a0a6f045e87e7d25920b6d051682cb4713e085ec964c7a8c10f60c7b053d859ec3f960c2b0b15824ac2d0e16bb0b7d8281c177a0903068187ff417fa1eaf0ef19317537420b4d042f763270e92087b063d859ec3cf61fcb0615824ac165616870b5d857ec10d60a0704ed822f54e9290817ba485cb5ce920c4d042f7dd263d461de327fe8324cd6b9e749841882c334e9390812897878bb0e930b6d0f6492c243f960ceb0b439fcbc3f3dcb498fb687a8c2ffe8f89058182a0c2d0609830b7187b8c12ce0b670f9b832dc189e169f0b6f835fc13fe0c1d0f0e87d8c17fe089743288214d5892864974a48aa7c4541e949954f835b42d8a450f53248d2842f960a2b0fe5858ac13560bab066d833ec3ff61f070b758328c12920bbd2f37878a41a061795065c836434c9321211b0b8da930c930cb505dfb4924553ecda105b687f2c155a17cb05dd8d2844b21d249954f82db4145a1ec90b62b71248ec2ce111a50771263b8a0aef045e8e27b5893084d066682efc16aa16c5045e92c0dbea2276b18919771dec220abf348fa384415de0caf0ee287a957f121fd104428316c14b61fcb061585f2c2f56249edfc4eec4417220bab177a87f2c175a2ab2c7c4c30042ffed889042087b8417c217e10ff0829242c921e4706a38331c144e0d2704d38219c2cce0d670b40836041b1260d70429904fc175617ab0fd5821ac18d6163d0fe5830ac2c56092b059585e6c17b6163b04bd85a1c2cd60a9b052d82eec3f0e1f6b0f6d859ec2c0e1f270b62bda24109a0ccd0b53b7d44bb8ef61147088329c2b8ef8b13c6a85e9561e1f6898f51832d416da0d6d0516b4a242d4e0aad614482d54169adf5105098784c2d421eb90b9aa38442b8dd2898f51834b43bc60dad065370a263eda1ea3065a85a9c155a0a130f098304cbbe6169d0f2eb92243b8a389f0fe3792262f2a0c090404834c43e0a17850402762262ffeb0891c808214c166e17173f8e8a4836113bf09778482d5c17120be70b629143cad8277a0df84c7f5c3c2e2a9f29bc7bc262ffe8a710bb387d9c19ce1de70bf38585c1a2e17170f8b8591d0ca2607f0b1ea1424199a0c177284879342d8a5dc7285ca5425061209496a849400b06130831059682db410f60c7b0fe5830ac2e761deb04fa9c91c9281d509a2879ad7b2a13c6010f51794263c9aea70d284c32d4bb2e79f2c284c285c16aa0c4d7538a39c42d8adf5168f89400d78120c1713b59771c960631232bca942e5ec22691f04ea857542bce1dc50f52b482494f2545f47f88252416a21fcb0f758df4c1936087b0ffd824ac102263cf044d8780c3d721ffd0eec7482616d61f6b0fe5858ac19d61687053d9fcbb78130c1713b59771c960630b3189195e54a172f61104a09a47c13aa15d50af3877143d4aedf15004a002412f61fcb064d8336c10f60cfb0bc385e5511e2dcf0d004c7fec3f968ff0c004e6fc41b5aa7f147f887f2c19360cfb0bc3ba3c31fe30cb50fed858ec116a1e750ffebc3c34fe3087b063d87f2c185616870fc3ac3c337e3d3f1043d831ec3f960c2b2dbb87e1cdbe5d3f184b685cb4b6ee1fcb064d8336c19f617870bcaa23c5d1e1edf184a4bf2c419d616eb04f587f2c2c560b2b1ad98316c1b76087b0ffd85e1c3f360b7b05c3823c4100ab0f17c589818412d9d1f1865a85a841a6a173504ea8305c4ed64b031891a8dc4d23e09f10ef88579c3d4af7710fe58326c19b6087b067d87fec2f0e17954478b73c4d6be0aeb0b7587bac13d60c2b0b15824ac16561e3b05bd828ec170eb0f118d6773c63d460cb57478835ec16f6730d0615858ac3cda1e3b061d8261c116a1de31aa2833f4cbe615fd2fee7a3c63d46e0f158789ce5b11e308e57878d7f6413cdb0f18f51836b43cdaca10f078c7db4196a1e8706c3830ac12561e3b044d828ec116a35450afe9e65beee31f6d0f51832d43fb6163b04bd85a1c116a1e750b3a857f417fa1e6d0b4e8778c3cba0a5d2c4283214108e162b0b2d68dc61802276b25818c48c1282691f0af3877143d4aa9710fe8be5c43f9617cb067585a1c3c827f2f06909b173f2e30c010b5582dac11c20d210ff86a5c6196a6b5f067587bac3f96092b04d58326c19b6087b0ffd8226c3e22179531e787ae43c060c790eec639c62d9a1fc5109894c14e606611d2a01825ec16da1fcb05b5ae944c1be68def538c7b9c11f216c52bb1629c7aba286517318a74c5a662607f7a58b96c539a2084d0666be1c43b8a21ad1c10a51c416f664590b1585bacf7419471fec88b0c4f7420ceb7ad882babf0e3ffb10b62984bc8a1e72a904a48e0843f960aeb0b75827ec1856162b0fdd82dec5bc62c30ffd8c30043eda1e89110899165fb221f1504e285bc42be2281305d585eac18d61fcb061582cac2f9608ab06758286c17b617bb0b4387cac2bf6160745908d8242e5a2ee127fe937cc2ffa169d0fea82e643cba165d0fe09a9e3eb631fcb0615827ec3f762de2f2d8faac50b620ccd7668616c63eda1ea34d5887a24174a0b110bc882eac2f56086b063587f2c1856092b0595825ec2d0e0a470ef582a6c3db6160731cc8780c18ba0cfd0b4e8778c17bac6b111b8890c38d630945058a940e45b2235190b4966ac6ca1e5360f558c7714e3c21ea510d68e084199a21e10fe882c44c8b236090f368b0c3f9630c0104a4b9a4419d61e410fe587ec41756256afa58c88447042) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc50bb092de364b317b31a9187ecb24b39c990b5b7896700b20947061387a9d80b2a0590ae2aa1649bea64f1697485f2c14560d2b0fe5858ac16561ffb04c387dec1a06090304be85bf4ebe254f6d42cd9de4e3ee382106818240c12fa16fd385a953db40b37ae70453701671b5216c6c02cfb2651b521dcf057b87b3c139e174f0bcbb5e631f3371e139c8833141a9dd799ee4c859c50532a39904a282c543e2a441d39c887a24c8b21df1066688844159e38215d98adcc51162096cd1ccec664abded9991a50829842f96082b0515834ac3f960c2b0b1582cac3ff617870bed878ec2dd60c3b04c387dec6381d999a102b5a6440420ccd1fe0833adfb227ba0d8cce5a64840a38216b4c83335ed328e9912848340c1206464f1e8887f2c2d0e26b0c74ce16c528e1f69985bd991648071d699c0e494d832d3334a10be5820ac14561fcb0615858ac19b6087b04fd87fec3f7616eb1d70a1e443d121ea316f1859b4174a3320c14cdf4d4b36a34a14e98772674c529c998f62a25a3d93308010bb68216586320da905d485ea4132e1ff70447a91a49ad6d2e90f7badc6561325fab2d23911ac9d96911904816c2662b8a0bf70f9282e44c9e217cb0515834ac3f96162b059587fec130e1f7b0681b2c641205b71985d5831adaed21fcb05958571412f616870b0382fdc1a0609030f92b2c6612fa16fd3af8857dc2ef20a65061c8a6441771c3198f26a34650a320b570b0f98c843f6ef0e904a2aa0631a3315cd0feb829fca6f25a4704a282f1582d20976c28cf64642faea469069f764673832715b26b5ac464128ac8e96234859db62335fab6bb4bc06322338a191a7287db4c9e216610be5820ac14560d2b0fe5830ac2c560b2b0f0d8336c13f6161b04c387decc01e75f1040e82d7419b27bfb0fcc87a258432b9e8c50cc5eec3f761fcb06158336dc4d2082b32787086612920b651a72835842cc247face0cc30042ca21e510f1bba064152e0bc50bb08e08417e20b6b047587f2c1256097b058d8aec487ede8198f62a9da350335fab6bb4a99a5e033732762f46c0672032f8e9061f640663ffeffe967f4830dde9d216d6fff4c5ffc3ffe1e4705d38599d91d21f26e7f4c5ffc3ffecbe97a7485dfc11fe1e8f048f8357c3f7e091755f49bc254ed20b952e276afa62c7a9668e5f4c95ec2ffedde905ca8e40410a616870b7f85c5c3f96a7a93ebc8bf03bbd317ff56f48337d15d1ade985cf82fbc2fbed5e93ebc8205babd3090f040b87aa548d215dee2f4c2e449bea4ecb71746e7a63eda1ea32765911ac1206cce905c8993c42cc217cb0415834ac3f960c2b05958356c19b609fb0fdd85fec3ef6600f3af88207414067bfb064987a24505a1794e374c362c2f160a5306a985d2c3d966ad917186aba612927fd905bd62ba62e2e1ea93ebcbe1a3a5d371f73177993c3c5d364f106b0859842f96082b317787f2c185609fb0fdd930bb99d309872b659b213e9d317ff727485c5c3d5284e8f274f23a41a2e7c8ee274e60442dcd84e9b15abc3a3f1d317ff0fff87bfc3efec8e9058b6a3a63ffe8d68e474c7aa42deaf0e98bff87ffd4ed217bd0433878dc171e171f0faf829fc2dfe09ff0bbf8345c17f2085373b4a91a42e7dd76985d59385c63a9e769cc088773b4ed317ff0fffa95a41b2a39010b438261c3f96162b05d5828ad06d20d5f04298337b26d317ff0fff82ffc10a60afec1b4c7ffdead2085305d3830dc3d1e09173035a35a7302215cefab4c5ffc2cce0b370fc7ad0a42e2da5698bff87ffd12d20bff066f87bfc11fe17176a14857e5f0d18969e8b4a60443f9e428ee8b4c77e43e9ac1690f6f9f23b82d3f6695b3482c0c1ace08b7052782dfc2bfe1f175234832fbecd31e9f3e476d9a6914e4ddb4b34d229cbb8e5df0d334dde8419b625ab3cf37e9a66a421ead05b1769a6196a0949067587f2c13560bab0f0d85e442db208b90648789a63eda1ea30f0d827ec2db2777705ae835ec16f60c2b0b1587eec130e600f067e87ce47161e469f8d48228b48d34d6b6234d8f5c806e606afc34c5ffc3bfe0a670b33834dc166e178f0fc78227c193e08df0b3f879fc2dfe1717561482164e2b61f7763d4821359f51afa984e485e539f531ec573d49229cbbe21f532eeda9283cf5317ff051f69ea62ffec128e3d4c5ffc147e1ec50fa6b4ea41ada087b0b3d87f2c125617cb0435981aba75316ad245385a84bbe22ab9051aa9283fb531f6d4b5482274193a0897788082afb9b53082f46d4e60459692acd0dad4cbf043f9617cb0bad87f6c2c760bfb045a8e084172217ab06158f204490215fb17dc7c6a63e0e0887064382a1c3f960c2b0b15824ac2f96175b0fed858ec17f615fb0b6d8301c163664f1045a8bee32d5317ff0411be2a42ece0ce705738779c2fce1fe7068b85c5c3e2e16476254a4aa46bee0d6cc954c21ec14f6167b0fe5858ac125617cb04bd8346c140e2bb106819dddc2d42745d04738205c3d8a1f4d2cf3712a62dce98117a147e2a6196af52906b6821ec14f6167b0fe5858ac125617cb05ed87f6c2c760d1b0435beca58e5208b56794a60442deef101056773ca618021f6d539485e041a3a08354f3082c3b4e532a9f531471ca61802eb290fb67eca618021f6d6be4b2ca5d6531e5504aaa372396530c010fb6981ac13521fa904348231c3d2e080f0b078323c171e0a4f0b5b823643d8a16a137478243bea5317ff05d6a38a43bfe0a67069b85e3c3f1e089f046f8337c2cfe16ff5614a50a4e2b60dbf0fbb829343d8afe2905c8b04a62d4248a7051f7f8a61756086b0fe5824ac3db6167b73e482db31c531f9f631482c3cf6c2a6294c0882b3b4c53acd10f5b718a618021f6d6be4b70a413521fa904348231c3d2e080f0b078323c171e0a4f0b5b87b141a9a4b790b509229c121ddc29ad2382db4c6c2625ad614c5ffc2f9ed4297a14e3e2559a1b429b035b50a62ffeb7c8ca14c7a8c3c5217ad0b14aff243bc60d2d05b6821ec18f6167b0f3d87f2c1856092b059582fac1b56) (ReplayFast.packedGroup 6 0x98858fb4823a4190269f70eea87ac47591b085ea02833342d9a085f05aaa8c1414de0cc505218e0843d460d0304818920412fa16fd056c85b643c320a6917e087f2c2d0eb3050f17822e43e720cfd0bc88778c10d60c93267c6cc163e4a583b1101b1ba492f1a305ca828e0841a060903124082b647f823c810f518286c2d0e1f990bfe829e46d699505f5028340c12062481056c85b64153209e92887a7815b4d22fc10bd882d943f963c5b067582fac3cb60bfb30fc9d56c2c8a3df527dc67816134a1fd1430285e5415b616db0615858ac14b61f6b044287e1417e18605842282e1417e208852e7985dabd40b0cb504038301c140e16070615858ac12560b2b06d58346c3db60c6b056c85b642f2209e9064887a24134a2c49042285e53a80be75940e4b69a412923ca10681610179c720c76fc02c5a8c2c660acb7d34a0f23d00b094505e2ac06418ed8805860085ffc3ffee3f9062087b843c8e0d4706638289c1a4e09a705d38219c2cce0b67306b8214c17561fab063587f2c2c560b2b04bd8346c2c0e2bb1068187c9d67f2094505e2a25a42e8db3f9bbbba72642ec21746f1fcc5ffc196ab539599cbcee42ece1f67067382b9c3bce0be70bf38585c3c2e0d170b8b87c5c112e1647040baaee5d772e8793a2ea93e42c7a0abd04de8aec4a006097b06bd82ded25521fcb0615858ac17560b6b0af58786c19b61ffb04b587d6c2fb61e3b0b75830ec130e4b5f04a4822d4644608f1060b83005d9f21fb10f20820d5c5f20bfd06d6829d3c5f30c012fb28a2843f4a17950ae4821141b8208d8f67cc300414e208a13986879d44fca0dad0ffe85b248cf1a4f9860087db4cfeee17943bc87fec180e1fcb0b15879ac12f61f6b068d85a744db20ad90b6c836649d720be90be0857a42bce0c0905f887b9c1a8a1f2506668285c14e21dc90f44960ecfba9877986818240d8af21fcb05d58786c19b6087b04fd82b64eeee0d7b05bd830ac2c561f5b0b758261dab42e2693343bbd643ffa70f95bac85e5412da1e2904a482b94108a3222e2bcc5eec12f61687222395a3ceeee2db1048d8346c1856162b4954857ec2db6600ef0bcc7db4103a84790fe5825ec17f61687673c8adb52552d278e73cc3004100e0c070b03830ac2c560b2b0b3587dac1a360c6b056c85b643fd217e90f2087c8410120bf114098e153a4f31ea3065a8340c120644476ad09dddc3efa75f105018333412360d1b04498324c1856162b04b682eec2db6afa90556611e63eda1e1b0ffd85b6416ba0d02f43cc7db43d4617cb0415828ac1a561fcb0615858ac16560cdb043d827ec3ff61fbb0bfd8261c3ef62bb1201b98bbc1a0609033af89803c103a0a0304498324c12da179504e48b64bd7739c9904736aee6128a0bc544b48239be7731f6d0f5185ffdae720c9d058182a0c2d0609830b7187b8c12ce1f37065b8313c2d3e16df06bf827fc183a1e1d0fb182b8c17fe8f39779c878fd39320cf705e285d84199a80b90b1e8ff04196a17cb0f35833ac2e361e5b0bad87f6c2c76097b05fd822d43e8a0c012ee382afc7042606b110895b042f561fab0615858ac3e561deb060d82a6c3bb60bbb0afd87dac1a3688b97f9c87905b972094905d68bbd3b9730c010f44ba2e42d5a372504ea879d42c061ffd0eec82b959202179516c88269417e216190f9082363d173096d19d682b2417e188b9840083004150209410640877544e0a16ad3cc2602e6196ab5a8ff9cc30042f961e5b12bc87903de730cb50be2826f5c8d18f39f7ec833dd39321e3eeb9cfe1a5a5b20bdf0b938783c3bde0ad70b1f8367c2dae17df05f78243ce2b6ce39053b6cce63ffe0cff057f8369c106e0c370b4787a3c3c3e091f04af85efc3f7e091738adb38e41aedb5398fff8e40526d2168704c387f2c2c560bab0515b24e4186e1e8f30358245b927317ff0429877fc14ce0d37059b85e3c3f1e089f064f8237c2cfe1e7f0b8b9c56c3eeece398f62b3fa31c730c010bff8213517b297d94d1c85904158e1f8f0b2782b9c10a6d7d8cd1cc5ffd84720bff0b3382cdc193e0cdf0f3f85c5ce2b60d4d0fbb708e610a6943905938335c2bde1e5f04ef87f9c173eb43904a6831db68730bc50bb0b1b632873e0390524859243c8e0b67306b82eac10d60c6b0fe5824ac1656097b0b43859ec2c0e2bb16ad0780e694be1ea36bec85b8c3dc60cb777ec8353419edefd985e285d85af922a9f1090ac9441291d7d9e96cbab632fb31fff057f82e9c186e1e8f048f8357c3f7e091738ad835dc129a257ac5ecc7ffd3db2e3d95474a4f67cb2215cef1ece376410a6edd905938335c2bde1e5f6aec87f9bdbb38da90b7387b1d7db18dd98bff82ffc19beac28eaecc30043edabed90fca859543caa095506aa8249c3eae0a0f0f778597c3ebe1edf04ef82874123a08cf4c08831ddeb92fed9eee4a1f237db38da90417a1b633db30c010bff87ffc2c820ac70f4787e3c2c9e0ae70429b4b64121dc6d9f3aca69630db3fcd946d485e5d1f320d4d0f5b7ab6617de17df0b6b8243ce2b60d4d053b74b67b9b2082506ab8203c143ebcd97e6ce36a4169dbcd9d23485fbbb9b3d4d9046b8583c13de0a5f5a6ca91a42f3db4d9c6d487d3ba9b3d8d90fc887a5c12ae0bd75c6ca91a43dadb8d9c6d482e5bb1b30c010fb6b896413521fa90434831a4118e0d9706078323c151e0b8f052785e042c3a0d1d0f26a3d63deb31ea30bb182ff4dff98f59e52ca9d642dedb7598f51832d414260afcf3acc7a25fb51a759841185b14117a0b0f68ac87a8cbb8e3f097b08a384413ee9d590675827ac3f960b2b067d82e1c177a0d030481833f4db999d598f51832d512b20bbd067d82bec3f960c2b05ed87f6c2c761687054d820d4116a16754f30836b41292da590ef16256612061ffd752c877dba2b31ea3065a87fec100e1fcb0615833ac17b61fdb0b1d85a1c153608b5041a9771c7e129e613223bd84412920dad47088778c13eeda59867eb240334b381c910f07a966d91e50b9262e7296724b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162b05f1836ac14b61fab053d82db4182609910526832441b8209c10642823bc1232ab91045e828fb9bcba5e50fb5858ac3f560a7b05b687b241321a5e586048f1941192167b0495821ac132199e58bff87ddda8521ec50ba6857e59fd1b1e58bff82cdd4cca1f66f0f2c5ffd89caa6650eff8299c1a6e178f044f8237c2cfec6e50fbbb50a43d8a15f9580ca29943e9a7d78e372eab9416d61f6b0fe5858ac14f662b536bb6ab96196aece51a50ae99418120ceb0418828c43f9609ab05d598ad520ca09910f7c83243d9cb17cb051587f2c2c56087b0b758261cc56a17ff3f97822fb89cb17ff0bb38339c3bce17e70b0b8345c2e2e1f170b23b039411cec4e90f62877e4e4beb018e072c59c5beca1df95fb2d8ad514c9df658f5185b9c2d8a62b54832ad594112a16f904fc85d8d62ca09e70f7382cb5dacad3650be5828ac3f96162b043d85bac1ada17ad04a474d96102e56874dc0b75942d4262d57eb2c79351c22f610eeb2ee9952a120c16f6b2c2dac3ed61fcb0b158c884c209b5658f51a4194112a09f958b282cb41a5a1de30b4382e1c3f960b2b043d827ac1ada35f704a46c59616da087b063d829ec3f960c2b0b1585f2c19d60dab0ef587dad74ca16a1040b95a1dccca09490f2692d73cccb083152846999617f216f5453261996fc2e5d2b45326e996e6720c00ed32c5ffc3ffe1eff0fbf85bd4162d8a658fb687a8c2ffe1fff483282c742e3a1f1d0bde8278c2bc61fa70633858dc126e0d8f058f85d7c18fe1eff0fbf82c5c10a61ea916d087fec3f9617cb783282f3d302217771a508e083e0cb715b0bbba7264187d90658fffb4e94172aede173d282bfc186e1e8f048f8357c3f7e091771929713c82f217290454aaba3cf4b17ff0f54a99442ece0ce70ef385f9c2c2e17170f8b8591c102e1f4d0f62b93a3a74b8e396812b8c95d04ac9254a928214d0b4acda50607857bd1b52174ee6d2f5695cb4a0cd76cd287f9bab4b0d976cd282b9bcb4b8da9625485e5db34985a585478797d1b5209ceecd2e4c9418021f6d441287e542caa1e5504aa83554124e1f57050787bbc2cbe1f5f0f6f82874123a08cf05cfafc942d4298a55c5285b34199a09f1042f85b14117adf5105aa9771c4ed6f611189192c0c3f3e8e11348f878bc14de1ea5765282c4496121fcb0b1d859d43cda5f5cf652c252419d609eb0fe582cac1b76087b067d87fec170e0bbd7c58833f41a05b8a5fae4891c50f9198a58ee487a25fdb20a0906668217c2d8a08bd1f8482d5461660d352581a6c942d11bf258504b2c95464ae7590ee48333410be16c5045e8fc2416aa5dc718598c48c960650b90b4495e55364b16d10608857546fa5cb2584a2822f5d4b21eaf40e287e7b264bb5256e9278c9751d2fa24d192c7ffdca4ab5256e92aa3a41aeddd25f412b24952a4aa6290429a6044119e8824da92c5bdd302216b6ca92e64941801e5258600859c5f44ae82564928214d124a99258620829051b521ec6e492c5ffd54498925c31287e54124e1f57050787bbc2cbe1f5f046782e7db44a0a6f04628878503920ccd042f82d54117a3f09258189dac5a0e3123348f61897104af868fd12c7ffc3d1e93d8ed12c5ffdd04aca255512c7e3d1bb1ca25860087db5104a1f950f2a82554124e1f57050787bbc3ebe1edf046782e7d704a1ea510f0a07243fa20b110bc88d82417561e6d0fe5858ec2cea1f9edc12c78bc11f216c53e177a0963eda089d064eb36a3104bd2d90487a36a4199dd025860087db42ffe1fff042ca20143f2a1e5504aa82a74124e0b270fab8335c141e1eef0af78597c3cbe0d5f0faf8337c3dbe09df04c087e04143a091d0ff38214dd00a84050bb082e7d610a163d04deac915358aadc50fcfa79847f82163ad6e2e57143d4a21e140e487f44199aa744cae2e9714134ae9c4d2e2c32d412920ceb0fe5826ac17560c910bc87a71703921fd1066687e7d4d8a9ec50bcaa071415cab6c51008adcc3038b1ffd05c8879d4a41a0baacf62c336c2db61fcb0b15879ac3ed677b8db62c7a8c2ec60dad2241825b34d8b175b046d87f2c2c5631a506b5829c3358b8b45040a830543dca1de579a287a241a9281c904d287f44199aa7450f1782e443d460bab0bd587eac10d60c6b0fe5830ac2c56092b059585a1c14b615fb0fb587b6c2c0e0bf10bca85e142eca9a910b82822143bc6360905348360ceaba0be304088780c2dfad745052985ecc2e9609390611835f4d3edd7458b5182b2cc9b6f804d3a2c27a4162217911b0485eac2e5a0c2b052d8241c16860c84c5a2f7515e68b0b9105d5821ac3f96092b067582fac3db609490bd88a64bba8b1e8940e4826943fa20ccd042f82d543f3e0b910bb687a8c175617ab0fd5821ac3f960c2b0b15824ac2c761687052d87dac1a361edb0b3a82fc42f2a16ad0f3682a4c166208450bc28d8243bc608d9044282c4417c60a6906c1878bd348a08ed06be9c9e492f23be30ba5669162eda69f71d648788c2baa46750ba56c91614de0cc54242b09147042a384e122e211503920ccd042f8290c7c8e0dc30f11826c42cca174b052987dcc1b0a1e19642282e442f561fab0615858ac18360d1b0b0c82363908bdf852b076211612920ceb057587f2c18560a6b05b5825ac14e236a51c2a82fc3bf0b1ea305d585eac3f56086b0fe5830ac2c56092b0f35833ac2d0e09070fc387dac2cf6094940e482e94199a1f43053882fc415921f9f04b6836b47869a3858f51b661417220bab0bd5821ac3f960c2b0495833ac2e361687054d87b6c12920ba50bca85d941aca1de30eecb6963b30b1e2f0f9282e44175617ab0fd5821ac3f960c2b0b15824ac19d6163b0b438306c2bf609070fc387dac1a361edb04a48586411b20a99534285de43d5da6858f51a0724199a085f0fa182d5414863e4713b5b1ba4884a1f9f5b98859d5deb216ad0ef182f8c3f4ab2590bca8244c108a097d05f882d44181ac485049c925e4136a1ec30aea8ee23890b98850400612163b92d7c91f238333410bd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x816cf4ac5ffd252a0b7904ca83654569271174a4a821354cca1ef90eff8299c1a6e178f044f8237c2cfe16ff0457828fde52b16c5045e9f08dfc299295c532b69942ffe1fff5e4a9f2d4122dbc95ce4a98ad5c6499c958fffb32554cca6f08e64ac5ffc3ffe08ff042c8ad257ec994958bff87ffdb12a08ff048b9c45cde128a64ec4ae199563caab15404ab7c54152a8a656d32af4542ffea6650fc78327d862980958bff8337d4cca1fe6ef8ac5ffd762a1767067382b9c3bce0be70bf38585c3c2e0d17058b85c5c3e2e1647748a6ec562ffea665064f87bfde629ab158bff82ffd4cca0896f98ac5ffd7a2aa66505ff87e3c19bebe14e18aff4541b2abf64fe8ae64557c29bd158bff85d9c19ce0ae70ef382f9c2fce1fe70b0b8785c1a2e0b170b8b87c5c112e16470429ba455322b0a955fb27a457c3ca0a17315aa4194569209f90b6287b9c149a0817045ea6e05fc2b5dc77eb26f8562ffea6650eff8299c1a6e178f044f8237c2cfe1e7f0b7fb87941b7e99e55fb282de4112a2b490f7c82be42d8a08af0fd798ad5782a16a1051f82d3416aa08bd4dc0a38442e69bc15e6f2a5f941662a4150be5828ac3f96162b05b5821ec2dd6ba5106b669056196ad01504a4833ac3f9609ab05d582dac1812f015064882643e02b0c0104e082643a02b0c010bff82ec42c521e4106b68293412820a6506e1829ec9dee162b052187dac11de0c31060465f9618021ea30bff832d41012176b0fb5bb5941856) (ReplayFast.packedGroup 1 0x2ffe929505bc826541b2a2b494a4a821353d2a176706738779c2fce1617068b85c5c3e2e164704fc87b9de52a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 16 : Nat) ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h55, h65, h77, h78, h87, h121, h142, h155, h193, h200, h214]
      rfl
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : assign p 39 = false := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b39 b43 b60 b71 b77 b96 b100 b107
