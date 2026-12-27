import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760605864921497911300))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057))) (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910161) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384938639))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 65424767508519))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 135801968320663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59928820162573) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 44535523106831) (leaf 61028331806735)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))))) (.fork (.fork (.fork (leaf 131405532717199) (.fork (leaf 131406606491847) (leaf 131405532684431))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 53331750412365) (.fork (leaf 101553901283135817486237712) (leaf 102158438020455122562727954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741))))) (.fork (.fork (.fork (leaf 64327403610133) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))) (.fork (leaf 134704470319301) (.fork (leaf 121510599237781) (leaf 119311307415701)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539))) (.fork (leaf 52232641470487) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804116164807))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 53332690018385) (leaf 70925010329689)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313305) (leaf 70925010313297))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4358451)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4211007) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4309329) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4342099))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473273)) (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4506063) (leaf 4538831)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1138707) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1138779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 1335315) (.fork (leaf 11274616851) (leaf 11543085075)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 548883) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 16107044883) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 16643981331) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14228676692) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xba528b4b07ff97f350930074e077b81e101e1c0789478b8272cbe4539d21ffe5fc3475901df81ee607ce03e883e9d1f565f901f2d0fff2fdca28780eac077c03e003e181f148f8e2f915c0f87ff97ed00ff80fe703fc5f9eaeed17eb10c1c0ec6078783e1c1fe65f900fb95fa5431703b380f180f8f03fd17e403ef57e791d7e0f0a03e081fc41fd45f901f6d5d29424b014281ffe5efe2fc7a10d01d360eab075f01d880ec8876603ad37c89d0257d0cbea40fff2fc283b281f1607f407ddb7d6109797dae1976ddda2fbfa33681d8e09cbbeaf5f7d425e5f58afba22728bef2df701d6d5cb82f9117d5d0f7cdef51eef5f220793a1d400f22e8121ffe5f6a076503e2c0fe83c25be0504014473b7c88bbb409ca030617d7510de0438047d83b1c75f8a0e82d4f5cb82f9117d5d0f885efd0f7d5f509b9b5f5326e6b7c881f748782be057d421ffe0e9ebe8d0fff2f9117d201e648f2e03a801e440f30e812ba52868296810efa078597ccc3c5432ed1ffe5cb82e94a1a080cd40cd6066b83b3c1ff489cb2a96a8a2c0f34dd2943414b548200a1731ba528937024e024e812760788078d02d2c13965f22292db72e0ba5286822ab98eff82e623ffc0a7c0bbe03ac03acc1dbe0efb07b901ee81f3c0f9f03e903e980fa887d607d70125813960f976e5c174a5195606822f8182d2cb0f48560274535158aae761ca0a1574a6b9705d2943410219aaad43ffedffd7bed1f0f3a36bdf28f7374095ef743e0ba04af7aa3e3dd024239d1976dd296f1921580151c5e392f39216880b4c5e3f2f21a2898144e05140515011f00cd2079147bfa12580a14590c443317ab0bd8e87344737257bd2e308dde06f5029e81be607060385038fc0e7806f413e78316918b6855c4e3694f9c15e61146bd4c0fff2e94a1a080adc0afe46c3a1b111b148d0e03450345c1ace069606e381ae0bd1c111c44c5aa0842eb8095a0e7c01e990f388f5f426f3faa853b029dcabb852a81e32a5cca954c1731ba528cab03772377d1bbc06f00385038fc0e780dfe038481c600e84111c42ae215480aa208d605dfa329c0a0406190a84097782e6374a5195606820385238591c348dde0378037a80dfc0e2f03a0839bc1c8c055c48dd815480aa208d605dfa329c0a04061907afa2f790c900c6a0cad08e7465db74a519565e3f19aa1790d144c0a2a03c8a12580a14590c443303ffcba528682055da72e84a3a0e3f4390239191bbc06f006f501bb80e680e0e038883868a000079c6b3d814588e20111c44c5a1e9939f004de07afa148014ce86b8468b83628b12d74a519560682024b5724ae94a1830092c0b4b028501e46e96d74a5195606820284812589d1eaf7b968104962eed9778411ce8cbb6e5c174a5195606822ef3228389ab4d4812c39216500c18557344330289c0a2808f6023e019980cd25deb2f03229e835445e08439a25c611bbc070a039e0447118b68c5a53f9a311ca77c101e425b0f5faefe23778cb2d72e0ba5286820af7977f11bbc070a2ea8244712837779eb9705d2943411779d0b805d29465581bf81c5e0e4703948399c0e820abf05bf956f0194f6a22b9705d29434102858a77c3d7eb9705d29434103de8aae61e52ba5285092eee83de9d02574a50d05515e169774a611ce8cbb6e5c02d5816ae05ac05ad02d6c19b60ebe03b003b980f080f0b03e001f381f3e07f207f303fac0fec08f7066583f3d092c5d2945a58142813960fb76e5c174a5195606822e9681f899ab4d4812a2b161c929a208662ebc976b1142c53be0f695cb82e94a1a0835445d98439a239a92e308dde037801c280e78072a04c52316dab7827f369df04079096c1ed20b98996546ef01c200e5255bc05dfa1524bb1c2821baab040142e6238591c2e8e1a437801bc81bd4072e06fb039ec1c8c0c5a462da157117ac0552057982c991036882f08a3040142e6229cc14ee0a7a0af7961d8ba945d5046ef01bb80e1007292ade02efd0a925d55470b2385d1c3486f00379037a81be4072e06fb039ec1c8c08a744532157111168af304178315d17ac2c9a0802898b44c5246ec39f0f11a080286f806f981c28114eae6513175d3e43772377d1bbc06f006f981c280e5408a644c5b56f00898407a0b9892074385238591c348dde0378037a81c360729038883918099055bc05dfb61e00c341342b9705d29465581a0aaf7c3ffc092c4e8426e093a08b6744d9007ff972e0b9be84bc2e8081ff01ff40eea03c503e2c1f4e07d407f381fe01fe407ea47fdb7410928c85a826c5a33fc42668e8e437901bc4b97012302aa9216926d4414f09b1685a8928d040142e6372e0a92e5cea440d024dc0938093a049d81da81df4077e078503c3c0f10078c03c721e091dfe85a804e59292a521570fc9d0a4db126d813a2c9d064daf22ab81f6013964dad1f7f5cd147ff972e01df4078803c523c680f1c87825cd181de1182e09ca050dd48c87ff972e0b87e5cbd03fe03fe81dd40f8b07d381f501fce07f803f523fed1e64bc2526deb72e010cc4d7fa95b45572a4b93a2c9b1a07d85b2f0b0605a5010051ffe5c19467f81a000d020682052d8297c0a6205320533137049d045b3a2742171f11034076a077d01df81e140f0b078781e200f14878c078d01e39286e11b546e5a1b991a1c0688069501b200da406a004e5951c994825c7e450d8305c0b880b8b2474a3bfd169e0f07612230eed118e046c0465419da520971526b6c3ffcb87e5c7866d787f8ae27971b5a92e4e8522ab936c49b604e8303ec16cf152ca55ea1ffe07fc07fd03ba81f160fa703ea03f9c0fe80ffb5e16846d55d1e4d8b46e5a1b991a1c0688036401b480d40457d47ff82d3c0fdcad6e5fdfa17088292414b41a70fff02e202e2cb88807fc07fd03ba81f160fa703ea01fd2e1ed525c8aae4d8e274581f62e0d43ffc94be3fca1ffe5c1a07f383fed286e11b566c5a372d0dd08d0e068d034780d380d3707dda2d3cb85487ee62f5c244847323ffc169e07ee612230dbc381843bb479924fd4118e08ca2dd5023cd10b6ad3f0fc94557740b0fff2e07228780eac077c07b901f001f0c0f8a47c70e8107bb43ffcb8068b56075f83c280f820f9e03f883f9d1fd43a041f6d0a0e024b03ffcb7ec8e9a03b501db81dbe0ee603ba03ba90eec3a040ee10b97465d23ffcb0c25bdc45d3817500cc00ecb076701e301f1e07d607f581fe80b9c05d103fe336c12e0886e2468701a1879ce0f33496c97b987ff96f4d0930074e077b83bec0f080f0e273a878987ff96bf09b825b3a2da081e281f160fa703ea01fd00ff00ff207fda3ffcb6f8dbbd429e11839784ac97903f722d3c7ddd15f51ffe5bae6dda884cc8c1c8b4f24bc87ee8745a3a390e908dde0379037a81be6be921ffe13f507992286c10cc4d051732153c843b0098b44c536e6942668e8b474721d211bbc06f206f5037ce8eac100511ce85cc6a7681571151e083605dfa2fd812de05fc26a52206d19668dde0378a37cc0e0c0e3703790471c0e0208fe4b5e89071114c88870249012b113cc29ee11ce85cc465da3ffc928cdb472da404fd41e648a1b0433134145cc821b204c5a262943b821332da921758094c04a805ed817b0b0f086ee4378a37780de406f806f9838dc1d0c0749038089071196696bd0445a2438121e4a5e283f040142e622efd0aa20bf602fe01571106c4b5746ef4d4aa4bccda987ff814f08c1c8b4f03f7325e5e12d6cf91df40f0bb6734e8b26c75b39a6c69442879b43a6e48bd6c24b6644daf252f9155c9d0607d8b5cd040142e622068126e049c074d81df81e1e0788020482ec80f1cb9a32d9036c7513940c1728e30987877fa3058b63809cba8e509ca04c3a1c291c2c8e17470d237780de006f206f5037fc0e3c0df6073d8391815340c5a4b5e82198e88c10050a745aff440d03a6c0efc0f0f03c401e39143751ca94be455703ec549387ff832acb5e4860e076303c3c1f0e07d203f913a343fc410011ffe59466d71a202c08680e9b075581d601d7c076203b22f39c13963a039b9b08e745cba32ed1ffe59472b6096a0d144c0a27028a028a81d5c0efa03dd01f101f16879147bba27280c180c72043316a11b5828a77050b03d7d08b45a8513e7832bd0cac879c42f8d6b485cba1168b54c8dde038501c401316849e2d4294000195e865643ce217c40a2c56b42943213c54f14d80a05e301ac10d140d0e034d0356c1b17654a0ddc0e2f039a01005172e85cc6d42832bd0cac864402f894a190bc00bbf6d488206dae66079c6b5a03d7d12dc140612de2fd94280838591ebe86f02b5a01c44a0001e720a048501425b08d6acfe17d3ad308f7a8200a17311ffe5a47449b8127012740e9e078581e200f148eff43bc227280c180c720433013110e148e1746ef01bc81bfe0e8b06fb039ec2d7a100f04532229d18b6843a2d2e81e01a9024dae45af12aeecc1c239911ce8cbb5ae5121b4238e0c360779223f90cdc8489044d0124819dc12830779b4a8909bc05200533a1ad97f5235ba1ffe599c076501f500fe80ff2079923eed784a598907ff81f91b43e886610ba8cd3cb44e0f6b4324031c8b0768656422c01b891b8ea3d8468701a280b701f7046d382c282e4428580b98d4f210ba8eefca9da098a5ded855c82e623ffc0fdcd7bb442b953c842ea3bbf2539acd3cb3700c72022d167b5142c0f6b6cf702efd154c59cc02ae21311150e049e2cfe019590c8c59ff4687034a80d6006c8af890cba46c58372ecaa41b891b8c86e446e5234380d100d17068d0356c1b1606b1036481a401a5f657a151e5d6a11ce85cc44c52262db3980bbf4e7e212a0151e06ee46efa1bc51bcc855c46ef01bc00de40de7055382ce80b380df3038481c600e020e2b08e385af4139c250244532226809255ab2080285cc47ff82f7c154c096e02fe025bc17ec055c47b5a1520ad68081b66a523d190de28dde044381bc9d7dc17310a183bc36b6a353a81314898b46ef0377d0de28de644a7825381be606f003790379c177e91c7072f81c041cb405fc04b7894092d7a0581173b88a682e6232edb32285dc033603b1c0f308fba44e5018306db8578eb31a875044e516626c65cf094b314d989b0f5596042b0015f89b5c8b5e255d831c8172e8cba6560234380d300d7a06e582af8b2c886880349035fc0d9206ea12e2817211b4e868a06e3832bd0cac8c8b2c49a3319178c05e12941047e816348aca4459887a86d303718195ed88c0cad572903f12d7f82002116808e0883b042da10442984858c4273360ec8fcc331923f35f1ead680516027309e2909dc868a06b32369c1a34588c06cb573487ffd94487ff964f50a7c0eb203bf03dcc0f9c07d117eb0fa787ff962c8b216aea42c5c8100111ccd1e51e1693c845d1e58a71753afaec7bc83dd04369236991a1c0688069301a601af406c206cb8372c1bb406ea02af13b7823f2591a6770a20ec16ed0ec2080088e64407222cc08224ee04238216310b604e90253f023cd195c848aa39b0fffb2090fff2c5d147945d1e58a71e12963fd1d5c0efa03dd01f10a4563e2e080285cc47ff963c5126e049c078581e200f1487806c3623bfd0c180866a4b5040142e623ffcb19e0eca03ea01fd01fe40f3247dda1f91a38021962a7908720669e56f1463901168a070d8a24238210380bc00461040da2efd0aa4096f02260262910ac8a7610f886f6865db632cb17a866cb18f0401420603b1cae101d720b988cbb6c5ea17700c22061206650333c1f8ed2b10f31587a2b841479c3ca43ffc08680e9b075581d601d7c076226e2876487ff95b0508680e9b075581d601d7c076203b2346411397549a0dc48dc7468701a280d3147a2172e8cba6c4981729172c867805af85c01198c8d0e06e721b880d140caf436b195585cba1b491b4e8d0e0345036a81b8ed0a6172e8cba42f88322ca50c8cc645e30178411cc8b5f02e422dcc165608f342c5247e90d94868a1bad07ba2b9707cc82e6246ec8e5555e5089c0e17528a08a6a6e6b61b00f300f2603c883cb9d01c10050b98881a049b812701274093b074f03be81e160788a4b705cc465da3ffc177605de0317019a819ac0cd703b303b3c1e2e0fab07f981990199c0ffa652d232acb09856c10f3504bc04e5161210c183efa1f7c88662c20a31c8b06ed288422d583bac1f935607e5c1580777e54f22a9957fa83240232c0caca28a08e1582007e5b47959b5c8b5e255d886c89580898b4687012780d0c06982553a1a280d2c06ca06e38750d82a0065643240322ec09415809a0a54f22a990262d1314d7fa424f015b847b00656576d212d0096d60121974845a2c050331916be0a2f02e4243b53c54372d1b9c8d0e034501ac00d5d5bc208028fff11ec08720afa0081b43d2210389d9cb4a2a07104004200a2e5d19748fdf6bdda31c80adc23d810e401540195e865642ae217c4150e054829432206d083857cc04c5212d812d40f6e47ada1918adde052004072207cafa007a4426f15f4c198c90eb46e725e048fcc2d7c0a3210f11635061c0b87a221c43094c2614ee52884b8781e9108b55ad216be0a2f284a8b17822d011c109e0858c427c047e509cc8d8f468d0d5f87ff855bc2fa618336bb015e6d0c6c57aa0ab3a34a90d2cae8f468701a281b540dcb2b7034a1865d23ffc0d308d374687034681a540d870374011c9198c858902e422e590b742bfa08008b97465d219590be2528645e315dd10d308699434d234d91a6e8d0e034401a281a2e0d1a069501b201b0c06e1036301af80dd004724238af18823f2055e2750022cc0b148c9a4407248ac19de083f057523268200223991ffe1567469521a595d1eae81468701a2808e80d3f06c58372c0d88201b08fc82bf92a8e1f60101d08e645cba32e91ffe06864687a1a255d3cd73d068701a200d14065646950361c0d780d86037081a681af605f10239211c54b780afe42af14a1908b056ef0479a326908c4048a06779373057541a190d128d0e0345034a80d34047252de016242e4447e42c6418701296044404c5a48304d355ca50e9c0efb03c213a3c77f55c910a7c0eb203e713a3c7cb410050b98d70842a0815081d660f9f05db015b81f2e850a2b8b2219896803c9aae2624ff4a48d70f82ff018301e4cd70eaab52ed449ff23d82961032bd1e9e8c6f04df23f98285157bd160c56e46b7315b89080288e76747a21bc087008732b7d15b043a8417310c18523e2aaf95bc8177e86190547d55d8623aee086390656827304f0834321a251a2c8d0e03450345c0d900dce06c74ea087dba219ab6155b4c1f6e3ced2b608f27831b031bc47b80b97465d218d818de0cc645d5a16e80c3c18600b91050c5d6756ca4306040dd0e688dde06f989c1cad820f2e9d1f04014473b5b1110de0438023f5240ab5a947811e5caf9e259004b642fa615674695234381b540dcb0f1d132a82faa5f2609795aae172e851628e9a34381b160daa06e5959585d5c14084bbc239d1976d69b45ad85374aab84ee2291f15a709d948a76053b829a814de33299e1f050c3a5f08e742e6232ed9d788b5702d602d68aafe07a06aff159d10e4c8e4e4727a37780de006f2039a01be81c2c0720073d0383cacf6098a44c5b29d039f804ac45dfa1520abb0157214ec0a77028602299114ea17a4220af78820022e5dac988a1603da231c80a2c045a28e9a34381b160daa06e59595817568c8f032b237190dc88dca4b0da1a201a2e0d1a035881a401a5e04f142382251d9c9c129009e286b146b321a201a340dc606cb032bd9d40195aac6c8dde06f981c281c7e073c04c52262dac7095ef453d0316dac7a055c4e36cf298200a15200ad2081b44270451ab03229e8892c10050b9885c0072f01cd0ac208a8f02a402efd9e3e081b42aa0bf6515748e17438621bc81bce0df6073d81cc80b54d61842b48229d08a28a7a02130316917e61686080285cc462da315d14f40bf30453210982d0c10050b988ad6456ba186408820bbf678f8206d0aa815721be6070603850229d1314898b653a14f9c8f6417310ddc8ddf437a237780de00dea038501c980e540e6e2aee0262d9e5a55bc177f08e7465db55d916ae05ac05ad02d6c0ec008f7047d0332c1f9e8fb74547156ed0c1808662aed33d2514ee050c9f0955d346ef55c882e622fe80bf4111c453b8c5a86fd01c281c7e0726072d839fc0ab88ad65e7301864987f52120b988729039a156f0177e8619056b239399ed086f0053b839ea954c1546795417311e5cd59a2ad4248c1231006ee437a237781bd45456071f81c981cb60e6e07ed22ad915aca7ff240b04016acc240dd0e688e6e46ef037a81c7e0726037a02add79cc081b4553d59982d3151587ed41005a8ac0fda48e2a16981c7e87204e5d094741bbc06f00377039780e680e4e03970f3980b20881b455384a29167c9c8c4213029e84534221c61ea9f404727229e80de05c8a5042844e0c0606eea5a0155c89d1eb8ee10cd554a080288e74437810e010e60750475da3ad9151c060c2aaea1864186c05cc691f05d60177e855102be21ca57be61caa435215b20e14949082290fff2aa921df01ee40f8607c523e3874063dda0b988cbb47ff954b5176e05dc05dd018440c240762078703fc994be8cab2a9c83f1d9ab08a0e07dd2db702bc685fe030614c48a86c1e62aa6415e34316229b814e60a7a1135234d839e239f91bbc0dea037e548387ff954951d36075803b221d9874061d6a9d1e1d6a080288e747ff952741ff4078903c501f500fd4d4ad4655915f5a9c08a8e1ddf953901e64a17519a7815711576d4f22a76a29d814d40a1610e4080750aa4055108dd8206d1be686fa4262211041bbc06f0037f037fc0e08070806f58393812ee88374227022e8163c08fe4bbcbce683852385d1bbc06f206fb548390d9087202376262e0b98bbc346ef01c281316d0cb13150fff028495158a4da1fba1ffe07e44507136b9a902059410d915351a8ac0fff07992285aa6643ffca8ac0f3250cb0cd3c1316898a6a6594ef87b5c173112dc04b62a61a2efd125e092e025425028473a173128361cf844b701bb91bcc8bbf46ef0379c17b605ee025401be01be60e5b072d0229d0b04088b44878242c59343ffc1ff6d4a007992286c9b7a85a81e14919c59a0a2e641099ab500cbcd2c450b504d898ce305cc6a4513a08a92e549545df4dba82e62177a52d552488aae3a031f7f078e43c1351c973460a1b060b923a50b503bfe19565485424c03bec1e2f39d20add5202117d3d2a0ddc0dff3a1d057e9cdf540d2a22951c89b9ad47742b002838a8b2079a7407547403cd13a3c3ca41424a8d75166080285cc449b812701274093b078d525b87ff92cc4a8ac545f29383478115fc85fe06c3a34380d0c12d964af0fd747efa87201f7c85a602a8334caa26a3f2d9b5cca862a1ba78e91b548daf4687034681a54068c9169544b1d01cb118200a1731126e049c049d024ee92dc10050b98854102a102ef81f5c0bb6079321424a85a85fe2a1aa15809b5cd312096cb36983e634b081e9ed2bd04df03ced967c12d946b5542603e628d7514f405360539029d91124239d197685602588b36b949fe8e3f4390a37780de40dff0745837d81cf616bd08078229918b4889b0625023f90cdc88ff066f0834e4894100511ce85cc465da12f0a67c53e442a002a181f5c0f9a47cba183049fe8e3f439021c851bbc06f00379037fc1d16072e06fb039ec2d7a100f0453a229918b48c5b444d8312811fc866e44878242c19cc2c9a080285cc420c143182e6232eda6d021e065ed086c84304063206330319c0c680baf02ed019901f968fd74507131590b280fbe430614dbc951453b069e534efa944410051316911c44a594ee44a168df346ef01bb8103684b607b721920682233694b0d87ed9926429e8125e092e0b5ea316d4a048dff42670113296741e91a75053a4453d05af518b68dff46ef27f3853b852101eb684dea6db040144c5a4471a73c84182975d389825634e400ab88aba458f85dcd14e60a37062dae6511874889b073ba5878453471b50ddc8dde06f989fcc114c8af318af04014473a1700101e054a020c01068114e8df3437d237780de006fe0384038bc0e5c0e66073b825dd164c8c3a05b72316d08f40a6e046b050283833299870754a210a400648028b0d0451024100511ce85cc465d232ed126e049c049d03c680f00a4190507131591de68eff4306013110e148e1746ef01bc81bfe0e8b06fb039ec2d7a100f0453a229918b4889b0625023f90cdc8442066f03bc909bc33e7028b058282f148812080285cc42b014cd110340937024e03c68a57252640989040142e634c88a650854002a082a181f5c0f9a47cda3e5d0c19325e9d788fd747efb2f681f7c860c238b05cc465da1650a5988bbb03190319c0bb40664066703f5d43904bda227e14ae4a60c3efa0d0c86894346234380d140d1a0371037381b5f2b1614dc0a73053ba31e8200a2a380c18055c42a90206d088252d3100ea37cd0df48df746ef01bc01bce06fe06ff81c100e10071a072701cb81c7452e904c5a252ca5bc9484453716c58473a29dc14d40a16062d2235c0aec0af3057902b5d092853c611ce898a44c5a71b412eed2ac45b5023f9147c0526118f0a7b853d05af518b48dff4579837781be61146080285cc50f0215000a820f9743060157146ba8a7a5da906260227113e92dd0524940b7061c04438861044a05c9a11ce870a470ba37780de40dff06fb05af5134486080c588a6e0539829de94941005152e041a164d3c5b0b9907344737237781bd40df3037a3c658200a17311ffe081a049b8127012760f0b03c401e291e34525b43bd34a44130c94c40a030a7a463d040142e622068126e049c049d024eca4b68a160ef5079a450b0f6e85cba3ffc1756953b0c030b97465d32b0d18de0bc602f08322c0b148b2b02e421b491b4c8d0e03440372c0dd40cc6428c8672a92cb479c0bfd49ae0aa005a6156f4e8f0793b480c922692d9053b029dd92fc10050b988937024e024e812760e9e292da183077fd29083bc54718262410050b98d248429f015000a820efb03dd03e781f3e524d273787cc87cba15711c7ed1c40e43225c201f04014473b48dd10de0438047d811f8a286a70750741d71839a239ad1bbc06f2039e03a38201e72f211ce8cbb690aa28981454076e077b83dcc0f82517742b0148a8a2141e46a4060f7768f584b640f7c97520f1d0cda41efe91c5439021bc00e22500003ce2c591137e202351a80343831c8bac611ce8cbb529f22d5816ae0ee603c201f38a3ce0f2e6588b3c550ac051eb07e7a2a38a3f692d9434321a250d188d0e0345034680da406e2a3c717520f1d0cda41fb491c542d301c810de00e4e03970b958289287a04635026fc9d5a32be5f3c4b201747d1e686d39f51825e4fd5896c956782b0139fa737c37381b5e1e3a9d5d4a724537029cc14ee0a7a0807a5ab81d1c87484379037a80de20e063a1d0d2a035801b8808e089df427c065686bb81b081b764dcb054f8d0bd0b742b9a0e1494905db30dde037903a2c1cf68d6e19748fff28daa18b80cc20662076583b380ff407fc44e5510a87ff946250984519c68c583ffca3500ffa076503fc88afa91ac4800b34f830603ad8a3468eab03e4519ea8cfa3af80ec407665d370fbe07db089aa8855450ca2ee518c28cb3452d0c18ccce2324519103ee145f0a321453a0c19454e080088e64405011e28b443ffc1f14860c1eed0fff289e9450ca2ee518147c523e38139545ca169611921e12945c51fe60fff078b83fa81ff4ce571f970a1e077b83dcc0f820f87a1eb0b4b28b7a21987bb4100111cc919228b3a202808f0076127378eb7a8a7246b10ddc86f1437a237780de40dea039e03a381cdc515368ab218381e1c07f1272b8fc7a88522d582022419a1ffe078907f381fe09cd81f921f6c0fba27eac57d85a383e581f6c075a07bb01f701dfc4dae1f65074e03ab03ac81d7e0ec6287a075ca8932239d19768fff050f02898144e0514051503aac1d5c0ef707b981f041f0e07c407c5a1f2011ec047c0333019a4139543de1ffe511e421a03af80ec4076443b30272a75e515a91394510d288a9444516ac0ebf07f513b8c7db41d580f800f8e27718f76a887a219875b421981f7d442a1d8e4cdf08d60fba8473a32ed9faa8a2605138145014540ef707b983e1c1f1e08f6023e019980cd24e8b465581a08a1ead0f344330f7787bd22d2e737cbdec195650b843772377d0de88dde0378037a81bf40706038501c581c7e0730039e039fc1bfc071803a1039b843400f77686501731a19a8a8f02a402efda19c4f84453b8262d131484ac45fb0187062bc14327f1417002eec157217f44f9a0b988b060547135b80ab88f7f454d8154879dc88d6034501b1815fe4f1307afa28580a048bf7194f05cc47bba1830a0f48504053b029dc0a180a1607afb42391bbc0734285281ef9151c50934390a1bc976dc10015d1e4f21022d031c88b10d038423821044082027cf046581e7123f2051602c6213c57bd2365a238a504c47bfa22c859d104561be607060385038fc0e780c5b4b8793e71081c0548281c015710f7c8a9b08e283dfd79dccf13434501b1857fc10050b98850a28192203c081c0548282ca1cd11cd48dde037801c281c7e0dfe038c01d081314855c45fd02a6ca07007be48e283dfd11ac0ca71e77214080d140f5f436302bfe789c1005a07007be682621c851c8ccc3e4379037a814f40df6070d086ac4c5c1001172e85cc42ae2471415360f7f5e7721a280d1206c606cd01b58101c8aff046501669191c0bab42f0124682002ba785d1e045a22c42b600407410051036cfff280a21c290e188e1a46ef0379c1bd406f6039a01cc81c8c055202ae22a380b9887be57478116808e08461280aa2a3c177e896f02aa0113042b45df82ae417311316898a57ec940151bbc073405dfa186439f887214379039ec18b68a7a9fbd07060388038fc39f804ac430e171fa6a293fd45d669c6d039a215711bbc0dfa038b039fe7f1417310e148e164386237780de00de7039a037ec1c5c0e6f03a001cc89fc4055c4bbf21550177e8619647d0a8f054701904117e13d2080285cc44c5a26295fb2084e05dfa22994a2a73f211ce8cbb50f022d5c0b580b5a05ad81e100f9c07f207f5823e89b1c8cab034113c5029a205cc428503edd9e2acf70453b029dc0a180a1603da221989f084f9527d5a1c991c9c8dde037801cd00e400e7a02ae2316918b685fa21250ad6456ba18700c323c6c0200a17310882081b67cd82efd0e688dde06f981c185ef0229a12de05540262215710958a6ee0e410cba454382a381f9eae8f2790831c808b4047044658231823f210eb42c6219780d908d0e22ab040142e621bb90de8980546ef037a80c380619038301c281c7e073c073702efd18b48bf602fd01311435415721f6e88660200b3d249eb04f60040daf3950e4c8e4e46ef01bc00e520734070b01c808e841005101e055202ae21c819e3e86f0030ca25d8200a1731151e0548040da154808980af74394a1ca91bbc06f00385039a9e3241908593417310b8006ee46efa1bd11bbc06f006f501c281c7e07260398037f81cbe0e6e04c5a26299e5a0bbf57ec825b80bf80bfa023501571157485a1054705aa82e6218640bdc2b5a188e2bda08028706039302b5915ae861c030c810602564362d79061b1a080285cc471fa39191bbc0dea037701cd01c343c6410374e570fc50cab5ef33cee446581a281b34450a080285cc42e0072f10e788e7a473da72e91bbc06f003790386c1c4c0729039a01ce01d160e9606fd8381c1c1c071103a001d280e6205aa42a8049640ab8854805478206d177e8c8604b78311c5e0884c44b7e82cdc095884c8057b22b3c269446b12af87ace9b2410020800881f828908e645cba16e09ce6afed674f02d7c32620bab42f08838523f40a560479b0be10890fe2a18e40516032b219213c5445b05d9c900f599d03a2d1d1c8dde037901c180e140e6b04c5a2629240ebafe5d3628184537029cc14ee0a7a0807a5ab81d1c87484379037a80de20e0642d948ea195f06e246e32371d1a1c0688034501a601b3e0dcb0367035bc1b4e39a05a894e9c432411f985cba17c274ac2e5d1974cac3463782f180c8c10730b150b9742f8817c80cac863621f90c6f96832fd8599f4a7084e58e80c3ee5155c3e541d601dbe0efb07b901f5a6d75155c77743ffe6e25155c7d7c3ffc0930078962ab8f1b87ff812600e9c0ef7077d81e101e1c0789478b8272c74063bfa19748caf4657218d97e4d39b11d36076a9ca90fff272b81d901dd44dd30aff056ac5afc335926ad2571195723cee59a881b491b4c868a068701a201b340db69c9b4e53421a03a689ba738f69bc484bc04e51381c9c8c87669c7b0d26034c035e80d84069206bf81baa720539110ec538f69c8487589c7b4e3f475f4e3da712ce089e73a3aac2bfc15ab16bf0cd649ab495c4655c8f3b90da48da64345034380d100d9a06db034980d300d7a036101a481afe06ea27128142a70442d780a141dc966e43385d0b702fed431b12ac9491c0a56028d102487f150be2080088e6455f1036c809c080e441f020ec08e084580479a21e816e60ac7458585989a1432ce82002239908a808aa022b01db81dbe0ee603ba01dd8080807704306014289bdc0772423821a590d140da708b602e5923580b5e12800771865d211c11a54869656bb034380d140d7706cb8372c1b4e4915860f4dcd66e9337549bb24dd343b703b7c1dcc077474090eab03ac03af80ec4e8120ecc07762563cd5a83cc03cb80f34079107933a04a5888f279a150b9785cba17c00be42b9e16bc4a7565338b969e738e9f83be03e298aae1f2608028fff040b9297076543ffc9b7287d462ab87d8a2beb29688aae4a5f26c683cd91fde07ca43c145571fdd45570ffd45571fed06829ab54dab442bcb34a27f92ccc7a5520441ffe0ffa076501f500fdc849626ca1362d0a7821334745a3a390e908dde0379037a81be606f107030954e4a341688169f2c46107c083a15cd0f0b03fa3155c7f7d155c13943cda8c1c8b068e5321334745a3a390e908dde0379037a81be606f107031d3187ff816881694494643f531ca542668e8b474721d211bbc06f206f5037cc0de20e0608d61d3182d312918200a17311ffe081a049b8127012740e9e077d01e200f148f1a020482ec81e0e878e5cd181de1143721d619560b4b07ff92c4099f20ffa03c503e2c0fa807f407f901fb98afab351269f32d51e12c10050ddc0738040da25bc5fdc38fd1c8c8dde06f501bb80e680e1a94e9049607ff815409a724b401e6508662699a16989a2e251d12a4af6f85cba3ffc0fd48b5e268b93459142c0f6b463901168964e4d21058babf6c23f28bab46c5a323cbcc41b210d9286ca468701a200d140dcb06e303758926a195a432ccd3e080285cc4d78134140ab8cd0805dfa86c81314898b44b7820d8103694f896af05cc42f7086c84c5c10051c7e87214723237780de40dea0377037fc1bec0e1a0b5e95e782e6232ed13964cba42ee02ee80cd80cda05d703f6d0a144cd6424b03ee90aa04ce3267283ee90b4c4bda156f0fba44334cd9a66ea3ee924608ab3037724450af1c3ee90b4c4cd8430612d003cc4578d285c2aea0fd2849607dd21540997ecb5303cc221980802860c0af1b2da91cf48e7e46ef01bc01bd40dff038f01bf02d7a0a9a420c88a7a5a981e6110cc060c2530055c8200a173198ac854002a082a18177c07ba07cf83eb80814081602ec02ed81f368496995315f319754ca447cba18301e4c978396814c9c0793214249622cb5307cd21698992abf2299160f9a664c221987cbc3e5d0ab885a6071fa1c810e428dde037801bc81d16072e073d8403e564c239d19768b0607cba21980ab88e3f439021c851c8c8dde037801bc81bd40dff03840386c1d160e0e0388838b80e800df6038e039ec1c3416bd080782299114e8c5a462da521011360c4a0add0132011fc866e428f0242c5d304c5c428602858095809770989111c44c5a29ed12ee84ac44fd84f48200a1731962ecb55261c224dc0938040905d903c1d0ef0860c0433013111c2c8e1a4378037a80e3c0e4609042169815345d6a0a1871b60e428e464379037a81cf60e1a226508e7465db30090b580b5a05ad81fd811f4066807ed23cb929a20550024b0142810cc4c1642d3068b84aaea51d13fd238fd1c8c8dde06f501bf81cbc07411b37a3868167ccbb104ff911c8200a17311f9ecb6a45af037780ddc06fe0394839780e68074125c692de410368bbf65be2285808d406540b434bfd443301e680f2211885f3f040142e6232ed97b08cd702ed03f7d0f34a18210d901540092c050a030612f682410855c42d303f5d96d48b5e06ef01bb80e100e47039482afc971a081b441b0262d09888a77050b052104bbc38fd43601c86080288e7465db2cd1144e0a2a047b011f00cd20f7f43c8a12580a140550030612ea10b4c251d13fd268b84a8a0e3f4390239191bbc06f006f501bf81cbc073403a0837c81c344bb104c5a4859240e0a7a1732a53f853b029dc142c08a6462d21130188e057a02354a618200a17310f7c8b5e25b5237780ddc070807130391c0e52073410a202afc96f20bbf65c68206d152c04a825be21571142c0e4644bb837a81c3413120800841c022602bdd16de05c84369236992ade8d0e034401a181b1606c90407247e411670512152c04a80a65055c85cba2f7c188e0af645b7817210da48da6468701a201b160daa0364847e4958c2eae080285cc46f981c281c7e073c02ae32d7c1316883602f74b578200a173114ec0a770453a316d08320bd7071d838fdfc941424092d2d0216bc2f9e259004b642ace97d30695234ad1a1c068806c5836a80d9211f90f1d12b18195c8caf431b23dc99aaa4b650d0c86894346234380d140d1a0371037381b5e1e3a92334aca5f3f4646081bafd78200a1731126e049c049d024ec1df40f0b078d0125a521436a91b5c8d0e068b81b201b1c11f9162f0cba434d234dd0d140d1a24d2a953591dc86e82be30eff07df03edc092c4b1107bbae3b825e49498200a239d1ffe08170206021bc08700873047d811f81d8e0eca4767810200ebcb998075b283a0092c050a2570a16981d768b5e2577011451be686fc46ef037a80e680e8b073f040dc8334215c0ab405580ab78172116de0af74394a1ca91bbc06f0039e039a9efa52b7510ae08661a3f875082e6211451be686fa46fb21bf11bbc06f00379037a80e68071e0390839f8206e0abb462da4a4417ae2a6a79f440de68be950f18b7050995850c6f926d0cae59b78caf9a170b97a543043fe54442e5d0d9006d2037112ab02e441b5920252a6e1b9686e84687034680da40d37087f95c485cba32e90cac8caf42f88322de15c1959195e85f105958bfc45d5c239919748d3b06d3837381bac05c845b982dc811e68cc6445ba5a08473232e91b5486d6468701a280da406e206e70172116e60b720479a33190a340636252d8656838b3299871747d303c7523ee0d348d374345034680dac254d64d2a1ba19b7c2e5d19748c6f031b02ead198ca3dc061f8291d6c142d797f74cd3d759ccd3c938c7acc665275ca5f429816081ba1cd11cdc8dde06f5037cc0de8d88e2a20369e1bbc06f00377037fc0df474c60ca81682285c578e8aae3fde19768cf75ccd45570ed30b5f94b345571ffd040045cba35cc0d9006d203748bab50b908672459581629162e882705e501584545c1e3973464a4345a5016900f04c7811e0f398591d34a30467f81a0814b60a5f0298814c80f1c9437077fa3058946648e9450b91c0c3bd416a00f0492d95251499e4537029dc7346900f428481d190de00e27038c12810943e245d54a2015804924c9671de70b976508219100a02077a43230323c93f049fe24f422ead18d624814657a570896cd23d4934849a5434501a681b3c1f1c42bf126e593768d0e03712fc784df826f81de48ef351d82313d1bcc36a91b5e8d0e068d01a3025b2808e3c748bfe06d5236ad1b5e8d0e0344034681a5406e1034604b6466c20471464d2231a4e552769937486864344abe781a1c068a035b0366c0da4069a06e707c710afc7e9e93aa8d0e034308f7125b2920619748d46036901b880b9086780663237390d140689096caedf8473278e917fc0dab436b236bd0d10068a068d01b840d34068c064d223cd25b299aa0d0c12d968ff0cba4663216e80b90c9ac0f1d032b90dc48dca4687034680d0c0d2f934d0daa46d7a34381a340d2a034604b6512741b5a4784372d1b9c8d0e034501b880dad23be0adc0cba477fb256d0ac024700779a26f892d48cab060b125f491d28504050b8286892f0877a42900256c72a292d94687a1a25286e86880345028bc0a2c06ac035303738098c945e0b500b4f03c123c1d86df0a76142e077a5b02a148012b612d9442d0ac691a1e8a2f03440514d0d6808c613f5078e4284892494aca92d9434321a250d188d0e0345034680dc40dce06d7878ea48c41e0148ac495603c7214264a5432ac182c35ca07792e8b910ae44fc227f288710a6c0a72053b21fc922c878ea4a221a081dfe0fff248a0fbb87ff83eed1dfe075a03b803ddc1f7c0fb707dd03e5c1d6c491444e581426496415102c542e5d1974b35706478191817568cc642d8828bda18d249d0bfc1e3a529f2215cfdb5249114ee4923658f323c496ca1a190d12868c468701a281a3406e206e7036bc195eb357195d0fff247587648ae28b96a2ab8fbf896cb9b78473323f91a1c0d2a19b0a10b025b28d0f4344a34590d10068a068b81af00d98069a06c7023cd15fe08c7860f068606d504b65966457f84a5c95c4465721b4921eecdbe0da48da7468701a281b540dc70f1d0cae85cba1b585f1c95368aae1da2668832ba195648682465123911d3720469022840142e62206809300937024e024e812760e9e03b501df00efc0f0a078781e3008120bb2243a8261c092c0f0743bc23bfd910448c60f010cbb43852385d76fa1c3209780508245c9222c48e00ef344df122f489c01e0a160c48b3442b8b5b9ceb416e00afc2e8816bf0cd6425b2cb3a48320ef35cc201971196e8c6a03221228d91448a9b055d21c850de40e7b081611e7c7794b5b936dc239925b286864687a1a251a2c8d0e034401a281a2e06b0036601a681abc0d8e057f816693ec208cb0236023cd09cc0a2e13bf0cbb429b029c82d7aa1fc06ffa37780e780e8638bf487204c381de16b940ef244df8e8b910ae436f227f21e092d7a97642389059424099218c3c14385d0e1886f206f38dd5519768e7b0747031693938316e90228b4a02d201e0990263c1e092c0b4a077fa3058169e482404c381de10a10485444df826f81de48ef35ae52470a412a215c25b286864687a1a251a2cbc2d468701a200d140d17035b01b200da406a0034d037381b1c11b508fc920a40f00b5ca0779320e11d0c995c906508e6432e231a83eb808f3500dbc6d83a223a290de40de706fb039ec0e4408a75cc68c5b82b0015402410a6de7705157a73ad0cbb4385238591c2e870c46ef01bc00de40de7074581d001cf60e8a032e252ec190e8ce618b70b4e24080125a2abc10050b98881a024c024dc0938093a049d83a6c1d3c076a03be01df81e140f0f03c601258730a10c123d20272c130e077863d2b1ea00a0c0eff618e01e018f9e8a2b0539014d0147647bc63ee11c0c6c0a92d94343250dd1a1c052002908316d0dd20ef34a29a18508a7415174635065c84df03bcd68ec8c5b63a823778133c074846f981c401c6e0dea0703163d865db1f09137c0ef3462da3169186e0c4b033723a2d43f88dde0527b47ea3dd214d82d7aa1fc06ffa5521757c4fac6ea81dea11cec7ac1ca8b1c0c27d6077a465bae6a10a4c0a4e07432a16d1bbc0442421f0857081621bc80e42482218fc3433451b26bca3d10ef28385314f8386513fd137e0508028b024f811cc92d9442d01a190d128d164a1ba34380d140d17052d8316d0d22069c06a781ac00d6c069a0353037381abc061422ad2414d132e8480043da4b7c4c7423990a08053a0535029bc14360a1703bc21de91dfe8c1623b003bc90a2c44ff44df8215c25b286864344a50dd1a1c068a0290014841a9e069a0353053c028a688f344c7064103c051c0c6b4c8c3723a9226f81de6b47663a8237780e8cb47e4378022681c4e136a6c0a88578e9d0cbb6398066e865dad81525b286864344a34380d1406b606e711ced1bfe8e0646ef037a80e2007480268230dc8e6c19ba1976c72e239b019b929ac3a2e19748cee0663228bc26ba0ef35a3b2312d75a4239d19bc34734a29a2dacac8c3ffc8aae0764077501e241f4e07d42338a16900fdcc6fe4282014e814ec0a1b050b828681e648f6b47ddb1c0c8e1e0f46637891bf637dc1381410d13fd08dc12d9434321a251a1c068a06a781ac00d6c06a606e73d57852d8297c0a641437096cac66a35546e987ff91b387ddd1bd472008e8643a2237780de4e43e0ddc8dde06f9838fd7b7c48c10ddc86f446ef037a81d0c0e6e1cc4390087ff83eed1ffe05a403f731b4c246046cf07a331b3489fe0f325e148f089711c84de074323a291eb48dde06f381cd224ac1bd15e188dea07373988a35631919cc44215c08dc08de235624fd5731092d9439a239ad1cdc86864344a34591bbc06f206f5034380d140d1706f981c040de80d4f035801ad80d4c0dce06af046d470e00fff07a3226fe2ad4bba84e1cbdbe1ffe09bb0535814e8138c04e102720f0951e8cba2e442b8142025b285a4023701a190d128fbb43f7234380d140d4f035801ad80d4c0dce08da91a2022962eea1c4723a191bbc073432f30fff1cc42302c0c1207344735239ad0e6c8dde037801bc81bce0706038b03a180e1207180747038ac73b409ce1eab0a1387b5d18e88cdabc2544e3463d87ff919948afac6380799318f58c8c39886f730fff0282029d814d40a6f050d8285c14340f3247b5a5828236a396644df026fc1eb48f4647dda3ffc8c8c39882319a48c10ddc8dde07430e4000fdcc63b03f221139beec1cd11cd68e6e46ef01bc81bd40df3038081bd1c3843ffc84743d1a110ee02e10ae462e8c6d0c1a08d49c1887ff83eed8abc251d2318229d9beac452c5dd4ded61ffe09bb22f5a1a191a1e8689468701a200d14069c035b0361c1b3606d2036801a681b9c11b51e12a1420138c04e107a323d698c26b4f7496fbc6d96bf02e5973400a67428c127687ff81fa9169445ea44dd917b18bd686864687a1a25785a8d0e034401a280d3806b606c381b480d40069a06e7046d4784a88e647ff81420138c0f4642b702bf916bc405202e428140479c3ffe2aec4b65e12c3ffc8b1c8504053b0286c142e0f3247b5a11688b22c5b322c4255e873ac8d2a4695a1a591f7689bf04df034380d10068a214e83d191eb48d8b036481b100fdc91f922df248c10ddc86f446ef037a81c7e0e6e1cc40589516bc0b164543922c87ff91650207e86f2037881c845eb00abb43f222a1c16bc2c5a11cc9c0c442d01a190d128d1661b7834380d140d170348834a80d380d4f035801ad80d90069a0353037381b1c047048da847e4118c3d570479a16c069ec8b1642b1043e87ff8f3e873103eee5d1e3c2d0e06458887ff915d08af80f3249fa9161a2bec1168141c11ca77a4ae6406ef01bb81bfe1d3150d9037d93ec9125e1ffe3eee0a100fff07ddb15781ffe4575227007ee9773120887ff8215c8ada8fbb5cc4239b91bd463c61ffe4568079923ffc10cc3eee1ffe05080abd03eed2460c29d037721bc50de891090fdd3cfa73113c255d17027187a34f5580a2c093e2c39040142e62342c8980853e02a0015040eb00eb3076f83bec1ee407ba07cf03e7c0fa40fa603eb03eb80814081602ec02ed889f009cb8a670dde06f383a2c1d14babe1d0c8e8743a2237780de006f206ffae55a29703c99182e0a1b22790f97a280114290a080a76050b81ec51f2ec52342d102d3c0b511416156c87214379037d81cf60c5b430a114441e7689bf028b024f8745c8857096ca229d0d0c843a5aef0c370ba82d17c1f3685a416bf04b65a1ac3e5d770485a82280816881f348f9b5e168ba3e18dc2d3ddc1430587cbc26fdd17513f044b8887246aa892e44b1222f429b226687cba305889d20f26450d8272810cc24ff5dbba38fd0e428dde0379037fc2d7a40b20a1009cb226f0ee090b440b4f02d403e6d1f34c36f0abd429d850b81ec589a624ff455b2215c0b440b4f1cd52e6c8853a3e6e1c7e872146ef01bc81d160e7b062da316919768626062503d3d0cdc89be193ea1480186e12d94a5a8f3b82e6232ed895886110309019b019b40ec7225b230587dd4e66818ac873c473f237781bd406ee06ff81bf0469c74c611ce8cbb5ee7a305886a88b5605ab816b016b40b5b066d83af80ec00ee603c201f000f9c07f207f581fd811f512521316bc301315070c504309cb1b3b110dc8892c458172f9116c1fb4c29d07972219835440a0e065d23ffc2ade1d4b0ea1abab51a548d2b434b234380d10068a034c034fc1b2e0dcb036481ba80d884471057f22d7a0a1c2399197485b8169d017210fc485b005af904a93e8043960479a3319088c0ade059b211200c940f5643da2292c09690f4e169e1c8b0918441782820286c142e0a1a0abd03cb96d3ac29d04df03f691eac8b4f02a8052112228d9be1f9ebaf042d4066540a080a76050d828686cd03653079723f695adc369d44df826f80f4090441ead08e6442b9104888260f2e428404b650d0c8d0f4344a34380d10068a069501a800d34441907e7aebc14a3a0a76050b822996cd007b4422303f69119604704457c137a1b783f6924108550071fa3779cf94286dfaa42d3c0b500fda47e7b0dbc1e5c8a1b0d5111014785a2e8f050710e5a0a542838877807e24fa001e8187a4045a21cb011c187f48b8b877704004200a239919748fff0695234ad0d2c8d0e034401a280d300d3f06e5834e80d880da7057f216e00b9085b0209522d7c11e68446041d02b7c7f220cc64246020395b348f56420701928103687b4425b0292c5b1c447211cc8fff03432343d0d128d0e034401a281b0e06d2035001a681b9c0afe48da816e00b9085b02095223cd118e048c82a90b5e875f08e6452d846d50b880dcb4374234381a340d2a20ad034dc31c011c2874c8a5b052f814c8236a943706e5b0e5808b46c721974c38821cb0116808e08d2a4695a1a591a1c0688034501a601b9606c903750369e0a1c1001080288ca0465820390f68840e040da12d80aa4044c088e22bdd24141c2a11cc8cba434321a251a1c068a068f034a80d3806c8036901ba40d340dce02e422dcc16e425c54479a33190ce20458169f811c11194216e11cc8fff0284010b025b286864687a1a25785a8d0e034401a281a54069c06c381b200da406a0034d03738236a415e057f22d780b908b732092c13f82e6232ed8616862e03190319819ae0766076781dd81e2e0f8e07d583fa81fe60baf033210c64732c43170659232cd169e05a80282029d814360a1707efa3f5d0f348f6e446581168865e84704e6192d98b05046d473ac89bf04df01e911eb6c320065923a190e888dde037901bb8246040fe169e05a807efb0a747ebc271cb87c142025b2750e0b440cb2474323a1d0e888dde037801bc80ddc0dff073b837d81cf639966d493f6f218223a680edcbf5e172e859953110598a180a10d01d56bf5e85fc8ebf03e0afd7a17da28780eacbf5e85ea874e077bafd78473223cd118e8346845042f242d242658473a32e919768fff213330ad5144c0a2a07b983e1c1f1e0f7f56b710a74139607914433028382ade1d4b0ea1abab51a548d2b434b234380d10068a034c034fc1ab60dcb036481ba80d8842cd21340afe8473232e90b702d3a212223de97eeac12a45af816c04f9e3aec456f02b7c198c88f34296029782f26afc2432502c280b0804e63ec53e56215923b197ebcbf5d0b988eb203af2e6605adc429d03a82286c10cc3afc46f9a37d90df8a19b46ef01bc81bd40734070b839f8890c14202fda156f0ea58750d5d5a8d2a4695a1a591a1c0688034501a601a7e06a206d50372c1bb40692036481ba80d880400447322e5d19748fff213482bf90b7005c8609522d7c0b600ade056f8331911e6852416c1219245f84844804478192817568b0704072259c128c17a9571c887e865d22d788285091284c6075e07bfafd7a12f909751d8c0f875faf0ece07c7afd7a11c90959097809ca17ebaf7690b503aee141c425303a82fd784e58fae05adc04014473abf5d10e40ebb42d4108f114d40a1a1e3183a9d137cd8fa5adc05c843692369d1a1c068a034301a619a9c76500ea489bf739f0eae07b981ef9139605a81401266540a080a76050d8d94c0f22bec444df026fc0f4c90440f3908e6442b903dd82be8eae07b983e1c1f1e0f7f42d2107ac0f22850802160216825b286864687a1a2513960d0e034401a281a54069c06c381b200da40d27035001a681b9c11b520fc01ef90b502802528e829d8142e08a647afa1118119604704457823cd0a42511283e405c8608722d7882548ade464d0fff02dc02dcc0b821f3a057f304f880cc100109780a1b04e50fd510b5007be4507106e10b8805b805b982dc80b8241d44687034780d904160441d811b00b2c414410b704004473232e90d0c069806e5823cd198c845820e1a20ec8292880e4365220780d140d3b69ed0fff0238234ad0d2c8688034501b240dd406c4057f218e92e2d064c835c416046870372c236a05c846d3a1a280d2d052a080088e6441d8231c08d8419d468701a180d300dcb0407223cd236a081e02e42d3d92f16369a080088e6468f01a700da4085b42e422078236ab4f623c90400447322d7c16bc05b01fbab05f9107608cb0463811b0203288f3428b010400d30869a468701a280d6006ae2c390400465d23ffc82c08d0e034301a601a7e0d5b06cb8372c198cc12a441d02039103e04704695a1a590d10068a035881b1015fc8ade059b216610c940584027314c28695414aa09cafd782dc104390b908ade825504004369104490b90883a09513989820021a191a1e8d0e825308e645b98170411e6c149022c0470822d04708200220ec08d8059604072104458b4172116e425c5431d0cc68479b04d108b0056202382165858b4e6602d4e9c1e11e68b730290848e8473232e9236a412a02e422dcc16e408f3466321161a18503e447341a20822486a0041d39898200232e916e60b720f9d27cc51a4c8d27468701a200d380d0f037302039198c851a5a7f08cb08e1070a4a492e618200234781a543f8510b708e6496ca14200d0c8d0f4344a34380d10068a069501b480d98069a06e7046d40b9085b00479a231c08e08b0a0b3105b00b791fada07a23ac81ee6bf5e81e28ece07c7c037a001300e916940b5e04e5900ec5afc3359096c8f17d143640e407bfc0bb8473a32ed80f040db20501024881768a2705153ece82002239980aa2ead5754a1b491b4cc0b20345034380d100d9a034c0352c1a7406a803750263880a43f9d0479a203916e608c7041d020f841a28598452b8636108e08586491d253e43a82ebf11be686fc46ef037a80e680e7e3ab70400447321b491b4c8d0e034401a601af40d3a06bf82af880a4404e0479a203916e608c7041d4051820021a040a6211b546e5a34381afc06c8036901b70171ec0401069aff004074100111ccaea94ae221a280da48da64365034380d10069806a58355c1afe0dba026310100101c883a041d8107880f40470422c405482980295c4d541001197485b80ead2f7905ac02e880369236991a1c068806a581b081b2e0dbb06e5834e80d500d7f06dd01ba880b040400407220e8107c083b1fbc215d12584c05143103c2f8200301317f2301260a62ff4211e68b7380a3043c5f1b08e64479a2919068c1001103cfd56131c3f9f1fce880e82002239909bc3c14440f010f0101c88f34523154b820022e5d19748fff040f3f7d8763277fa005900d91d8c09cb4a7d401342d10bb910b48046e046f01d78747e89cb0ecb24b654a3a0a76050b81a191a1e8689445323d9d1a1c06880345011181a9e06b0035b01ab00d4c0dce08da8f55c1e7e84c60828840e03d54b5f825b209cb2006071a10b503cef1e550a1b78bf0eae07c383dfd0f7c85a404e5816a05afc1a6e500508e7465dafee1144c0a27051503ab81f0e08f607bfa3de9139627cf03ce216907fb807be42d402a38332a251d08e22a00918b68e3f4390229d814340dde03780229d0e580dfb0397011040ad40582045f059197478f0b425b20791450d828387fa03ece426f0f1b01316849e7f590400434001a0414b60a5f08daa372d0dcc8d0e034401b480d403fbf42e10834d41be84585b01040045c7a4839118e048e4238220e96a5cfe1113963fb205a50f0b47f5afec21d8c2fa11f8d12d903a80bf603ca4f1750f04baa57f4abab60a40b52a1a1c0688034c034e9d7cc1a280da886ae0359034681ae4f1a60800883a7ef10400447322078103e041017c6823cd118e04704298014b84cb42a682ae4100111cc883a02240203911e6881e5f1b0400441d01125101c88c7040f847084e58fdfd0b503e1503ae253e875d8be843f04207c08220acb458d2179088dc1001172e883e79110eae03c8a3de90f388a1b0d512ebb8473a32ed0b280b4f1f6022878144c0a27028a028a81d560eae03b703bdc1ee607c107c383e3c0cd23ee8442b8fbc87e523f4603c8a2729faa41044563c173178721c8b1f752262d1d0e8e8a4a2c81bc01bce0e0e03910ec890bdc2aee7e78079c44e3848211c7e872246ef0379c0e680e8a38ef09cb0e4589fe00f7c92d945a501a190d128d16468701a281a2e0d2a035801ad81b9c0d5e08da824f9e34c14100a740a76050d8285c0f228f5f42160216825b286864687a1a251a2c8d0e034401a281a2e0d2a06a781ac00d6c06c8035601a981b9c0d8e08da847e47e0c079c5e36af55d0a4208af203327cf07bd2fbec0f7c8b4a05af0116808e08b174463018e8a29c9474332a365304532316920880446061d8416c3d3426ec7dde3ecf0f230a1b1f6c8f0e439163c441de925248e3bcfb4c0f228a1b04e50fb847db23c220f393ed903ce213780f4c88661de92f0e43916f16610cc3bd25e1c8722c1bbc07342eb904bc02840fb35137609be1e3187a69e78a271c7d881c8b091809f9c0f7c8b4a1e0ab9d6850b828681ebebe5a72a33def425e0272c7d72874e5f3f0db357288db69f5ba3ac97ebc100111ccbe144282029d814d40a6f050b828687d4084540455022ac1d340eda5eec8bd5d11be8d2a46870359c25ac3e420ed93dd91f240f95c7d248ebf03f0a7b503d662f584200a154066a4882e0547af419f3e2f9bc7d0caf491f398100511ceafa14437810e010e40ec67cc30fca07e301d707d00369d42e326f384df026fc0f52be421e7d3e6d1f378f9d41f940fc603f022d297484bd247ce48ece5f432fd847630ba4075dc10d05f423ade7cb03e6a57c60eb78200a239d73fe886f021c021c81d8c075c57a4858283f6c1b330b3a89f3c236a2f5b6a1d0a5b052fac6697c60fca9f2aa3b397ebcf92c7c9a3e414200a239d73fe886f021c16a8875f8e7fc7e742c187c828ebf5f3f07561787226f8137e0f4b479ba948ce5ec52597c7c84345faf3e3c075dafd785cba3ffc16bc3e2b476302e6c0ba00b4a022d011c91a5c8d1706db818005d2e95600c0292309f0ba2d2808b4156f0abd011c90b908d2a4695a34380d100d8b069d01b2423f20b17458b218e80ac434f62b930b4a0abd2e688f6a11c48200a239d5dcc1edf1378210d008700873074d01d581d7e0ec6076701d717ba21c9d0f1a815401d76af42028402d782ade157a02e422dbc15ee87294395237780de0073c03a3106686ef01bc00e78074622c73de81eef03b581e66079203cb3de7868d0d669eef0eef83c803cbc7bbef7720d9086c9468701a201b4cbac61d3e8a1b04e53aa69eec0be7d74821d4210ae525a1376053a04e3827285dcc0f1e5e112215c904455e9a45cf2a879e085a204e581dc07a968504053b029a814de0a1b050d03ecd0fbc0f9603ad03c9d1f6e0fbe07bb83ad81dfc07dc07bb03ed87ab43db244df8f6bc3cf4dba914b60a5f65ff211102e62cb547af03d91129f26cb10e788e7a473f237780de00dea070d81cb01bf60e0e038881bf00b04327c02640a004280698f0422101868117c121342f704d086038303850b886580fdf81cd11cd6873646ef01bc81bce0df306fd01c401c760e5b0380838781cb4327c0e98a16080990280102a614659e6f8100511ce8cbb596a894f94a461b2c529d81cf11cf48e7e46ef01bc01bd40704070d83a580e2206fc142e8c9f00cdc84c8174c04b51500208fe5a368870440dc215c1eee0fb77a9909bf065d2145878da893e09ae813c50a44098e06632337cf994f3ed29f43ddc1f7c0fb71ea183ad81e4e8c1714010fb3825e03ad81f6687de07cb03bf80fb80f7607db01d680b48050803ed2f4d07a5ab3621d168e8e46ef01bc81d0c0e6b142e388e846d84b650d0c8d0f4344a34380d10068a06a301ad80d680dce08da8a00950b8bd150735a1e790de409bf038083a3852f68a3f78db05fe142e21cd11cd48e6b46ef01bc00de40e37074301d241d2e0701074705af4506e07a844df0a5ed147e28530a1ba1ec912b612d64274897f942e21cd11cd68e6e46ef01bc81bd40df3038081bd0e98ce8b83ce4f391e7643aed0f043739e2d43ad90f043ddc1f7c0eb607db83c9d13948782152e044115af04bc03ee03dd81f6e0efe798f0cbb46038303850b89fbf039a239a91cd68dde037801bc81be60706038803a5c0e020e1e0e98ac9f050ba04c803372a004186e50be1eee0eb603ad01dc01f2c0fbe07db01f7813963cb31e5d2215c0a10f2d64a7c8c07142e27efc3f9a1cd27358a207658f0dff4380a38191bbc06f206f501cf01cd6074852f90fbe1e37217f8182e285c439a239ad1cdc8dde0379037a81be60726039e01c041d1c06f407bb01f781f6e077003ad01f7078fe89bb07bb846511d6c09bf04df01e790f5096bd10a1bc84841d815d1166c8be72b99331764f90d0e034501b480d347d461e4e8b4a07db0f1d10a08053a07cb03ddc1d6c0efe14b3325c87cb03ddc1d6c0efe04e58a599cd64272de2bc1419012c17310e14aede1c2f05160507011685b02299e3fb610065fb22efe089cbb4608008472574e047183c881d4129f49c1d44361d72251885ea236abaa61bbc073450430fb605a501f781f2c0f77075b03edc1dfc07dc07bb01d680ee021e00793a14205180157a6c23097744270af7874323a1d0e888dde037801bc80e680e0e073d874044e06316e0e148e174386237780de40de7039a039ec1d147d6650361732198c851a5a7d06894f902e9e86632b4f85d5c3ffc27ea0f3643060ffb87ff8272c09c83cca1ffe3c1203c701f601fde0769079b23fed0f940ff707ff018301394d2020a62e63225a4907227cb0fff09fa8eee01ff40eca03c503e2c0fa807f407f903cc914363bf4467f814f042668e8b4747237780de4070a0378839ac23583bf842d13bda87ff86aa40fd48b4a77b504e407ff8efb50b442f0c05a5070603f54ef9d0d020a5b052f814c43860712a1ffe3be303f722d3dde3c3ffc10cc1af010d90ef69235207ea45073b9e8547ae9a87ff8262d1314a8210e7c03dad141c2d431eb504014385038fc387e898b44c522aed15748e6e441b010a88ab4bb980aa00aba488611ac8377037fc5f44ae625d670e3f4390a37780de406ee06ff837d97d1410050b988d0b1dc8a24dc09380efa078581e201e340bb203bc2272814360987470b2385d0e1886f003790379c1cee0e7b07450316d5db2ee762adeeba219768780461d233980cb885a205a7816a01e0e878245070b5b9d8c410050b98bb4143dd03e7c1f4c0fae0205020580bb00bb60793227281436086676ef0cbb455b238fd0e42872246ef01bc81bce0e8b073d83a28e2fc93fd1c7e87204390a1c891c8c8dde037801bc81bce0dea037f01c201c5e07410745837ec1c1c0e2e038e039ec1d140e1a062d24471131684ac465daed3c0cdc867c033f05041196e8cb345a7813c813cc05024a3e08d68473a32ed198e051c063d887690cb88b4f02d4032a909fc09fe10f6a743c53dc17311976bb0f430881848184c0ec705d701e610c5489ca050d81cf11cf48e7b46ef01bc00de406ee0394838381c9c0e170390846b02238898b5d8b03f1d76448a0e763d0401455d22aed38da86aa0b440b4f02d40e6c81fb687e94ea5855bdcd2c100523ecbb014557015201036884e0af905cc465daebf50c640c66066b0335c1d9e0baf033201e6913940a1b1b57a1da855d22aed38da054809590a0e75f108664e0f0df30380a41c97c688f39d7621d801e5c89ca050d8ebc11694157a75df2ed21f9f17b00ab78eba1d3cce97475463aa51d5c2fd7820022399172e8cba47ff8752c5d5a9d350ea1ae6941a548d2b434b234380d10068a034c034fc1b2e0daa06e581b601ade06c4057f216e00b908b5f02d80331911e688c7100d87eb514ce9547056f82b78101c979342cc219240b080b0705d5a25282e1c84ca2f5304014473a21bc0870075044e50286c754c8b4f02d401d791d769d4b0ab78e6940eb8a21b0433045184331c6882d101691d2243ab80f2289ca050d823991ffe08660d510e98075268b4f02d403dfd0f7c9d4b0ab7ba8b847323ffc4ff007be4bd8055bc74f29d4b1756ae6943a868d2a434b234380d140698069f8372c1ade06c4057f216e00b9085b00479a806d012c100111cc85160b05011684408a9324239234a91a568d0e034401a601a7e0d3a035d0806c5d0288f3573a231d85f7aaf8d4209015f8545c1688169427cc0f7d0cbb452d8297c236a943706e5a1ba11a1c0d1a0695034dc659c3a3942d102d2874888eae033301e451efe87be44e502198143627fc34d73a3f43a82e66010cc0a1b38d126f044e5829d814360f2b5cff956d9cd90e6312af4053a04e503ca90f2207500795a452c5dd4e7361ffe04bc1d152e7547c5c3ffc741c853c1cd18e8501ff40eca03ea01fd01fe40ffb5099a3eed1d168e8e43a4237780de40dea06f981bc41c0c954e1a1607d807f781da41fee0ffe6c730fff1d0101e380fb00fef03b483fed1fee0ffe07dfa272c5fa6be7e73ea8504050d39f782e62d94c332a34525b228316d18b4861872d105161ce8396687ff8e7bd73aa1fd21cbc366f4328928a87ff8e6d8739eb9d507fd03b280f1407d407f901420169405a407dda1fa90fdcb9d942ff064250d140dce08dab9d6863f39d488a58bba87230e23a09d0e59a0a10e74e737c196a09d005161bab224f9cbd414204de6dd4a0b98b88e4743237781c8e0729039a0e6fc177e8aa6055b22a38157e0c476dab05495f910cbb432881938139e066e428e0a73d0f6c3bfdcd64168809d005081cb3255e85adc39ae181f8fb385a7816a03f343e5c1396c8f20b500f9a5faf0a7b4280a530c71bc2d78614c17221ffe078a4685878e8473232e93e8c1f1c02e5219e8fbac3ffc13963fca1ffe09cb1d950fff04e58ffa8473a23f91bfe8dde037c037cc1116229e0ad22aee0d020a5b052faee28233048e82e62302c0c122efe182c3bfe0e888e8a43790379c1bec0e7b03910229918b48af315750a5b08daa4ff01b968dce46e7a5a1c09828d0e03450345c2f7c8d4f035801ab81a9c15264e1b04e685dfa327da1f42e5d19748fff1ca8a18b818be0ece03c603e3c0fac0feb03fd01ff172ae2fd70fbd05fe03ef230580ffc8b4b0b0d8cae87ff8d1fc6eac0ffa076501e281f1607d403fa03fc81ff68fbb5c2fa1688169405a403f521fb9080285cc5c460e49114ee21334745a1d191d1c8dde037801bc81c7e0e86072f81bc41cd6197942a80bf210a92054a05dfa206d193e042419988cb687ff8e4541e8c8516049f0d5701ed68a170a0c8452c5dd42eaf4743237780e68e08e721a8e8643a2237780de406ee06ff837d9c3843ffc711c853a053b029a8142e0f6b5c8121bc50de40e8e71b905501c52b8c78200ad94c71f4123012958411529fc17310ddc8ddf46ef01bc01be60dfa071f8396c1bfc0e5f17b7a2178086238e505dfa18f80a920cb2455b22ceca32c239d154c0c9f055b232c90b1c0b3f42cf2124423541731197685501c63a1bb91bbe86f446ef01bc01bd40e3f072f839b85f90854905dfa327c19648c7a02c70ccc03374e2e91a8c8d47468701a200d0c0daa068d848c06ca637fe529fa10e97b741731552eb8b51b2984331bff432ed17be0c9f0bdf232c909440c7a04bf219b912b40c4e05bd0425119fc8e724379074c8200a17311d1687464747237780de006f2071f8397c0de20e6b0cbca15405f90882e02a48206d177e8424064f82cfd0b1c32ca21ac95035d5f05cc47ff817f81816060905dfa1cd11cd48e6b439b239b91bbc06f003790379c1bd40df3074301c600e020e8e071581bd0426609ce1c332e1b81e8c89c60918347087ff81458127c355c07b5a50a5142e065140490fff154b813011ed6895a050b8a14d378c1001172e85cc47ff87ed82cea160a1ba903d19707285fe060581824659604c1554b81301177e8f5a4251012841ed6895a073521cd917568a17052581bc01bce04b1038c038ac101c89ce0343214011a1cc8fe1ffe3822429e084cd1d168e8e43a4237780de40dea06f9838fc0de20e6b07030e0a05f441f921ffe2e341ade01fa90b50123032f30fff04e30df0114ec0a6a05378285c1ed6b7fb42b00221c702807ea42d4380b87ff8116808e486965747a1a280d880afe5bcd3778929fa48c1086206ee4378a37780de40df3038301c401c3c04524b97940397e42952d2abc38fe1ffe07e4571a0d0d56b78327d03f523d690b50044e1beaa48c10862085e03772377d0de28dde037801bc81be6072a072501149157e044212812df740fdc855044d3059416a1234a90d2c8d0e034501a601b4edf524a8acd0611cc92304218821780ddc8ddf46ef01bc01be60dfe07050114911ae0442128121224092888f345b7816c82e443ffc6f6607e4571a0d6f00fd485a808a58bba82460251d0e98a602092543ffc0ac037a542d402d3c0fd487ee422d0b38d08e48696434501b106f342bfa1ffe379903f52116808e486965747a1a280d880afe5bc0216e1bcac452c5dd40a8e09180abb8200223991974845a0ab78752c08e485c84695234ad16be05b0068701a20198c8698068d81a4811e685240aa3b75987ff81fb95dcc377a03f52dde1a45c452c24604716080088e6422d055bc08e48d2a4695a1a591a1c0688034501a180d300d3f06ad8362c1a360692035881ae80d920d6f08fc8a3d514ac0a2e0517823cd2b92154702e42203909422fb0405309cb6ea10e8a196f05014ace8cb78b3a86ccdae94239d1976b6ea4513028a81d5c0efa03dd01f100f90066903e52342c1eee8c161b8103de96e5407be45a505fb43f6c1b331ae901e712e1e861c039e239e91cf68dde037801bc80e680e0e038881c84693e13420b50280245470285c1ebe85cc5b8b217580c32063e062da1cf11cf68dde037901d040e42074417e4032a86594dc241efe85a41671a59d43666327d1ae901e990f389484430e05235997c17315f909502071fa31691bbc0c473d4d36fc0b050b8d06b7807be42d436f982d102d280f7ca802453b0285c1ebe85cc4cca8d94c18b68c5a4a420311c0f4c8bbf4a02818683ce417311976b6d142ee02ee80c220612033603b1c1fee8d0b07dd2305818ac873c473f237781bd406ee06ff81bf12a9c10050aa02fc84a53920882e6232ed6d3a8bbb02ef018c818cc0cd6076782ebc0cc80ffe468583ef9182c36b042d1016a0169e160a07eba3f7d08b42ce3423921a590d1406c41b5903f2d5c68d6f21ffe05602c4b0cb2474323a1d0e888dde037801bc80ddc0dff073b837d81cf60c5b4b5e848c03a1c08a64453ad1b461d4239d0b988cbb5b1f22d5c0b580b5a05ad81d801e160f9f07f7a342c1f6e8c161b3b059d43666160a1ae901e813e8007e2571a0d9ec6b780fcf53b2a665414ec0c5b462d2d94c0c3441be0b500b4f07e7a3f6969eab38e0b440b4a02d203f3d1fb4a802453b36688200a1bf80e520e5e057ba2cf9084c11aa0b989995062da31696ca63658471fa1c811bbc06f0072f01cb84ffe0bbf42fd0327c9454d935686ca7ff43772377872dc1cd11cdc8dde06f501bd0246068b20b988bbf5a1b217e8193e0ddf42cf21bc072fc3a2d1d1c8dde0379038fc0de20e6b686d3637468581e380fb0076907dfaccf9a40417316c20b622460b0303c0c08078e03ec01da4177e87344735a39b91bbc06f206f5037cc0e0206f408c41d3188c41d0e87cb83ad81dfe0fbf542e239ad0de40e8e1b08a16900fb4aa6d453b029a814de0a17157407b29963b23c8200a17316912b544440d024dc0938093a049d83a781dfeb5ba0fdb059d43666160a1ae903bc90adc35f642d402d3c0f048f075671ad3d5ae4c2e5d1976b5c50783ab38d6b940780523803bcd64fa32cb536da1de918d405e2050b82ead0cb894ae474321d1109d80dde0379088111bfe0e2f074581c701cf60a3f0b5e8140514f68c5a433e14f585cba1458127c168711022d5700982b4aa2f7d08875daf0fff022d011c969441a5a1ffe05941adfa15806ae834a60f0507805ada01e0916bc34f55cd105a205a5016900f048f075aba0154029483591465da91c01de69405029003bc958cc8a2b1ad2819b9186e171a18b708e74745a1d191d1e874846ef01bc01bce0dea0388038fc0e540e4b07030267d24108abf02210114044d223fa11ce877a49f58285c21820cb7462da52101d0c86140779a37781bfe0e2f0b0a228190a028c370234828fc1de488fe428b024f8400688ff068707fd41ab69bb66ad80ef24b87a39e9218286f0053781c44a18432ed0a2c093e1aae01de927d60a170860832dd18b68e86461b037781c5e0e8b1a34066e84732b199583e05210479a22bc6a90097e46a32351d0d488d4a468701a200d140d1706ad81ac41ade0d2e2a7304f604f9013b92a66237e080288e75a7a2103010de043804390d49d0b4405a417a121d793c6aa5fa053b029a80ea884525768837cd0df88ea746ef037a8280a07340745839f820681d4a3f6c16750d99858281d6cb50e571a0d45969ea0ebb42d409bf54bf40a6a03aa2bb4464fa3a9e59c62e685a1a81d7916bc075445a7897e875dc1d7129ba0b974e5e21cf11cf48dde037801cd01c1c349f176b81d490a2c093e0b440881112fc8bab451f8760d5da204d41d4f0fff2c4b0a2e3fc534991975040142e6232e96940854002a081508150c040a040b01760176c34d403e623e5d69ae160a12c003e692ade0b5e12dc217210c740b6f12cea3319169e0b721f3705a205a5095fc7cd415801f2e9750079da1458127c34bb42d102d280b480ab647cd23e6d1c7e87204390a37780de006f206fd81cb81cf61465462d231e972d42e5d3f6c16750d9985a20440896f14260a178861e88d4b4353234380d140d2a034486e8d3c5417884f14b0f4434506a6822d011c90d2cae8f434501b1057f4be7d990c1005172e85cc424f052b8690c2eae08b417b00ab782d7808e485c84695234380d3025d1431d033192b928b725f7b0b4a0ab7aea783c701f600ed2d2020bc00bbf44aba15440a9004160ab92f9f1f7f0b4b66ab08e7465da1c400e78099f462d211081896546a19768e260745a83d863d030dc29b0316e2d7a08a744532100511ce844002210419c40dc32ed21820c5a4625819f81de6850103bd21481633410050b98854002a082a181f2e8ab6471fa1c851bbc06f2172d039ec62d4665418b4b4451a2423a2d1d1c8dde0379038fc0de2d0da1976866e4327343e839a239b91bbc0dea06f9838fc0de8bdea28ee0cb2474323a291bbc0de7037701c8824604a4666b22d7e37470c7e050d065c86150672828d048487ffb42c832b2178865741888153e2b9e17d42a7e32aa32be2b88aea94369236990d140d0e03440347c0d8c0dcb069d01ba815fe0b97465d2ce5c3ee08c8b064703319175685b1051791fe847322e5d1ffe33da59ec819590c700c6e19e5a14b067d48d0e068f034a80d3806d206d98ce5c0c02a0d302f8017c80b90b3f40479a44fd0d328cf643440ddb82002231c166c847046cd2207c0d14085b4350820e824742e5d1b542e4c67030b97465d2cf2c67b48c8b0647033191b968dce468701a280dc406d643cd0cae4371237190dc88dca468701a201a2e0d1a06c5834e80d200d2f057f8ce5cfb841001172e8cba59d921a610d32869a469ba34380d10068a068d034781a54069c035e01b300d8c06e819cb82bfc198ca0d306458ce28597c100111cc8b97465d2ce48198c8dcb4373237391a1c06880345034781a54069c035e01b300d8c0aff19cb823cd41a608c70fb0a16610be2083e153d04004457811c12cb6083b10b7040045cba322c16e433894687035dc6702883e66e104004473234a80d38337f440f8596c2de411c21b160aff20f504004473234781a5406b6036901b8810b685c8432b220ec0b6404704479a2768a98417c854f42e5d19748c8b06470331918d62eae62a88daa436b236bd1a1c068a068d034a99adcc95d3c7486d646d7a1a281a34069a034632ce86952b67c34b42e5d43e432ea3f6ccb325ef84a4e0d2ccb3a29ba2ada1ffe050a1ff705cc4303018285dfc2a38156e8e3f4390a37780de40dff06fb1d0e865d22e592258172a3458a51d06ef25468607818a00c5206042f3b100f4745a3a391bbc06f20385039ace80c3ffc16963fee0b1c2cfe16f4167a08028e0e03888134909a0841812af0dff4380a38191bbc06f206f501cf01cd6603a1f2e0fbe07db8cc6d14f40a76663133134535029b86628cb5a19768626029421278655b2e9996d83efd1a1632fd452d8297c236a943706e5a1ba11a1c0d1a0695034dc659c07da597f8881d169432371f670a17163307b29974a29bc658e8a1702d201ec90fb4b2f4157432cd83a323a3d65aa06f006f381e791c4e0e1f0a028263c42881ea2647885a205a5016901f6687da566c23a2d1d1c8dde037903a181cd6285c21ad0cab03410cb5914ee159e658f159e64790e8b4747237780de4073c07358a170d96416916b14ae1d69e478e992bc2e5d098284c0425120e3853b029a814de1fb619380c9e864bca53b08b6078e81f7e8a1703d9259d465129cbc439e239e91cf68dde037801bc81c360e26039a03a2c1d2c0711072701c645a52b290430e0c9f9080084014473a189842b409ba44ad025f9093c04a104d322228088808fe440da122408380428040727fb919bc514e0f3c898f049f050145c7287a844ad294487d92bfd53658873c473f237781bd40e8b037e0b4a564f807a842902b3d831301139939426f8137e07a843cf21898089c209b139d084990884114a0bfc325e44df026fc0f50879e43130113864ae0fbf542e2301c0e688dde06f985b510880114a64b2325c192b8fbf850b81ec92ceaaa5e137e209b0f3d0b97465d2586c3f6c0cae4657a18e018dc0bab46450582866342e5d0c902d424465819591a548638068702ead1b160d9702f902bfc8a1434a8bc7c1900129e2f7a43c00f2742840881c3f6cc8c61f7e8d0b153722d385004ae1a1d1d040158a1232ac3c74315418f6a29b814e60a7a06850403d2d5c0e8b43a323a391d1e874846ef01bc00de40de706f501c401c4e072a0378839ac1c3e0e4b0703015b83a62b1fd58f902afc6414844e0a7b04115074410050b9887a84264026f84710a80102f00206d177e9758042385cb907441e79131e09bf0c84a8de94288068a03d4265100d340da75f130401430e0221c2c48884741d131c543432343d0d128d0e034401a281a540d46036901b880da0069a06e7011c908e28caf46572802d08c2064404df026fc0f50879e45cba15b8089c062617e28892d634407b2464508465175696bd52992178062f694ee0adc316707d92c66d137c09bf03d421e79089c0626185dac56c08e2846118da05a590bc0c6760b988bf202fc058050d308699469ba34380d100d1a036901b880da006e817e281ec914962532421b08e64525884c90f6488ff33950b974b1b0bab9011a34385c308d2606a58355c1b9604c902630c5bd62c605cc4239211c55a5e07b258bd01ea11496044e0313084652d7a8dff4380237780de0073c0713818b1137485e804b916968473232e94710a56546358922c198c8cae4679033bc31b279de36588e7e46f501bf0617407a852b2a18e11c44158062c828170f3d09bf46f50d2e4697a5d891a2e0d1a06a5037285fe813021a548d2f4687034681b940caf56c98cae85cba32e943c80caf46572323819160bab4635833191b968dce4374234380d140d1a069501a256b1c239911ce8fbf46858c3dd0d0c86894b76a34380d140d2a06c381b480d3404724238a1184622e87344735239ad62168dde037801bc8137c09bf06f7037cc1c6e0e27038083a380f50879e4b5e8b361207e96850cbd0114911e6889a226d285c07ff815b815fcb10d03ed278d41f66a5bc05af05c88473265e8fdbc239911ce8e6a4735a1bc00de40e0a038083a382d7a2cd84cbd023cd11fe04821333a23f90b908a3f05b79f65986d0c3c07d941870b9042e5d178e1d83569c897e87ff815b8417e16bd104d81e79137e1fe942ff072f10e788dde07458b3615a528afe46c3a1b111a1c068a034c01a596b1415806180a85c439a239a91cd68e6e46ef01bc00de40dea06f7037cc1c6e0e27038083a380de816bd0e98ac0f9137c09bf03d421e792d0a5d96616689be04df81ea10f3ca73a129d81898089c16bd022928465088484ca602c857e129f294ec2d7a3083458302d782ade05c845b78c26c3658bfd611cc9d4345b9834a91a568d0e034401a601a7408f3422c2d318200a17310b80073c473da37780de40e3e072381ca40e680e8b039881d10157e2cd842ca016a421660cb7457b22be917ee084f0aad0b9742e6232ed1f66a8025725a2d380fb49b2c439e239e91cf6873e473f237780de006f206f3837a81c4c0734074581c440e880e3a037e0c0a960908d0e034c0362c1b2e2d62457f81a590d140da7182882ead17be05f102f902efd20f4859a431f0337811960cb356a2866e8200a2e5d0bc005e20c7829948082c082b0b1e87a886950b5085ac487b2530a01ea10c4c044e0525a10d85a707da82ff0a1710e688e6a4735a37780de006f2071b8389c0e020e8e0b5e8b36160548daa46d7a34381a34068c404730234343234381a8c2e4b4260ac0602604808d1a1c069816b1234b91a2e0d4a0260a1301603019050f3d0b974b3e187c96bf0b8e01f7e8f2746858c0190bfc285c4260a13011cd69f7443790b3a01d1c2a6e0fb52d294745a3a390e908dde0379037a80e780e6b07030316d18b496bd02e62311c177e861a1714079e85cba32bd5a6432ba172e854402f1058a8afe182f820022399172e8cba47ff83319191606564637818050a9c05f0059b215d12f26883f02450291c224c151018ec2c6a12de44721396bebe1396be7e13962fc647cb240dd0e688e6b4737237780de40dea06f981c040de8954e1916331a0b4c48b218dc195a5f3e3e5a195e8cae4323224b8463865e916e60d2a489305988473232e908e8045802d8011c90b90869642de219e80d140d6f05170a67854517a897d0a29b814e60a77053d0403d2d5c0e8e43a421bc81bd406f10703048c0e8747acc5eb475ce22d8994e172e8cba434321a250d188d0e0345034680dc40dce06d7878e8195e8cae4637818d90e8431bc5d5c1160ff1c2a380aa02ef1156d0cba4f91a95950afc2def468701a181b541e3a16f8231ac198c8a4731f305a25ee90b4b0f9512305edf0b4b1fdf040142e62206d2862868e169607ca07f78272c22e0525a21bcbd7e0800840145cba1731150e054902a502efd10368bdf020e02ead101c89460459082a8948a94841cd69aee114d09bf0ea509cb0f59923097a6040182002239908a808aa045583b5d1dac88df428b024f83ee634ae15748abb455391ed978f2bc810aa02f2342a402a3c1396bd0616943aee080288e742e6272f13dbe9496439e239e914d40a6f050d8285c14340dde037801c201c4c0734039c038380e220bbf44ab8311c2128884a025d25b584288887243792ee8455b214e8f6a4bc490b481d7a24e694994949a38fd0e4087214f6a237780de006f20535814e1775c272c3978916c09181cba875507c343c841bb90de286f448d4837780de40dea08832ee48200a239d0b98854805478118010368bbf462382fed0850084e02be22b3c159c0566033b012203fdc23fa1c7e87204390a37780de006f2039a1267871fa5248922c1540156c8e3f4a49126d85a5016903f3470c03ab273d20aa215f20a12b4e21bbc06f2039a039ec946c19207b741c295cbc385e0c3804d14b83970f871fab978390c16a14014189809b8958518b52ebb0f6a072f10e788e7a473da74ec1bbc06f0037901cd01c1c0e17088e2262d39f811bb0256215202ae45c3d0e788e7b46ef01bc80e680e172eb9111418b5098b4cb0898a834c0372cf8e432ed169c42b2172c85ca45af816c1069c1a681b4e7d1e172c85ca42dd2e9986d521b591a1c068a03690373940b41a2520247d5a11665bba42ea868212dc2efe16ec483a08844b52172e8ba60797a3da91eae97ed04df283a8f3c234a90d2c8d0e03450372c1b4e11b52e0d0698469ba34381a3406d20374046d42e5423991a548d2b468701a200d300d8b0364823cd0b007d7211ce8926048f85a184732116808e48d2a4695a34380d10069806c581b2411e6858020e90b964b769f6f867d0a7b820c088b87372b5c0d784945070bc1c2923c2385e0a62881e1bbc06f20745839ed10e432ed1cbc0e8b0a5a066e830e1774874583a580e94071c506f0d0e034501a601b960da73e3905f21757077007db01f700eb40fb247bb0b8e910ae0f77077f83e5c1d6c253e46038a1713f7e7f5e43c03c9e1dfcb8da137e25fa1a8cad9f0d490f961719879e82bf26ff877f83e5c1d6c0f7710f003c9d137e1fe942ff094ec2d7a0b97428b07ed8366622044b44024f8147e0bab4615826694df8043a0b6287a88379039ad42e456785b8e8fb242bf03bf81f2c0fbf43ad03dd80fbc07dc07db01dc00f3c8eff07cb83ad81eee06820285087801e4e89bf16f508df10d14069a03688369c5bde8d0e0343036a83c742df0425005d8808e48471500b18f98fc498f38695035180dc404725247a00b865d2215c25b2a53e43432343d0d12868c42ff034380d10068a068d01ad80da406e2037481b401b9c0daf06572b748198c8516329108e645cba32e90cbc05b1028c847f80b908a6745d5a246d6cb4b6541eec0fb243b8032e95b648661076581ff90d04050a0b8221b891b8e8dca468701a281a34069806d3834bcb6343bf81f2c0fbf43ad01f701f6c079e477f83e5c1d6c0f770341014282dda21e00793a26fc59e6a37c468701a280d300dcb06d39f23865d233190b745e4e43c03cda191c16f21eec075a5b230638063723dc87db01dc01f2cb636298a5a2a1dfc07de03ee03ec91dfe0f97075b03ddc43c00f2756bf12d982dd0cf68a9a8470841d847090f00794834321a251a1c068a036901a681b9c7c8e28e6266a1a548696468701a281b960da750250dea037a15df852d8297c0a62053208daa50dc1b9686e84687034681a540d370238ab3d4239410010d000a5b052f814c40a6411b54a1b8372d0dcc8d0e0344034a80da406a00e7b244fd118e12dc42382223c103e203a141608cb027d211c109d4299e193c1eca43ea299e0a2c87f6141608cb08e310b41d1d087729510c2a06398672825e0272d694c2d18ead413504c742e5d3c74151c52a6a32b9098085e641c5043c028c04848200278e8428004c1426022098aa2c32e959e00fbf4acf01a082dda2cf3468701a500d300daa06e5878e8319a2d0c4695a1a591a5e86880345034680d9c0d6f06d383728172c9f23065728c8c657c100108e28472567a8b40c101c8826167e28500a8e4100111cc84620210023cd0980848228f30400447321008104c08cf4a8e2245cfb8c100159d4239a404696c84bac9e3a86558b35c0f648a17166c21691671c65e8324223ce1a548696468701a280d307d3a0800a6f30b768b3751a1c0d2a3de3069806e5858050d2c868a3e9b2a6d0fb52cca03ed2169011960471469521a591a1c068a034c0372c1b4e11b53e8d04004473232e91976aa6e4535029bc586e2c66452f828b8145e051603cf2b2591a1c0686034c0372c1bb415c90479a3319118c0cee0337230dc594c8da7434501a580d4808df44590275c285a203a0b9285ca42d70168816940fb3463d019d90e9486f0073d03a1c18ac8cb2461d8191067b41001172e8d2a06a301ac00da42a9756430237d08c808c60a29820390942097e4a9797858200232e91976845a04590275c09d40fb344bf22d3812be080e4687a1a252dda9453434401a2811b406b406e7027dd198c8644067702ddc0cdc85c9463d030dc0b5c2a6219650400543024ff0286e2c514687034a80d6006b6161f2299d116411b5440721b9912be068804bf256710d6809d63beb040046b38372c236a22044533a35b91ade8688034501ac40d2c2c3e445902368101c895f04bf2275827d4100111be846404072128412fc89ef09dd08e6465d2295814b605220290814800f50aba6160f823cd115e2c22023925b210d2c8d0e03450372c1b4e1069198d05a205a50b0187d9c1001172e8698434ca1a691a1c06880345034a81a8c06b0035a01a240d5c2a974a9605ef92f0a8be602f881284101c8464046fa275827e4100111ce8cbb447f822bc11fcabef15eca1cd11cd48dde037801d241d2e153f15c5a19b91b968cde141c8343828a62bdd1f650400465d232ed0e788e7a46ef01bc01d2c074a0a9f819b919bc283906632514c1f648dcb4687034a80d3808df4b2d969185cba173119748cbb55dca34381b540dcb06632337816cc066e43270312c0b7c0c56467f218501d2c8dde0743032c92b2c0c6a05dfa19c917be0dd645d5a1a28094406b209e305cc465da34a81a8c06b006df0237d13e409ee04bf256712a4c09df449f02f7c18ee879e45dfa3378b88c100111cc8dff438021c051bbc06f0037903a181d2e0e6b15ae023cd115e2b8b46e5a37391a1c068a069501ac00d6c068903570237d2a72846436690cba465da331919bca17a57008dff4380a37780de4073c0735916384732239d567e8a560291014840a4007a84a4221cf11cf48e7b473f237780de006f206f501bb81c360e26039a03a580e220744037e0ad7011e688ff047f21005113408a642292abf01056098f29e905cc465d232ed0d30869a469ba34380d140d1a0695035180d600689035701ba03746aa974a96033190b440b4a0bdf233781f668bdf033722efd0c9c063e19652b3d158887a88473232e912b6140515422ac51170c05c61597025f91a8c93fc4687028b8145ea9e608008b974251012842f7c85f102f80ac69145c0a2f04eb813a42f329df5468701ad11a540688046fa343cb48c1001286e0a67440721ad908c85d6e4de626644517220482e62abdc552e9484439e239e91cfc8dde0378037a80ddc0e26039a03a580e2206fc157e81e7927fe968750d12708465daa17908028c37143214f784732239d1a8c967549fe23438170c0a2e028b01a6011e6879e4244823184e74ab0211cc88e742ff0a1710cb007344735239ad1bbc06f00379037cc0e920e0a03808aa100f50aa9746a321a911a949675468701a281a2e069806e58369c1a5c11b51556a2e185578283c143021e79145c08f342448231811fca0d14221011182294239911ce8cba465da14880a420cc64479a337811fe08af0337223f911be85be553d08e64473a32e95538852202908331911e68b66047f822bc0b9288fe446fa2dbc113404610929283c143021e79145c0a2f55250b974260a1301367084a2508f0cba465da35190d488d0e03450372c2b920da706632172519dc05ae0a40866e8473232e90a40095b0a028a18109808a2e0517835191a1c069806a58355c1ace0dcb0479a1318198c88c604d5a33bc4fd41420536e2983451f814d00a6c2a22142e0a9811bfe8dde039e1163833b2535c743c173122c6873c473d239ed0e7c8e7e46ef01bc00de40de706f501bb81c360e26072381ca40e70071106f781d101c7406fc0870a1688169c0fb34bf68a8bc0f3caa3f03d42a8ecc8941731149607b24c81aa8dc177e85e0049f17a885cba2f7c193e0c47055505ef917f68bc7249f2a2a42642136020a2968508a527cf055f874c553c0a801024f063c10bc05ea20e688e6a4735a1cd91bbc06f003790379c1bdc0df306fd01c180e200716071b838ec1cb6073c074301d241c140e3603950397c1d2e0701070f039281c5629fb42ff0303853d40fb345a70a14c0f64a83c14e6879e8473a32ed393a8c5b462d219f80cdc8c36067302afc1966865102ce02cdc15ee86260249052a82ff03038180e0b4a0bf68130553b6049e055f8a76111ce973d047f211082c7a5cc20982849e14e981e793206191203d92292c3d4418702f3a84d04b8e84c884f3a11784ab42d38506e285303d421ec912b604c046a3234381a960d57096da131813568446061d81149114c96fb502d85960099c59b611ce8cbb44df026fc0f50879e54c505af4533285340527814a011fc866e4221030dc5342873446ef01c4009a489b22df7285c08b1a9ce81cf484524378013600e224b525320285c08b1a1cf10e7c8dde06f383a581c74a25e0e688e6a46ef01bc01c6e0e97512f0dff4380a37780de4073c07358a1708334a5ed1bfe870146ef01bc80e780e6b142e116394a1a17f8180e285c439a239a90e6c8e6e46ef01bc01bce0dea06f9838dc0e120718074b838ac0de8049614af2215ce98c4b65169406894a1ba1a2814b6069a3ead295807d9a2d382d7a0a7b4515a8b085a5014202fda16bd0473a32ed14f68a2b14940a515146e0a36028e023f90f3c866e42448640c19dc64de511ca2520c4c26da51620fb3424b0a475524e1163439e21cf91bbc0de7074b038e8197696bd1413229ed189441d61974a92805cb2172916be1700490e83438241c86b622990a5b2aef073446ef038dc0e780c5b462d232ed2d7a0a7b4675905e865da1418517e85a2022d0a3003f6c17ed1379811c91a548d2b434b234380d10068a03430352c1aae0d5b0358835bc51da079e547ca1cd11bbc073c073f83a1818b68c37030d019b9190e064e196728e31474a1cf91bce887611cc8a674a960806c2f5088f34250816c090a424f80a2c17a8463b04f1862da316920680614082c89bf03d44100111ce8b97465da28ac14e40a674a9602ead2f509687025081e79098c080e481a228e8147604b1039e21cf911fc866e4260237781bce064e02df017c00e100e2a071783a581c74280e19fd08574a7d0cbb545a21cd11bbc0e37073f83a182966065c4643a19d10fb443850e8886f223ab0b4e500505fe060b84fd5180e285c428401cd11cd48e6b439b237780de006f206f3838dc1d0c0709038c03a5c0e020e8e07158a134511c289444df026fc50c21ea2508613fc03d421305505a093e0f3d052c052d82399197489ce1435a269c505a079e449f064250982868a06a32351d1a94869a035301aa41ade0dce068701a201a2e098e06ad81ac41a5c1f324a9c823cd0a4205240a14a337c66341ea1509c05200f6517be44ad017802080601e08028416041589a69416879e89fe050dcd9c419b90c9c88c222b2173219768e864743a37780de00e8b038884b50337432ed149c06510337231e832d41945191432ed18fc065a4327019b90a3887da0d1884b0068d036bc5d5c1001286e13fc0260a13010942757231f419ba0a2c13fc3207095b098105b4063d18d28473a32ed505a853402940293c0cdc88fe463d030dc928c239d19768a7b451d028ec11fc953f0cdd08e7465da29ed146e051c2c83040142e6226291316896b04b511b7832e232dd0bf8483e42ea884e0c3882ee19748b9642e522d7c87c446d419748b964aea05ca865da1938188c067e0625829ed0f508a3604df07c90139c23220f6527344fe104014415969e82e622f5817ae51260e78a70c1cf70abb42a525068473a32ed144e05140334a7e782e621c281cec50e611ce8cbb53c329f344dde8a27028a019a44fa0040142e623ddd4edc1977462d21cd11cd48dde0378038fc1d0c071803a102aed15748cb742a5017e810368aa70215010a5387c48c07bbc1870110e5d524f0032ee080285cc465d232ed4f102765450f01db81dee07c107c383e3c0ccc066903c8a1e7109d0051613af21cd11cd4a7470b8c237780de007a6424f037cc0e140726073b01cf01d0c0709026f0283813148c5b462d2197128c4895a05fb018500bd80c3b06350203c08300836061d225dd08a289ea0223015e015ae85ae13c521a281ab40dce06eb026bd236a06722f1506ae035914238aef81e44cb5c9e0924600fb707bb996b865da9df919b69d961f0e94fa0b988cbb537ea19984edc276f47bba316d0e688dde071f839d8157691c405eb8c3a93b62656133083dde18b490c04743237781d161a8d07bb9fd1865da13a04dfa876003340272c4e5a3ede224a8dde03a089d3d0de40e7b062da316921808e87474521bc01bce0e0e0386270382e62385c0e88098a465ba4358254c05fc19550401439a25c611bbc0df3038501cf01d0c098a462d251891366041808a30df3437e237781bd40734073f1044837721bd11bbc0dea039e03a181cdc4a7e080285cc4e45848c0345c0c5a4d46a37781c7e0e860d16270fd15748abb465ba14d81cd4873642fd015280de00de7040da1c600e840e2b0553810a8085209ce02800caa86f9a37d91bbc06f2039a01d1086b44120200c100511ce886f021c045182e62577c13169132286312d24f8c1f6f84e5996b8b3a86ccc4de6079e428b024f83e64a204426a097e852d8297cd02c1944280c272cecb4271ceca41bc070742e5d0a2c13ff5372a4ff012bc191242f10bab8a02824f80a2c04e60533a27792a6435ba0e408a9a4378071e8473297bc0f0485a8134289a9c0ef48a171356234a91a5686964697234380d10068a068b81a180d300d5706ad836a81b9606b106b78352811e684e605230299d4d5e9aee250c279e08008b97465d228bc09e08cc64251012841756880e44af030f8fad41001116409d7477704724238a11844d108d0e4d4b095b02902664820022399172ea68d0479a7ce00d32869a469b21a200d140d17035601a241a9c202352ff822c8101c84ae0a1605671098c05f009ad08c60cbd01de927d62686196f0686034c15228ace8a068473211d00b641f66465d234a91a568696468701a200d140d2606a58355c1b960d3a03750369c249c0b9642e4222bc098c25a006632291c19e6757e080084724b4904718473234a80d6c5a824cb88d0e0695035180d6c047244bf2275c533c23990d300d670479a231825ac967510f7213a44bf448c129f423994c6a847402d902e590b909f66465d234a91a568d0e0344034981a960d5706cf8372c1a7406ea0927022bc098c25a006632291c16e40cf304d5a75752fb42399172e88f34523098840fb4997a446382dcc1a548d0e06bb8362c1b2e20d1457f81661111c1f6145f50a9e85a7097e80f6488c604ad859d443dc847144bf234a909d20d0e06b392d6834c21a650d348d36468701a200d140d17069501ab00d120d4e0200211c908e288af12ff81ec9142e1e350f7787da84630256c0a4014050f9c129b850b85064393a129920cd0cba43ed216f13c6a8cf3050b8416c3d94100111cc8cba45af055bc2f600b9642e4297450d308699434d234380d10068a069501ab00d1204724238a750c11660458048b820390b789f3802570291c19e626be4b788d2a4695a34380d100d8b06e581b240dd425c50b850116858bc239919748b7205b98331911e691fa422c0158458d4239908e48471422c11778473232e92ade0b9642e422dbc4b3a8b4f07cda752c16e40b730ea1a34a91a568d0e034401a601b960d3a0375023cd198c8458028d047e9158c121211ce8cbb455b238fd0e42872246ef01bc81bce06fe0394839781d16203a473d83a2815ec847a047f8316d1894066e466f0339841a6065c47cda285c08d42cfa0b500cbb455b238fd0e4087214391237780de006f206f383a2c0e5c0e77073d83a284ad2853a04e38197118f4066e461d179e865da316d18b4950f20bd252e42bf094604a9a868a034d0369c4aa49e3a46d5236bd1a1c0d1a06951fae82d301540241097630b3d12303a630caf524587e240982a45f098106d606e3a52c928e82aed1c7e8dde0377037fce98c1bb90de88dde06f5038fc1cdc492a4a3a229e22d8253b12899d3186ffa1c051c0c8dde0379037a80e780e6b03a41163829b05af5140e94c60e0115fe0ad5878e8657c239d4a3a1a2c4453a22991bbc0442044b210f8378a55ecaeec1005157492914427900286f9a37d91bbc06f203771980842d24fb84d5a33bc66341c850de437da1be686fc46ef037a80ddc0e8b073f0403cfe8c229d114c844202260226d281410051574924a42a910028200a42dc473c1698a4b410050b98854002a0855c820022e5d1974a4d10f1d032bd0dc48dc646e3a1b912bfc8d0e034401a281a2e0686034c034fc1a960d5706ad8362c1b2e0dbb06e581ac40dd40da706a502039083c083b041d020f812fea4ae124d017211756a4a7524705e28c6fc100119748fff06d5236ad0dac8daf4ad5a34380d10068a068d01b480dc406e9035001ab00dbc069a0353037380d180caf432b2203917fc04be041d820e8495c05c85255019e0098c062109ad08e642e0816c824fe830a197485c85247112b85cba131825b6a0a0481c0295817ce04e610dd2277d447c88b7057f859a85cba3ffc173404a0026304b6d41408a470c430496077fa92313f6c78ea0a3206160ce5248148ef0400437121b911a1c0d17034303528098284c044a31d5c90f2a1b890dc88dca46870345c1a34068606a5034bd002c63903f1204c142602917c1de684e2031308de44832844e0bc2238991c4e871446ef01bc01bd4073c03920395c29088abf0559057c820028e845cbc1e0148ac09cb122ba3ba91de2215d214c215d229c26ec137e09be42d7040045cba3ffc4852892a04958296821fe8698434ca1a691a6e89cb120c834380d10068a068d090441de68d8706cd81b480dc406ac036b01ba015fc0caf4657290bc17568beb05f3826bd1074889a19748c6f063582d9c198c8678171d09cb12088906c1de4861c0443813450e20871146ef01bc01bfe06fa0b5e88a7920683bcd089c178447132389d1bbc06f006f981c00bc0478e91b5e8d1a034612d991e704b6547f206864687032e91ffe0d4f06c38366c0da406dc037102bf8195e8b96433802d9d185c093e3e7b08e645cba32e91ffe23d80657a32b90c6c23dc46870361c0da42326457f019e0172c8cc6490721b991b9c8a46048d01a200d1406ac036b02ead12bc0be7135f0b97465d236a81b9687421ffe06e246e3a34380d14069806e581b101b4e0afe3ea112d9465d21a190d128d0e034501ad81b3606d2037103738195e8cae4635831bc198c9fa7033c05c884e5a3ba8eae097e91c12187047320ef344df08ec0092c23a942ff08eb462dc29cc201e971e09a10e7a437801c44110e134608008b974c6488e6c31c81f890260a130112bc04ae05d5a36bd1a34068c3669040051c70b97831308de40c58873c473d237780de00e260388826d90a6813423f4204c1426021798128c04ae2f370b974c7207e240980895e0fdb0bab8779226fc46f8868a034d043fd1bd41b583c74642646a08dda14dc100f4a8389b691b9863903f1263d23c748bfe06d5236ad0dac8daf4be4834380d10068a068d034a81b3606d2036801a681b9c068c0239211c543d620163db1225c11aa8403d10e464250d14069a087f88d411a8c39f944b08dea044d906a902e191285ff85fd9004c48c07dd410050b988cbb512e080754390100f46f9a1be91bec86fc430881848184c0c2705d702ecc1fee8dde037801bc81bd40dff071301ca40e220e4e039d039f8428815e343d6217f81836a28902be22abc0aa41fd80ad90fff06c381b48b13c19c0fd3c10050a028502421409768200a239d0b988cbb513ba17780c640c660633818d00cd40ff305d7817681ffca182114588075439021b206f9a1be91bec8dde037801bc81bfe0708070d838bc0e520e5e0733837ec1c0e0e0e0388838b81c9c072e039081cc445540fbe43060262913168a0f04ad0127845c0150808fb21320106c0a8e0b8f812b12ee688bf44430121856d4100511ce8b9742e001850189e061c03d2286f01eb684de11560206d12ee840e022081068106c0502456ba15710a2c055007efa8abc11fc8b7f047f8873916d40afa50dd03f5d088c0c72032b217c4191622b6468701a441a9e7d5e11cc8fff034c0355c1b7608f3431097bc8473a226c09222bea0802844c421d229a07df210050b80060c04c522ae90ab88548054702b38103685aa462ba10a015dc1686080285c002bb03ef90aa4055003060206d13168c57420d020d80ad00abb459305aa84330fbe8bd88d2f8200a239d1136044c047f2206d11fe08860269015b10f448a97026f01fa50a2c0a0f0639086e8657c32ed44e221e043372897110cc3bfe0b988cbb45dd018440c242182062ba18307dd42dec57bc2299238e5abe0c4c044e02be21ca50e548dde0378037cc0e0088021c9c2b5a1d16a24646ef037cc8e3c239d0e788e7e46ef037a81bfe06fc08e388fe8453a58787274239908e495673ec708e6465d233190ce020a10b9108e74745a1d211bbc0dea06f9838182d5e229a197486e246e3a870143748d0e03450291c148c0d9f06e58369c0b7821ef198d0c4a2b2106260227015f10e548e574378037a80e1c0714428b0d27035620d090fe088710e78873e46ef0379c1bfe0e3a43ed1ca219770df3437e237781bd407340745839f84340474a3a0e15df1105a37781be6073c0e872534c8e9437fc1d161d0e4b9911d2852d8297c0a64681614ce9437035b27db46b7c239d089c0a4f41e304de43dd0e8b43a4237781bd40e37070305af453dc14640a300b672f390c6e43a30dde06f9a01d85b305c8829021a7828e031ec27a432e90a320518066322d9cffec2ead0c7032be1b94a1e1468d0d2f8cbd192d90cb08608434011634745a587d0c6c342c182e32ce1d0c874446ef01bc80ddc0dff06fb216c831c0331919142eae11fe048850dd02da8195e8c721faf06ee4378a37780de40df3038085af500ec11a086bc371d4374868a0495922d831301138b60423990dc48dc7468701a280d300d6f087f90b983852385d1bbc06f20377037fc1bec74c60830229e106c12b20e4ca19e1c9d0a674a1b835bd24a06e8e0802884e042384c482e6230290bb437780de00e7a430f0df3437e237781bd40e7e430f07344735a39b91bbc06f206f5037cc0e0206f442f70e8e43a421bc81bd406f10703217b839a03a2c201e85ea14e416ba2d7b073c473f237781bd406ee06ff81bf02bbe74c60b98862c462da2fbc0c102efe0e688e6b4737237780de40dea06f981c040de815df3a1d040142e623ffc126e049c049d01e290f008ef24779a221c089c061c031301345136e94c70e2104014473a17311976889f044f023f91036976f0445026990954083605dfa15b13e500aef0337233f9194c0c9b0a1d098f0227177f8443818702e4c82ee19748d4646a5234381a2e0dcb0372032bd195c864606478331918d65ffa404232ee11ce8cbb4527814a011fc8dff4703237781bd4073c03a4053343164100508a488a6441585acd109414f64b472389d186e06f0105921c9055fc1005420604524453220ac2d66884a108314f68200a83d42e6437fc47f410a82be4840c08a488a6422005acd0970149d4b4723899133c602e1be68df7437e25ab91bbc0de706f5028ec1bfe0e260745838e81cfc158f2c1920ef504da15000a8480de11fc888608a5040142e62826d0a800542020501761026429b814e60a77053d05ab8229425785d5c2fac5d5c2d7c283c172208008cba5069a8365198c88b62f1d0400465d2833d16e408760bc70cc684732830465d48310473411284d7c239919748b7205b9833191b9686e84687034680d380d373e1d0698069f81238479c2dc816e644ee1bfe9fc546ef0301ce7ec221c41368a720b5ea37fd2d748dde031301cf03164100511ce8cbb4425810900af8872a472b21bc01bce070003a30382c11fc866e45bf014a424a4245c2de410010d0c0d570407212b826b417310c38088710370822c40b684524f962311c0c4c0df3437d280211bbc06f002f51f2682e621138113620790e5e218b1188e05781004217a40bd4056c439321ca11bbc0dea070d81c48b374239d0e788e7a46ef01bc01bfe0e1b0388823f909900a3a09a504014473a7fa040b004524453a11380898089b0b59a10582dac84d1451d0132111fc8e1f46f387028c721f89830e0221c2e6618b20e20871146ef01bc00e680e7a0fdd2311c316432e940360b770bf90a67830e0221c0ad8872647272393d0e508dde037801bc81bd40e8b073d0383c0e24160c44ab828ec4d34239d1bfe16af2d3b061c0443815b10e4c8e4e4394237780de00dea06ff8386c0df407120b5ea01f82d8021f80942045c1055051614cf0c6a0cb50d2a06a320058342034183374221c146c5d9e114e84413fc308e6448b0123012361fad0b9104004473232e9122c08f34241022b80b90880e433d023282de4130513b632be3f4264e20b988bbf4b4b1cff826027dd0260c35181a9e06b604bf27cc909a8299e11cc8daa436b234380d1406d2034d07c742e4423991b5486d6468701a280d6c069a21730cbb438203a2c09288b7e0cdd167531e906fc4fe5a37a8180e0e7e3979051802d804848200a239d238e08a642260226c85bc2299114e844c0220881b839a239ad1bbc06f206f981c04e98c419918b487344840837781be674c61be686fc46ef037a80e680e7e3f750dff4380a37780de4073c07359fba82e621bd122c48dea0607115782e6272f1181c2efe115e23ce1b5486d646d7a34380d140d1a069501a680d18580611cc8cba42e0816c016be148011e708e6465d2331916ce8cf204838a678473232e91a8c8d474352235291a1c068803450345c1b9606ce06b78369c0dc80caf4657231ac198c867806790172114ce890716cf08e6465d235190d488d4a4bff234380d140d170c10a367c1ade06e4032f032bd3240067103380299d0b90891b0b791e7308010688035884ee8a3c05ca8fb488e683692369d1a1c068a034c01a58b00c1a601b2e1f6111e708af08e5089b092906f20e89048216cf1c9108e508c732f108b302392163121dc34ae0b600458162f088e135f065c4e460cb7843d899a834321a251a1c068a036903738172c9f1f0b950dcb06d39f4686d521b591a1c068a036903738172c85ca4473232e916e40b7322e5061c062da5238b9042399120c0907133508e6448d044a82002239911e69f31434c220fca41c24f8a98c2399089488f34693a1a2034cc1870110e174a0b998c5b861b016d856dc386c0e2259ba0a40656611cc8cba48da95a2834514a984732440c65d42ddc479c46d4172c91b508bb05ca847321a190d128d0e034501b480d340b9642e5216c892941210479c2399197488f2050f0287c0a200511028901d581db60ef603dc01f000f840f8603e303e3811d40476065f032fc3c9885080f67a7b600f928d0b04e59eed8238a11c9119408b2101d0f764f5987b503dc885a205a5016901ef694971efd1bb70f6c83ded3dbe1d8b1efd0b4f0f69a3a2d32a88dde064f914382d41bb88341078e914ce94221b5514e01c7f0b4f0e4e8438527d26026172e9e6f0f4101f251a161bb707bb27a943d6286864346234381a340d46035b036bc09808a6745d5a25781e9684e20e18072811ef68b4f07bf2762d0de8901a3a0f09cb0f470130509809ea846d5234381a5406b63d1104004c338b97839a0bbf84e587a410d0c8d0f468701a201a8c0d4f035b01b481a4e06ac0ec18299d1e6e9c300aee83ded39408b4f0ebb8f7e8251013050d488d4a43450345c1ade0d2e0533a70c01ef69ca045a78750c7bf41a0814ce86b646b7a34380d140daa03520371c3c72547208b411ca080089ab44d721080225411c508e484200413080e82d10272c169605a405a501f251eec8f7b468586ee1172e8a1707af26e7c36708d4646a3a34380d100d6706d501b800d620dbf0f28a2e6809440c960277223684fbc2e5d17568c770258077904efc1ef113961e36467f8342c0f9285090533a1ad91ade8d0e0345036a80d480dc70a8e278e8169678e6258a2e5e172e97e242f30caf8f188f7685a70430425a0148a21ad0fff0ee9a14103bc68b4b03e4a285c1ebc85a405a506e7c3be80a6745c501718170e1e10468701a441a8c06b006b9835f81b6606dc0d9c254980c0097854b438128410f40c2f32b50b9746930355c1ace0d770361036ec0dc01d9b4eff212c009f489f6423202f9c17d409ab02248574820023ffc192c09f644fba108012b60a9f022494cb8dd28b97835b235b91ade8d0e034401a281ace06b106df81a902a4c0c770d9c2277d13bc897b046d04fa8ddb81f250d040a67435b235b91ade8d0e034401a280d0c0daa035881a580d481da32a391db542d10771c0f928b4f02d403df91ef6850808b11d8b83692763c6d3c1a080a120a67435b235c91a1c0d1a06930355c0da81d9b42bf02e590b948b5e02dc03ded0b4c3dfa3b2c07c943410142414ce86b646b7235bd1a1c0688034501a181b5406b1034b01a902a388b4b020022e5d08e284724413020390840152625891d63439e237780ddc12303ad51c684e4592308e4e8656018b490344a449471868701a280d0c06963a871d7f43432343d1a1c068803690349c0d5875de172e84a00260a17844cbc750d1a548696468701a281a4c0d5706d3848c03ad49d5a03de260583a1c8df3437e237781bd407340745839f88e94758d0e788e7e46ef037a81bfe06fc3a630c5a4a42030ec1e9689ab44d7212b8225412b840746034892c2d78e7b475540fd88f1b03ff157785cba32e9169e1d2e42ea031780c620fd647ef2751111cc86864344a34380d140d2a034d1d228e9f8100108e48471445991d48695a1a200d62045a13bf073c473da37780de40734070b9d2f86d9a36dd1a1c0d172fd104014e8b88e788d61d018473250dc236a8dcb4374234381a340d2a069b8747d0f028f064239211c5118e6382080088e64239211c52ace07e644650231ccbe45af4114e88a642260226c226e206e114c8af30ab9090a117f04014473a5af4238e08a744532606047f41bb90de28dde037901cf01d1c474a223899611317073446ef01cf0e5e41005151e04a80e34855c8200a4fb82e6415f80b702e3e080088e64e55273ac39cc8454047703b9c1dd6723611cc88ef03b083b2c391c3aea11cc8cba4e6f214441dec07c203e306ee83e4c736d1e368a1b39290b974e68a2e6c0ba00ff643f42285c14360f6a4e638f2f85cba72cd142e0a1b0e48273090b9c05d107eb23ccd08b41675023926cfd284234aa286e11b546e5a34381a546e8e2460414618b4996418b7040142e621cf11cf68dde037901bb8e5941ff8d02c1cd00e420abb455d22a3c0a900bbf42aa081b8e5001fb10f920768077703c6c0ffc0ff62aef0c5a482e8c5b8e3fa722c393648c238cc32ee186c423e08680e9a03a701d581d8c0ece0abb8ebb83c303c5827f8544e2a66277e0f6c0f66422d0634c8dac71c02e6417310ddc86f44c02a37781bd4073c0743039b818b4865c4e370cb78e34228781d56076e077b83e1c1f1e15770f7d05cc432e232dd388487214379039ec18b48c5b45f995618200a44711316894e0215081b865da71690e688e6b46ef01bc80e780e8607470316918b6865c465ba3398847c1731387e8dde07458713d0e888e8a43790379c1cf607222235065c465ba42cc3884942e18b50fff03fe01d901dd4078907c501fe02aee1faa0b988abb4e1c0aba82e6238fc1d0c0abb455d21971196e8bda05fb8bbf85cba24f8280a178544c701784a98c3ffc160c1c0903fe01d901d940eea03c483e281f160fa703fa01fe01ff691b54a1b816a01b9686e84687034681a540d370e0a16018a9406aa51bbc0734381b0fff042b87030235212d9079926bc0248a65e61ffe0a1b096c8f3285cba3ffc37968baa075783ac81dbc07b807b981f380fa00faa05cf017481f5e91b549fe016a01b9686e646e7a1ba11a1c0688068b834681a540d4f06d981ab01a9c0d37030006f340f249bd1442b86761345c0a76050b8316918b687b0461d8185037aa0f3a4a5b0265d12fe895b131d04c908288131832b23d3a11cc9bb8450b86d003d8454a01436676211cc8cba4dbba28780a220512075501d581db60ef603e001f080f8c07c942d406e3c37708a1b0ddb87908cd899d885cba285c1ebc9b9f0dd1a34a91a568d2e468701a201a2e0d6706d501ac41a9415260d9c22ead0be20be613ed04004239211c511645a46172e86864687a1a311a1c0688068d035180d6006b406d785498175684b00260217c44fb4215c33b09a2e053b0285c14360c5a462da3d790f208c3b030a04b650d0c8d0f468701a201a9e06ac0cac83d2d20a20f37449f178985cba32e936488ba6060f0307c0c200761076303b9c1f0e07f205cd817401fec85a80da786761345c0a76050b8286c1ed48f2f4da924b650d0c8d0f468701a201a9e06ac0cac83d5d20a207a14a3f09978b3a86ca836581e8611cc88570a9403cbd32d68a1707b5259d4367e86864344a34380d140d2a034d0673023943ffc3670860046d9a36dd1a1c0d172ce1040042602130512be04a1101d0d4f4354234380d100686034c034acb00c316932ce316e1ffe147e0260a265d0c0093140d510400447326c6908a808aa0775846d51b968d0e069504708200a67f910ae1a9d03b481da00f940fef078d81ff8236a943706e5a1b990dd08d0e0344034681a540d4f035001ab01a6e1ae042d301fc125b20f364d7606a8835e0112546ef037fc2d7a1515473da39f90de40dea070b81bf0af3c39ad2bde86f2038096bd820022399142c0f6f4465811c1116408af0407223cd10740b73091d1a2e062d2316d187606140d5f229d835ae12d91e6d1ac8437721bc50de895dd06ef01bc81bd40f4a46f981c281d1c0e6e0d63041643d7454551bbc68b2114e88a6421d01118133489af424f025682624173125b20f364d5106aa51bbc07340745865e520680720472321bc01bd40e0e070d0262d1314913202f606584256410050e140e3f04c522aed1574842a23b706ee437a237781bd40e6e224b0cbb42d406a1d1d7c076003c203fac19961a2e0a1b8316918b69a890d46a377834cc6a220ddc07340860248c8cbcc286c25b23cba080088e64d3ba10d010d60436075583b2c345c11b546e5a1b991a1c068806a781ab0cc8c32ed34b28eae077b83e3c0ccc14370d17069b5143669b234d612d90f230c5a462da69991bbc06ee3361040142e621c281c7e0e7604c5a262923880aba42f602fd80854101e1875196b45cba32e914ec0a17050d8690d0ba80c5e062f818c41e6687b6496ca1a191a1e8d0e034401ac00d6809de44bd09f6820022e5d236a943706e5a1b990dd08d0e0344034681a54069c06a781ac01b7c06a0069b868910932093605cf9472839e253e0cc2410051be60e3f045322aed1574854a0427881b820022399172e92d9078fa684008e0846404630203911e6881e02080596c2818941343ca21790307a099a1e3d04004473211b0116408af0407223cd1074048e45b985220795c46d5286e0dcb4374234381a340d2a2c050b97465d266bd0ba80c5e062f818c41d960ece07c783fac0b9c05d103ff216a033be8d2a4695a34380d100686034c0359c0d6219e44cf199b18cec2285c0f6c89f74a9109df8ce4811c508e499d8450d83ccd337c673e32b00c5a4a38a3a191d148dde06f381cd00e44492a11cc8a1703db211c5115e08c611e711a84a94011c508e499be0b00a1a191a1c17854a5ba5774918410011ffe0698434d234380d140d4606d985e150d120600041305500407446a491841cd0cbbc46d527f8143706e5a1b990dd08d0e0344034681a540d4f0356034dc333e843403a7160182002239932fc886b021b03aac1d7c076842d4066450e788dde0377048c0cc2432ed18b48c5b461d81850135c194c075321d4518960c37030d0561033741cf11cf68dde037901cd00e4265e632e6997b32c516b0101d0a1b32bb08c708e311dd08030b730b330c5a486023a291bce65c632de87842c0307220918124a8cb1216a032d68ef72c031958062d251c52a2c3a1a186e061a2eb111ac224b0c36030c9758878d96018200a1731129c094f235d15132c030dde06ff96bd8aaa0acb84ad89ab884e84a6522265bee0be22eae0b988e8b4747237780de4073c07358424862dc100111cc886a021b04cc865d235b81b8c18e114cf0b9746e5a37391a1c068a06a301b58321284c04260a3a9912bc49d609401306321299120345035ac1ade0dce31a30b97465d219c018d65f32080088e64371237291a1c0d1a034301a601a5e08f34239211c5115c4752172e8cba46a3235291a1c0d1706d50372c0dc80cc64657a32b918d60c8e175704c1425001001172e84c14260224fc12bc04ae31f70689035201b58098284a031e7043c297b040045cba13050980893f0250012c012be17f017570c4b136d05160533a35bd0d1406a4049f04c185cba5fc45d5c1bd0918410050b9886ee072381ca40e68081b455f82efd08980aab0623857c85cba1b492fb8369e19e432ba08b023ce0dc48dc7468701a282b928d6f24fb048a135d08e6465d2246c0a48140e0b9116901b970c360ced0cba4663229280a32299e30ca18c9476583bacc30c100111cc8b974c59a101808a804560403860c91b8c86e443440345c0d7406c906a50130518e4058c458ba2f3816bc2a2e080088e645cba32e930c2880b0435821b8100c08eb0c1921b891b8c8dc74372237291a1c068803450345c1a340d6a03610362c1b540dcb035d01b241ade06c406d3835281a5e04c14260231c830f68b5f05af0331930fa8b9a02fb017d03100867a05b90299d23f20a8b04eb858c87ff8172915d42bfa172e84a217570b9742e4261cc17568bce02c5216010b2c11c6197484b004af061a90cf40b720533a47e413ae2c5e19748cc645251420825085f8c5d5c544d1a948d17037218328c2c98338473216c016be17000479a46610a485e4e080088e645cba32e914fc0a7f07d5060c90dc48dc646e3a1b911a1c068803450345c0d300dcb0364835bc1a9404c14639016310b14848204eb82d7cc18c221c114e8df3437e237781bd407340745839f8201e60262fa60c72195f08f34a980cc685cba32e9195c8caf4637818d817568daa436b234380d1406d206e7044ac2e4432e91a8c8d4a46870345c1b9606e406632322865741104112c206e1bfe91140380a38190de40dea073581d20c04c1d208e943778a8a4587c453429ed1bbc38de206e474a21d839ae1c360e2629bd06ee437a237781bd4073c0737040dc62dc2e5d1a8c8d4a46870345c1b5406e40b820bab863781280195e973409830519198d17e608010daf440723468346435191a948d0e068b81a180d300d2e2acf04c14260224fc0962203a172e87c203e3049e90d6c8d6f468701a281b5406a406e382ead2f9a130218de0caf4371237291a1c0d1a034301a60bcb42fac657417211756961d0da50b974bdca34381a5406e20b8202ead0dac8daf434503468bddc2e5d1ffe54f6148c26be0d34068c2acf0b97434301a601b54156745d5a34bd2e088d1a1b950d9f4368234380d100d2a068781a64ab3c22cca3442e5d2f0a8d0e034301a601b54156745d5a34b92e4252ba189418aa2dfc17322b921722101c95c2195f179511cd0d0e0371065686979567834c042e019748dcb06ed033d866341184238c3739101c868a0d1306881a750a47198d08e6465d21448132e3cde1ffe55120c4c26de0a10050a1e6d068a0d8d16bd114d062609b9040142e00212c154e05aa15770aeb02a80235c24a42aed0aa016aa110e2b6e0b988cbb4319018d027a410050e788e7a46ef01bc00ddc07110b7a081b826921321089c114a290a37fe27ce38fe1a548d2e46870345c1b540d4a2a3911ac240f0d0e254705500ab910120dad05cc465da3128188e541609a4970718b70daa4b7586d68200a17310a80054203e621870b8dc239d19768887062da1cf11cf48dde0378037fc1c9c16bd45ab82d6c56d4100511ce889b049381149114c8af742200212cb59c43d86a5411491cfc8dea0df904c8133f044e099104014473a1108088008fe440da226c155615f2080285cc42a0015082b641be8453c345c6a54221c56d4221c2694437c38841341136429ee110e53e61cf4920b09a107344737237781bd4070a037a0577c4c5c19b90c3453320c38316e172e8fff030102f3c5d5c2e5d197486300b01120b1cf50b964b8005ca85cba32e918bc0c5f0cad05b005af95c98b7d8bbf844f025cc4dd41cd11cd68dde037901cf01d1c100f0c5904a9022209a6846388f385cba1f480fac2eae0842203a0d0c8689468701a280d345b2214f416bd46ffa1c051bbc06f2039e039ac2dba861c0313062c82e623f1c0f980fcb05dfa18980c3418b2110e061c134d040142e6237cc0e7808a6462d218b12d6685e8042502efd2b6c57021a5406d20aff8b9683130113808a48df346ef0386c1c4c098f09b908e74497024bc47f437fd0e048dde06f381c401c3e04c809a50401440da45fc433c22b8479c226c47f437cd1bee8dde06f383a2c1c74589a08a48df3437e237781bd407340745839f88334299d090211ca082c267e080285cc439481cd0177e854102a10af782e62306d177e94921ce708ae0232080e8687034a8239411380c4c062c4ac289ba870d83898a57c59d4137e093e295d04014473a20ac08840867447f22128149e100c14f7095a04af012c00f5087b248060292c53dc35191a948d0e068b81a180d300d2e2c0304c809a304014473a32ed1056045002210219d0a9808fe445f0109021b2066e451d8431014f684d0452784c88517016c810ee1212080288e7465da31f80cb4864e0328819b9139e051c027a229ed13ce845e045d8255910ce88fe461b81090108e084b049390dd847f219b90c9c05be19fd08e742292226811fc8a3a053da13604cfc32ac0d04050a0acf012581eec075a07db01dc02c360cae4657a322818dc160a23310afe0b95100f14f7056e15fd040146f701c4010ce8416134d0dde1be706f00df50d0e1b5504e609dd06e246e5234381a340686034c034bcb00c32ed1d160e960807819b918940b7a05270cfe865da403ca464372d1b9c86e8468701a281a340d2a0344834dc08e4952208e3117b0b9506e24ae98dc7865d22d78172c86d246d3a34380d140dcb06e3832b9195e8c8a031b0cc68200a1cd11cdc8dde06f5037cc0e1406f40453a2299131491c8131705cc465da18440c24315e0802843027d106ee4378a1bd11bbc06f206f501cf01d1c0e6e206905b121f10d0e03450369c172c85ca42d9016c4ae4c32e91ffe0cef0c4508e6465d21a601b9644060b6241da172c91410b950686468706e28735239ad0de006f2071383878aae4173119768bd60673064182e621d191d1c8e8f437801bc81bce0e2707358387c20e226de11cc8cba46d521b591a1c068a036901a681b9c0b9642e5216c80b62440616963efe2a9038be1ffe0d4606d9825f9098084a20c0105cc465da2f580c3010951965048911fd0b7a19fd08e7465da30dc0cdc8528053da28e8133608fe444f84dc8a63873c82e623a2d1d1c8dde037901cf01cd6104018b506f14a34900f852d8297c0a6411b54a1b8372d0dd08d0e068d034a81a6e559e0da4956c1b4f0b4a1e550d0e034501a180d30069602002239908e48471422c022cca8f42f585dfc554d0e788dde037712308200a32ed109408470a4ea26dd0a5014cd131f152d172f12304378a1bd10de40dea0747039b8201e41a211cc86980a8e943d86ef0e86844781188a1ec257c407435181b6614ae030004c1821004c082df0312c919c2ead0c008daa46870db38517022bc14ce88df4277227b8273434ad0d101ac60a2c265e0a48299e0bc409ef09e115190a8d04a20a93225f909ec139a143611a923590b974251027790bc41306080088e64459022bc101c846211e70b974a5f84c18a6a066e85e702f18260c16c4339437780e680e8b20cd040045cba1268a8641a286e3c32ed19d40ce60b21040045cba126412fc3bbe0c4c315e1c4e86f00e8d066e45dfa4fb0747417310e788e7b46ef01bc80e68072105dfa2a9855b4523c2b6437783774206d0c4c5276147619ba1036884a042384da85b508fe865da3bcd0f100f1a077fa47111c7e872146ef01bc81d160e7b08078316918b68c4b20b90dde039a11e384c789b6871fa37780e680e8b080791e3893e0e7a8378074a86ef038fc904423f90e908dea1c0d0fff03fa23cb90c183ede186e19ba1896315a0c4415d213168e4646f50e1a86ef0e268378071886ef070a838523778717c10010820081f09e114ae05ff8bab830b01464266432ed0cb88cb7463d90958a3e8f47849f0f3a828b14378a558cbb865da1971196e863c212b098f09b50b974260a2f984bf419f019f6167a1b9c46d6116c1212105c057c4423881b8625031690e788dde072381ca4157e526a08028847042509ba85bd0af68939a4a4d151c48b224109491090425218904c377839a438fd21be403e18b68e4e43780e7a8337231283164419921be3a1a24629208439a2377871fc189862d434381a5411c6186e19da091c8524198d093e1e5f093e1e6708e7448f0124053dc2e5921da1a920b988cbb431f031e8817434386a7c31dc4ef432ed0cb88cb74860231e80cf80e6b433721bc8747420a908e493221a3708e742c924a682c84197121808c7e031f01cd11bbc07060385012b04c5c3a191d148dde06f381bb80e68511611cc8cba4344a1a280d340dce0479a3319145c0522286f08e7465da2d5c16b416420e18481e0800880e480ca343d16e6129c434406a0847321a601a7e12dc11e70c3a42f6098b834321a251a1c068a035b037389fb417b0256418702684255c2684474c73dc257c4bf41458127c097e46a32351d1a1c068806ad81ac409cc277a1a1c1ada1a1c1a1a145e299e0cec19ba0ce48da6434406ea82e6225b8908c3a2d1d1c8dde037903a181cd64a9a0d600dbe063b84f18625831184bbc331921ee1b4a09e286b04358a34380d100dcb06b713f684ad814809ffc1731133e84d242f60957828b024f812fc8d464352234380d140dcb06b7846d4533c3ffc27e20f32460b0f2787ff8305c18343eee096c096e236f06f21cd7077a43288f07895e07448217081b86ef0e5e84a78bbf820022399172e8cba434301a380d280698069f81a881aae06c206d5036c80dc00dcb06ed04e491b4c86d44344034681a7406a806bf81ba81ae413a109da023cd0a30048449da833190b740a470310033d914ce857444d7a2fa8084409eb05d5a2599101c8c2b2693061625f3040045cba32e916ec0a46096e24e90198c8519030b026691596841405e70203908424ae6172e862009ca8cf6847322e5d197485b102d9049fc22ec0cc64479a188019ec92dc42ba226bd165c4b8611cc8cba496924e0c26d885b802e4a16c40b64127f0663223cd0c400cf6459512dc8473232e916bc05c945bb016e811e68cc649418185826de8d17036002b2d161e0b0e0242219c91a7c8d1a0dd9069e06eb849d02424100111cc8cba499f248f916ec05ba08bb023cd198c9283030b04d24101c84ae26b70a0a02900a67896c84d590d808d17034f124e85cba2b2d0ac8931302b8019c9108c8bcb046d0151909088d7643450d3b8200224fc133486aa46ab2345c1a34069e036081211104e2b2e080088e6465d24bdd148c0a56052b81480148e127f0479a325c198c85c9430b04c041596856442b8015c426428402045701044119e0484446fa34e90d1034ae08008b9747ff8203926141313033922f2c1756854645f721ae9180c86880db50b9746eb2375d0d140d1706bb01aa80a8c8bce13350b97426a012c809988bab435522f2c1a2e0dd70ce506c04360a345c1a34069e06eb835580908867244ed899a847324bb011e685b2028c022bc09088d3a4344035b8141c299e172e8cba45bb04b710b9285b106632188019ec89af42ba227cc0bec193211cc8a46092708f385bb048e86a58355c94dc10010858085a101d095b029004fa861b828ec2694172916ec4aee197687344735a42a51bbc06f2074303a38196e865c4327108785ff928485d5a2ff826041729257286d24310034380d8415d20de439ee172c914d0b950cba4957044d4172e92ae08da817250da48d0e0361036a8953c2e5d0dcc8dce434401a281b0c06d6091f857482e6232dd253c19721ace27ea236a86a0434406e688600c5a831f019405dfc2338247413184d54121845f41cf11cf68dde037903a2c0e88432e0b480b4b0fe105cc455da2ae90a92481618b68c5a430c906f8473a32ed0b580b5a0b3d0e8743780e2e85ff0bab8473232e90a30051922770a460523913f828c0a67837801d2833b4239919748a1f02880a67828c8b6782500bab82c4067285a582d283f64173115768aba45479205871fa1c891bbc0de7074583a28870c3a2c1d2c074a073d817311976925903152311c18940bbf4337231fc0b6819da0b988cbb430c830d8177e866e45bd11fc85bb08f385b586768345069684ad097e821e014600b6408af090905cc455da2ae90a920551177f0e3f4391237781bce0e8b074510cb861f8bab85cba32e90b9285b1066321880148e09af482d833d917d619320c9c33fa20c83a2a24123cae08028431042f081b86b78a6782a80ab68473232e916be05b0090e823cd241c8698433c034381a5406e202392162432b423991974891705bb811c5198c90f71a5505cc490211f185458b1683970399889a4262d094c2efe17b62efe11cc91e619750e164378071186ef072988ed0154055d444712364262e154c2efe0e428e464379037a81cf60e1a22450c2a0635867283290311867f4146833941001172e8a7f0b01040142ae215b108540418103705a6055da10050b4c47720a90206e080285cc456d22b59083205ee235d0b5f02d8113b889c88f3871fa1c851bbc06f20745839ec8e942aed2254054a10370e3f4390a37780de40e8b073d90668465080e83790721862da41b862d417312238898b48e1a46ec17ec055c42f70bbf820c11bc849782218453c1698151c2aee0802911c44c5a46ec0ab88afb441b0213840dc10050b98855102a902efd0950206e1974868003408cc68200a1731094c094b05dfa25bc40dc10050864085f103705a822970401431703b380f180f8f03eb03fac0ff407fe4799a3f5914360432042f816a02296206e172e8cba42e80174466343c9d182e3efe1ffe053e075901df81ee607ce03e883e9d1f56118722fb11850803040147cb240dd1cdc8dea0218821780de8206e0ddc8dde1bdd09cb08b80f968473211c908e28482048b88f38473232e916ec05ba0479a2d98663410050862085e040da1bb90de286f446ef01bc81bd4073c0747039b8201e419a0ddc86f1437a237780de40dea039e03a381cdc419a181c0c07177f0e6e177f1000103708e6465d21a601b9608f34663216c00c6c43d60b7444fe0cf4299e0de8901a037721bc51bbc06f2074303a38865c3a1865bc19202cd42dcc16e408e6465d216c80b6208f34663234dd1a341ba210fe23fa11fe23fa0b62331a197685c0217905cc44e50447113168c5a4254111d8338019e06634173115748abb42aa10cc86870d9782e621c280e780c5b462d24471131685ec05fb0bbf84e5098a866f8c2f855d22aed18b48c5b42fd02f5c5dfc377839e41cf11cf68dde037901cd01d160744216706ee4378a1bd11bbc06f206f503a181d1c0e6e21c305b005af823cd16ee331a11cc892a049588f3865d21b081b96057242dd0cc686870dcb868b86e482c522e590d9286881b4d06c94533a1a206b741a20364c1a286d3c1bc8380c32e90b1886c84364a34380d100dcb06e3033190c8c195a0b9890d219770dde1d17054a15770494459f214d0163619da0a5205be09290b7b092905cc432e232dd0c7c424e0cb88cb743270327c0cdc863c177f0549177f05cc465da1971196e8c7a031f04208337432ed18f40cea164f10b2197705cc432e232dd0c7c422a0b22859246738b6e8533a2918479c23f910368701437906f188488cbb839e239ed1bbc06f2074581d100cb88cb7463d1095865da1cd11cd68dde037901cf01d0c0e8e062b21971196e8c7a211f0cbb439e239ed1bbc06f2039a03a2c0e8842260c9c19ba193e2fee193e2efe0c322efe196e908e033e066e82e621971196e863c05f98bbf832e2421819cc19ba0b98865c465ba2f5819362efe1bfe870146ef01bc80e780e6b08318c5b865d2365c1b960b2f45b90cc6828e066e82d80b1685af8cc6868706d284c7a18685dfc311c5dfc173119768619061b102e837e08a685b30b96882c8c5a844b08fe862da418c62d4379c3914311c0b988cbb45dfa1860189419ba18940c360cdd052004ad89af82e6232ed0c480c4b05dfa186033741458127c266a0802903f437901bc41cd61044473f237a80df808a64453a225c0880206e0b988c5b462d218680c482efe11ce8df6038082299114e889a022108fe84df102082e62303c0c082efe0b988cbb462da31690c340c3705dfa31183374239d1bec0701038e039ec114c88a7462da1108133c08fe42490a7b82900256c4d5410050b98894b0253100386f50e6e8200223991ee607c10407223cd0d12868a0d350b5603f8832ed1a0e0d0a0cdd08e7465da28e814760534047f219b911340c4b13750bbf440da39b91bd41bd2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20443 24538 == pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20443 24538 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 72, 97, 145, 146, 152, 193, 207, 208] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b73 b76 b96 b103 b104
