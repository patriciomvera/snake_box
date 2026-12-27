import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 87420906365063) (leaf 96217938927759))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 88520954929301))) (.fork (leaf 101715094462613) (.fork (leaf 88520954929289) (leaf 88520954912905)))))) (.fork (.fork (.fork (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130303739125901))) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131404458746027)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 1466419) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412517)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 106115288719541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 43435608825863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 99135754491495030974873608) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 114912455598217))) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 61029271330891))) (.fork (leaf 52232104534031) (.fork (leaf 61029271330887) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 140243660158007591654981776))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 48934106488855) (.fork (leaf 65426915254295) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 70925010329689) (.fork (leaf 70925010313305) (leaf 106390194929471084095471648))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 65427854647335) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303)))))) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016824881924623630630956) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127393965))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 141303419363565) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 141303419347153))) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))))) (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 112434676557187077582389332))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 139104933028021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (leaf 66528440279095) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4522401) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424121) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))))) (.fork (.fork (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcc31a627045a5989eccb788526039e01d681e0c0f8f07c9a3e5cca5e3e1a1ffe654032d981ff01d260ecf07d903f9c0ff189cecaf665ac32d6a1cc01cfc074ccadd65a3cb530eb307bf81f332b759680cb388e6703a883c280f25953e184e0ed307db6569874783b2c1f5c07faca9f618d313823198ca5a0b4b313d99614cb1e6569475d01f413dbce5071f3d618d3138394b416960b4e313d81da81fa68ef372838fc7b0c6989c118cc652d05a5989ec08d00ebf63383941c3af58634c4e0e52d05a5989ec0bec074803b303c6c0f900ff307e7b949c3f0d89c1198e6569422001d1af5b58634c4e0e52d05a5989eccab68e77075b03c1c1f240f9a07c3a1f0938b78e5ac31a6270729682d2cc4f6654f472f8399c1d1e0e9703a13949c3a0595351e2d89ceca82654a47f5e273b139b8634c4e0e52d05a5989ec0fe407e672938fbf83b2627387ff98634c4e08c66329682d2c0978073403a901e080f140f1a078f21e441e1c9ee272838f0bb2969949c3e0c2a981f540faf313821688c0f589c21254863a728522938149e0528073b03ac80f0207be07c703e58ca32096fca310a3ec4e16270459f82d380ee2e27046330331c13dc15696ea4a34adc8268cd2306c3243b283989c118cd8382122e0b5a3265a27a8153e0550054902a5c153609f2027c027bcc82664d2077b993d5c4e08c66ba290e6b02e3218e9c4e0e4d742e7030ac1da40f4f44b7828f8c828e270442d85269c558cdcc4360223c80ce086c1066901b580d200492447d0168834000fde448787bc8200217196b96627344b7e42782e3218e917340b9b05f7017e0190d83d60b8ce4c645cd83a381d958e7612de092a431d392f116be05b0074503b181e260fa7c60104004495389c1c85e647644078102008820442044383a58100c6479051f027b8c94ce0f10583983919a3a641370686477b1382168808c08e874338219c50ce48ce64669019a819ae0cda035501ae00d7c0d33069f01af01a160d6e06a90c9180b8ce18d3138391fcc82662a9442d87cdd1374a95c54a382ecc15d485d045b702f1c0bc24e76c4e08cc70291014800e70cb6f1ce76270706d01688743c10010b8ce396440b025e812f6097e03c8189c113660a3e04f719139160e643003c43919110b6a46ac4e0e2a945eb8406dc82689b7438a238ad1c5c8522029001a110d8206c406c701df91dfe8cd2036b036d80d8c6431b5d7643003c4391215fb2149a59958ef7b0c6989c18b108522029001df9c1c48eff45eb8406d136e87144715a38b90d08daeb436081b101b1c0cd2036b036d80d8c0ceabd4505a2c4e10400449521024081408d20469811a81da590360800892a47ff9863408d008d20469811a80e600751075981d701d8e0ecb0767a3b4c1d7ee411427c0ea78a1615e8880dabf64a16589c116960b4e03af389c1198e0e9e45ad183ccc4e085a203b0b8368c8028b07268ee0d5b0c698f81293486c043612361d1b1486c106c301b101b1606d606fb81bd81b6c0e520379047a0200a63ec313e075684fd98f9c1d5e852026408ea7b13838f61648c86aa71e1a33480d1d8ee2c5528bd7080da50b10a44052003ab23abd0b8ce270466398ed4c7488cd20347035381ad663b831e181741133c0626028921a450d24866a066b835c81aff2d9a0c74e27046ab2355d0cd40cd70348835cc0c888a6e06258511b1382296c0c34281ec4e08cc7061b01310b5a405044347234791a3e8cd203350335c0d5406b8035f01ad81af52dbe0b8ce270434801aa80ba0899e0313051282e3218e9c72c8b9a05f7017e0190d8302080085c67184a2a9c0aa80aaa055583dfc1f4e07da040502e4c0b98631904b798e143dbb89c2122e0b5a30c6989c1198e60f304d9827b8c6f005a209b2a1f490a457a12c4e08cc7080da1c511c548e2b4717250b10d820d860362036380a9c0548054b014880dac0dd606df836d80d8c0f5665a7389c10b4407d2431d23ffcc31a079871992334819ce068e034f0357cc6900aea42ba2111808900bf705fd2193811ce04ea452d82618505424a91ffe0b6f05b702e1c17f40aeb422f016010d4086a14351219a819ae0cda033d035c80cec0680290d024ddbd44256e19d40cf3069f81ae0bd44632a45b79486a344589c1198e632402c022e2d08bc4e5e1254892b45bd02df8126e89470224025193bfa090b2f6484b4842d825bcc4e08cc73079989c118cc0cc704d987b79169c09ee17ec84d950a444b4e1ead092a431d389c1c5b48b5f02d801f1812de0b4e3138231980eec8b5a317922c1cc1e24d1d3074983910f5c901b451d98b6ca16589c1198e60dc3172a216c13dc0b8b46a72354919a40cda03340339a8a158b80c4e085a207ebb836b154d89c118cc101b4a16214880a4177ba0b8c863a7139a1850185407cc314c825bcc4e08c660663983cc136609ee313883bcd16b462be45eb8406d5fb20c6b4a16235ad0a440cd203d9383625d758634c4e085a207ef38aa510b6149a43602361d0d8206c4036b037dc1b6c0e5208f404014c4f862704663930e83d958634c1c2de222f23023c80a445eb86329a50b0bd480dae46d7a297c0a620d8603625eb3b13823198198e0ab70583983c012de628045eb91a0c5f900a3e04f7031ad1ad68cd2033407b4cc4e20ef345ad047a0c1e260e925d887b2b13823198421e324c8d650522bd610b5e074583b1c0f140f8b03ea03f980fec62704663deb685a703ffcc444891704b718040bffa600e307917b341ffe618d028f188fc0ff80ffa076781da01e3e07ca07d903ecc1fce07f807f903f491ff6e24042d617b290cc20a9e196e2332c1c9e8e52436081b100e480e2b26650219813dc4d4f03d8a18800c708b46281287ee82d35a53b0c6983acc4628751078383c281e2c0f1b03c701e480f288f0f669fa16b305258634c1ee60232ffb17fd4c12e600f2ffa183b5ae740fbb043301698c31a50688f21617c0495a3ffcc31a61e703fe03fe80e940ecf03b403c781e3e0f9303e503ec81f660fe703fa01fe01fe40fd247fda3bc914940b5b04b797b29bfee854a054d0154465b8885b0727a1ca11ca4872a4360836180d880d8e036b036e80dec0d87037881b7029340fc644f7016840fdcdf0661a08251912160492447913ecef71d86edc3900f9b07ff03fbc1fdc07fe076b83fd81fee0fba03e703eec0ed8079403a703c9c1dec89b304b78219c13dc05a1056f14f2c9efa604270798c9140a404b5e34cb618d0667186f0b3f28f0703c703c981e1e8edb452502d6cb27d695a1e2f7b3ac33059f907cd83fb80ffc0ed707fb03ee81e4e096f04f7186b9151583cec31a61990f69941a04440ca1f14ee131ac0ce086716b4aa33480cd40b7b06798349c17168b6f05b71486814bce7a6c31b551ac31a0f07078b81e381e4c07944787b34200f0c8edb45ad60fa858902cfc0b4805a005a382d28c2f8617f70c1b840acfcc3ffc1e3c0f9303fc617a87cd83fd81e4f85ea1cce096fb491040042e323ffcc2ca8aa602aa02aa815560e7e075d03c281efe0fa703ea03eb81f6487da07db03ee91dccca831f3d0fff30a883fe80e940768078f81f281f6607f407f903fed1f8c8ef243f722928aea88551196e2394999097a92c204614e44b7e02384b797ff4c1d65ff62f65983b0bfea5b14304b95ce8b4a6955b47dd81fc1bf6c09b3309b21504150e0a8a02a3051a13b701ed3943f61344519610e84d9984390a4005220d32a3ded13dc612b0f69ccaf8495218e90cd08cd643362334819ae0cda033e034ac0d480d4e06bb833d81ae60d470a419843d14dc05360322224dd29280c3a0a422239894128ae6162d610b151d5ff245839347706bc18e90a401a6547bda296cb906864445bf82da85c5c3c1c1e2e078e079301e519a100786476da2f981494593eb4830fff2d8a0ff2874703b2b06042b7b06e4399ed24452690d8ce0d946c75ec8ab9d0fd6ab9d076c85c722eaad31c1488bd70ccdd3013867f9994c2c1c421f08ae16557a12122f7a62169c05a20f6f03bbf03ac28c80a8982d6148f82ee54e533f60cd07b4e16ac60d3b52560d022c4252695fb24cb464930a9e054b0bf20c194521f5924949a880dabf640e288e2e4360836380dac0dba038001b1a58e425bc13dc092a684a34d3cf69c17d010f4211020f897b153ff97ab60a3c0fff059f9828d09780e6703a883c181e0e0f0a078b03c5c0f1c0f1f43c903c98bd6c593eb4b30fff304b182310a4c0e77075981e081efe07c603e521f30bd6c573a0f9d0fff022001cc00e68073c073f01d180e94874c2f5b5a8f87ff981ec0ff80e93076781da01e3c0f9307d903f9c0fe80ff2301103fed0a385f0f42d0e01c851f606f839f01d700f080f7e07dbdff38f7007b884928467003b883bceff9d7fd8c01c60102d241698cb6285ff52b9d03b5c1dec8fba07dd81db01fde605e42d097edb02ec26cf02143f291366051a2f35a3dedc0486027302122ca80b400fd64479169b1c082885b17d6a2b4c16f629dc036023629171686c106c5816d01c2e0e16286b5ff20fe10fd64479050b033fc600a436081b001b660e4f08f412e1d200a0dae46d7a36180d880e36071f180b516557edec050853a3003a297c0a637aa630361ea29a36901b63425ff9821e5a97ab9d0ed787ff81ff01d260f1e07c983ecaf5b43ffc1ff40768078f81f281f6607f407f903fed1f8c8ef2667807b187ffe000ab9d0fba87ff812f01e3cd73a1e4f06d62196212190b757ae10dac8daf436081b101c9e0dfa5dd10f0607c9b5ce87cdc10051ffe08262d47874a85498153175dc2d6ed9055ce87f755ce83ff55ce87fb4331ef63c245c167e0b8e445d825bc13dc5fb742a882a4c0a980a9f025c047a15d760db3436d236d90d820d86036201b580dec0e1e06c381bc40e145fb827be9287cbf928b47192283f59bd565e6b07b3a13f096bc890f028b218c05d5c3f2929345eaa07eb22c3c16d4555554ee17dd90a340b8b47bda2de8121e216c459d22b189c6c219e8fc57ed509f01e820802df9c07eb36e1dbee8886702a504015bc8ccf7d039423949648a0d86036201bd80de24d092f3583d9d09f84b5e4487828a9109f6a3a16d40b4728fc01001125485c6431d33df4943e5ad94fa38a770aaaaa81b0338219c517168542028d033480cd405be03340337c19d40cf3067d034cc1a7c06bc032221208126ec1e220f181741102e9e3d4ff95e6b26588f67858917c9cb70e8566043393df4648a07a06fb1a2a3c14be0532053317cf01eceda456f52cb5eafb0a23ca26bc3d9d96bc890f2fa8236cd1b6e86c106c581b581bee06ea02492154911dc0478029d01388e75431d9876a0492575a01b591b5c8daf4360836180d8806e806ef837ac1bf41a0602a9232690a7405fe027144108200a31d9151e0a5f0299029981ececb5e448790ef1877e84780360836580dac043e4427907f1b50e86c4062fa186828d179ad1ef688f20487812495d6806d646d7236bd0d820d860362036cc1b7c070e071b0383c1c7c5b8742b30219c89388a5f9a330fff07fd01d281f6607ee6f6e83bc916ae096f0200a3ffcbd94854a054d0154465b88e4f439423949bd4886c106c301b1010b606d606f301bf80dec0d87037885268b4a689ee05a383f499efa32452f71a1880752208f2055d81051085119b61ffe07b1427e01470743a44231eef0fff04b701478167e5eca454d01698b4a6886604f702d289a9e0fd243d8b1db2340567e47f7c3c5c0fe8d73a1fdf58b0aeb1045208c10e2e20370b4b02d2458baf60215446128309b4f1814978d3884a3d0e008e0643608362c0d8006d89ef5052204790494851f02d2c0b457ac61c6c0e3ebd5305a48b1508f210eba2a3e329c83a508f10cf211e515f6b537788a171c8bab463b26aec64d440d21dfc393d2c1c4e220802892b447d085b911dc047804a32105112ac0421090305662f42217d81d1e0ecb078d03e3c1f5c07f203fd17a1d13d6096f022b0535c2b1a1a283421096f2dc32331ed8a48458bc445e132f23131e4bcd609ee04b7979c011760e6b2f2e974501e8c07a607a781e841df407a847555e5e84eb03ce8ba280e6b2ea4de69851f014707b3c3cf8bcc62003075383bdc0f3067d214640ea7077b81e600f408cc78b1321422f2aa28c80a40096f2ef7039acba9378ae08028b8e4a1611621b48aa157436b21030158c090e036097915151e0bab4605af4d854f1a0b8495a2e394284056c45d5a302c13565e3442a4085e184182fbe422d01b04128c86d60477216ead22a85551b5e86c10362086155ea085ba04774202875383bdc1e7c07980795a3ce8b70e851c06639f7d85c7215440a9c097608f4250b033fc458846d9a583142ae86c1056302438990615b2bc228b0a997104016ea01712d13ac5ae1451902a780a900a96052501480b84421422ede010510d8086c246c3a1b041b0c06c4036b036e81b8e0dd6071d8367c1bb60e1e072d836d812de5dee2eeca39daeddc24a90c748b5f02d803a281d8c0f1307d381fc41fd40fee44f701eb91ee48cc705c5a35390d508cd2066b819a2d30410011254ddbb44078102008820442074703a58b49087384739a331c13dc04604338219c50ce48ce64669019a819ae0cda035501ae00d7c06bc06b70354ad96c49845c7410011254892b45c7227b8ba925d9142048102811a6046a076503b481dae8eaf43ab2331cba98890b024702519116c0bab6d640302c095484f46645a16d0132e148645bd02e2d1a9c8d4f4669019a80d2006aa035c01af0b4a2144abb168cc707fb01ff81f740f27b70f040042e322e39bada8aa702aa02aa8173e07d607ab32d3940fe88ab022f175e442dcda9e492fa0e48495224ad1216094644a3824dd09945ac80679a13a919a40bf7b48d092b45c7375311216048e1073025190ad8855805d5b6b20181604aa6645a16d0290c8b7a05c5a35391a9e8d524669019a819b406680679834f819cc1ec92ea707b4e6c5c1e40b6b01dfa42dcda9e507320e4875901e040f7c0f9b63372331c3da695694dd706688200a2e3918ec8421020602b18121c5bad2dd1974a5152c0a9a054782998b838925e2d22a32690dac85c0036082ead1cb4521a1254863a6e6b228c8149405202e8a1741d149c0a4f052903e6d0f4287b44663825bc09ec0456054724071613c34ae1254863a45af816c01d140ec6078983e9c1fdc89ee07a5a331c12de7b4212de05c6431d3737cb9e48b9a05cd82fbc1d9407a643dd213d808ac10234689a1a2919a4066a03380334c3da611860b8c863a6e5fa1738173c0c2a061583b480ffc8f4f43d921ef1198e09eb0266029ac987485106d4e1ed38200224a9088204420443039b91ce6901c427b1ed185c73652024bc5a454d0596a490aa4cbfd036b236b90d820d8605d5a1ba00df4070e071781b901bae04e219759701517a62cfa14640a4a0290172cd198e05410543815181f740f27076b8e7a6d6cc10010b8cdc8f42aa02aa8173e0eb707ab23d191ed684f6022b0133014d61a124b421485c19a4067006958118134888448052d91e900b0086a04350a35190cd40cd70337019e81ae4067603461501ae4683aaadefc10011254dc8442048234c08d40eaf4d0021158d04d720ad6bd7144eea410010b8c84be04bf03bfd08ac5c74480e225581a2c8cd7033b01a48090268020800892b42e322e394190056c45d5b71410d8206c006c9036781b66070e022e0251910b488ee05e9885b90b3c8dae458b836181b7604aa422317149097c0eff44f70115808c09def203909eb337d0a5b3b71092b436b085b911dc32d339d55bdd2e231711d148f07b6b84370e218ec8a96054782998b838925e2d22a3269121606d642e001b041b3c0dbe8449092b45c737088b84a849c0485970b10ab8047810b721b611b1728e60802841443602361d0d8206c417bb9cea8200b707cb7fc10529b916f860a404bfdb5252003452501482e0c424ad152c05320b0809468200b6f84b7fc0414436021b091b0eb32b4360836180d880dc706eb0372c0e300dd30729026b809c40b8e463b22ead099405620274217fadf2424ad171c8c7642ae16f8d0d820db306e501ba01c5e0e4f04a3226b809c41005044d82ead0ac4185702b6240650e028d8606eb9104133f6060941450b8e43801260838a27822dddc3be8b6361ea20802892b45f30406d0e288e2b471735cf10d8206c406c702a580dac0dd603800385c0e420db606e981b1809c4041442ae011e042dc890b04a32226c13a699fb060d0188815ae859a164f0401438a21c591c5c86c106c5836380dac0e17038801c841c2c06c610b50414add096e8c42840b8e456d215b1b70a8bab429e011690bc55cf1152c82f612568c76480da1c511c548e2b6b9e21b041b0c06c4054b036680dac0dc706eb036fc1b6c0e5210b72132811dc045004a3213a908b4135d41235695b5b50f1ab639092b45c7231d9b6d286c106cd01b581b8e0dd610b736915099408ee054b0251908a020bd036d21b7109d48bab46c3036380c1205fe04d581c600e54828a12568b8e46d9837680e1c0712038a038bc1c9e094645d5a40140a640c0b04d596ac98b6c8412b6a856952b9d03c9ed6d4319814765b50478d4589820021719b5c285202d9621b040dac216e447d16c8519e6867a467b233dd19a4066a066b819b80d080d4e06b5835dc0d220d7e06ab835d8b65c897a04bd825f81dfe89ee04dba18d028956b61648d2dbe0802892b4360036cc0e280e4f072d01051128c855c044ddadf847d5b1a87ff83fed14941a85b1615b1444f71fe287ff96c4cb61e8f1a07f931624ae743fde1ffe079107fd31626d31c10011254892b42e323ffcb5ae897a04bd825f81e3c8eff44d9827b8b5c28a4a0793b6bac136e8bd710a116bbc126e894704a3236cd1b6c86c1036201b581c2e07100390dab88455814d8143e9859342706844685233480cd40690035c034780a249fe906338a068a160406d01bc406c200a2090501ba1521045c27b8a3fa88828b123dee8b12569504f707d1c3e9088821a9c8d4f4354233480cd40cd7035501ae00d785a51b4b9040145c72226c082886c24363236181b1c0e1e07170406c1756a0e60605885811396307e08028d870385038ac0828901b42d5092b45c7231d91b660dda038701c480e280e2f07278251917569005064d214c8135605fe10822307d0a9043fe11dc047866235a5419a7101b63420baed0a995cf212ec0b0a2d4901fc1b4d908e63d82573c080d928fab9d074e8d05a401508028e52575a21b10106c50da167e0b472d37212491fac885b023c169e4087c84210f3a30e940ce49b185665097615cd210e0086804924361223b81b0c3311437b029d8517d69891526249eb4ce142c0cff0406c996858be10dc149a4a1c8ccac3d055ce87ff507f12854249e3da60d0b06ab8c919851c355c1adc324618d707946684162e4b482da409975066a0d230fff2d218fc682e3218e98d6806260625817410c888b6e052dc8ac87ff96908749c1a78575c2d4c2c215b72ae743f2aae743a6e18cd68f20b420b470789367e0787c1005171c896f2b9d2209c0978097f02600130409840e67073501d441d4c0f06078503c581e360792020701044174e5a1b076db687d0b420b4707893678c787d685d165459fc2d010f0f85a502d181e1ed9fc1e25040145c7225bc13dc573a425e025fc09840e6703a883c181e140f16078d81e481e2485a00787b34e81dfc851caa9109ee2aab214700a340efe669e8780858902d48b3f0096fae75040145c72209c0978097f02600130409840e67073501d441d4c0f06078503c581e360792020701044174e096f2ca122f5c17cc0be703c321df19a7e0edb6cb79673d0a98097608f4225cc1b6686c106cd037583ada0450139f092b463b366150a580a5f0299029981dfc851c04f71668819348c562cdd21b041b660dff038702519121605c0873506d606fb81c901cac598e077db66ad0db48d86037b0e8740f00b9f04535876e26bed5b71aece885b070fb36c465640d8e03c0237bdd0ec393d0e50872a492f21b041b0c0d8e042d836580da00dd606fb8376c0dec06dc021f2e8745e6407805cf80efb863b232695fba8ddb46ef236181b1606da039736038495a31d90aa4bbf506fba1bf11bf4d9484360836180d880db303870393c1bae0d9706d7813a1139e843e42ff0225e76b42a3c152609ee2caf83bf90a3808672211869880f00890f053b028b9724a06f650d538b78310023c89a488de646f3a1bd10d820d860362036cc0df40e4f072d036b80df80e4a0396012496c060c6f5c5b8242c18ac14fa1bee8dfa436081b101b660dafadb9134d2c6216454b27a84f80ef9092b426f01df1b18e0efe428e1634c0f0ccd3f076db58e8b184885b021f336c4b22e89eb077db590c843c8c734727a1ca10e548c3e0360836181b1c0dd606ed81b70b2368a8f02994d3eac66a273d0a780464940f58e72c89d8cd86cb3591c366424ad18ecd9054360836cc1c9e421e4725236181bae09cf42742225c0bfcc40e1254892b46eb01c90139ec21e46392225c08c807284395269890c248d8606c701b70128cd5e404ab03bed73e084cc052d0d70c126e8cf3467b2334819ae06846b79092b429602a3c0a640a662c64acac81df6d64324ffb08790d8207284395236581b0c0d8e021f2376c0db934fa0acc09ee2a7983b6db184885bad2d3bf502a93087926c837de34c44a0d0f01062024652297d99e41b99ac8e373aac74125e210f21c911c9c86c106c7036cc1b655b72146405210525029180f008edb477f334fd0acd627a1ffe573a074983b3c1e3c0fb207d995f840fdcd89b45190148414940a4607bba3bc90f6285a62bcf827b810cd28221ffe08bb2c13050d09420d69d1d8a908d40e488e4a4725a1b041b0c06c406d9836f81bbe0deb038701c501c9e0dbb06f38395c1bf4586f6bae95d84351c91e807e32216c13dc079e6bf8961d914bf340e1ffe07b1427e161c49f003dde743a8a9299030fff0779216981f8cd86503d8a147013dc08662b1e48d587ff818800f3c84014495a297ca11e04144563160f8b094584e04fd0283d08f40946424402cf90b3c896602c7160f5109f2926171c89132c18213585d5c24ad171c8a932c208251912960a0f44fd31a145d5c24ad0910095e167d1135171d092b463b22e18b06009fa0507a11e80b1c0946456b24d741934b2ca0b0d092b463b2c9f514ec0a7704a3232690b743ea6634faedc87ff82f5c136609ee2beda216c0f3cd818077921478b0348620af9d0fff2bcb87b185c723ffcaeba0fc66bf895fd00f62c42307bba316c121e5804439221b041b940ddf06f595fdd09f805e69f650b8e4637acb11179605e62bfba1b040dac577d024930fe9163c4a4b716f0ddf06f5813f05174188014be57e8afa10fff028e014680f628f7743100297c18b60c6f4392239390d820d8e06d9836c823d1340e1ffe0b4602d083bc91f8c8a4aaebb0fff2bd481ec5148c062004f715f481de4851eaf9d575d0b79831bd0c58cb120802892b47ff83bc90b4c086607e321e799994d765052f81c511c568716436081b101b160de60392036d80de40c6f462d9409513f40a0e5979226180990047a0f74a1051128c844804478108412ac40421ffe09fb028e15e690a420a4a07bba3bc90b4c576a42a082a1c0a8c1db80d073fb384f715e5d40075e3608008fff077935da910cc054105438e7a43b701aac96f70fff2bae85bcc9b900fc645c723ffc13dc086721c49108c1eee890f05d5a1798aef48a9308f424e260fe44978716e0fff2bb522928aeba4f7a47e321b5913dc086703609108c1bbe0deb21fd8f7787ff83bc910cd5d661256ced818ed06c66121236381c5d332a83e2575e21101a8eaba48b8ea66a333291c5cccdb285909ee95030fff07e935d5016943bca1ffe0a4a2ba415d1d1526054c1dfa8baecae943275ae8b0fffae7d05f217570a9f2ba203ffc0b401fba1ffe573d6679333291c5cccdbae794cca05a38fc6838a258389ba41005171c8cce2ae722a980aac0aae055781cf81cfe075c075d81e101efc07c007d503eac1f5e07d807db81f70103c041205d315c8109f03ccaac68d70145eb82f9817ce0c1a07cfb58401dce8a4a056f02cfc1176086704f701684168e0fa643e8a3cc9abe2854c08f4225cc88720db34360836681b8e0dd602281e6a856f02cfcadba0fa645bd81684168c0ee76b73958f013dc2220650f8a7700b400b8b43e8a16d016dc0b6f24aaa1960acde4cff07aba1472658c245c3da689ee03342334d19ac8cd203350335c0b41550216555b6e402824ae12568c76445d95a49122e0a4a2b5201f45168e0f9f6b562216c0ad887004380a1c091c0c86c106c301b101b160db3038e0393c0da80dd70391037e81c7c06d80393047a018e48c734f6b8125118ac0c47423e2329c1954094f060fa1549181c89df04e98f32ab1e148901eaed55747992297c6442051a0f6d0b86058915a74161685661011a216eb4bc38391c1e86c103620393c1c97087a13dc2220433922d3d19ae1a9a1dce8b4a03e8a2198ac785689451902918a4583d5e12568b862b33120f10b680b6e241521960acde0c7264651087918b60e4f439421b041b0c0da7070b836ac1c3c0e2602c9223dd093805c266610c764392239290d820d86072781c3019348c3e0b230c7645bd159310e488e4a4725a1b041b0c06c406d501c381c9e06d403860395c1bf40b3a42ce2315818b60c9a4245289a8187c1e0146571df386393232818b60f57610cd4f383608362c1c9e0726843d072447252392d0d820d860362036ce10ac2a280a8d42361526054c08f42efd40db8a17b843d09b32b07958b114640a4a052303b9da9e63d5eac240ee76b0a03e7dac260fa645ab9586d1526054c08f42efd40db88b4706c701f450e55087a117609ee043382d1c0fa28f3267d9d5f182d74d5f82d08f9fab0822cfe6afc16987cfc2f5c17cc0f9f42d303b9d149408bb0433827b8168e0b3f02d081f451f4c8f326af8a2a4c0a9811e8621c81b691b6c8f5746c301b100a3806f60378813f08847576eabba0f57428e1108c0f6c890f062d816790e1c86c106cb01b58087c249e125686d1037e0154909e0053c080e846683100297eaed4e8743db423c8164e8e1743862386d0d820d8606c70377c0df80e4a06f537b485c7231d9aae485d402fb02fcc0bf40bf6064b0325c1d1e0e92076583b381e340f8f07d701fc80ff405d10647956a915360a96029202928148c07786ad581f8917cc0c1f438f2361888203cee0acd282eab368be605f381f8994160778445d8219c13dc0b3f05a3816841fb68f3b427c4467859f956280ef09bbf060fa38f90d880e4b063922d1816940fdb43f42316c919442192a7987b0aabf06efc183e8e3b471f21b040d8806c006d9839181b5e0e4b98ff085b0ddf8307d1c7686c103600526857342b9c03f1227b8168f34d612568c7668312159817cc552545af02d9816ce0e8b076381e281f1607d407f301fd8aa700eee4525016b8aa9a8b1202d0058559a420f73428d027b816d404004495218e9a3fa506811103287c53b942f21f9cd53944fd8147013dc52604f69a19a119a68cd64669019a819ae067006a58353819fc06a0067b035ce9afd33f07af554b416940fce42d602d180a3c09ee04331423491aa421c8ed70a320290829181ee68f5e44f702198a4e9353e171c8c766a612309c0c2c0c2e0617819281d2e0e9a076983b580f220f9707db03fac1fe605d2064583238167e0c6e4392239291c9687264360836180d880d8b036001c380e24071c037201c300e220e3e06e703818a98e0fdf6a6481de9169407ea6a79228c8148c0f66443352558495a2e1815bc54dc6a6aa27c828ac09bf6a71a17090962049c02cf216f0159e164608028b3b42ce2215c159e0414420f0b27aa6aa27c828ac09bf430933551a99c303a0a3c09ee0433141a091aa476b446dcd4e8200a5158137e89be42689fec852505268f5442d180b40077a43f522929a76d4d10a96e8468039803acc0ec28b3f05a3016801d3ccc451d7f54ad42200397c1cee0e8745a301cc50b5c4c4502d00742aa51a1d180ec807c607eba2d180eec85ae2622816803f3552650a4c073c03ad01f118d2607714525016b80b40c4cea91e873403a901e080f10d49205a30eda848b816b8988a612e0b8c863a69cb14e98a9128b9aa4b1092b463b227b8a8f08a53052b03dfc0f980f8a43b9229280b5c05a007c3a579c2bc2526034bf53d029a2951c50e98076a07e9b3114779c10051254892b6a28150b50888088b073f01d110e648e86452501cd953b8222045bd9287c09f006704a340334817168cf3033f02dbc16dc4955449ba19608f2c84801ceb94e5c39d424a912568eba049f03a7d0ec4876043aa22928943e29dc111022dec09f01468033822e2d19a40b6f05b71255519e6067e0689834fc0d6806be032c11e59126e88ab0240069580eb0d40b1d57092a69e914f5109f05408662283bad943e29dc111022dec28d0067045c5a334816de0b6e24aaa33cc0cfc0d13069f81ad00d7c065823cb224dd12ac08ab0240069580ee08ede42908bf7c0a7448c0941d040044952171929000fcb650f8a7704440c3a50a34019c10ce2867245c5a33480cd40cd705b782db892aa86680679819f81a0c0d13069f81ad00d7c0cde033a0342c8f2c8937690d02cb811fe05960455812005f6288174d2b016010c04088f026802b7c0ba0898a0419a26d90a3811d20f34cc450edd0ee6662287d0858914f3109f005a01e6d1617a7950a8aa0d1422e29e3a16807ef4611c1254863a459f908cd0b400a4a079b3359c29340b6a250f8a770444094680338219c51716cc7a0fa3833480cd40b7e02df03d6d19e60cfa0322333e499a6093742970cb2c24a4245c167e0b4605a5109108466963103e903f781f14051e056f141a01e6c84f8920b2fdf941d085b020021719a70e8554055502aac1cfc0eba07bf81f580fb407d245a312a0877354df90ed407cc07ef22d181de68a4a02d706f38c24427b810cc1ed343342334d19ac8cd203350335c0ce00d4b06a7033f80d400cf606b982cfca6d68a4aa143092b69b2a12841d3e96e1611c06d6a9a894d7d0e9007c80777b372c7e7c24a90c74946805a7a2dec17168b6e05b781911126ec7964455816584fb211820b400fdaa3f306684669a335919a4066a066b81a780d400cf61935a8cb82d74cb68495a31d9165405aa2980214980a540a56073b83acc0f040f7f03e301f200f9851fe2986a245c14944cfa07b5227b80a34092a42e3218e9943e506814ee08881874a1f470338219c50ce48cd203350335c19e60cfa034101af01a1606a605a7b31ec16d40b8b540d816f8126e864442971078883c726ae0ee4851e04f714c110a420a4607b521ea9a4e92822a0d00b4a26a7935407c3d4b5d13d40a9f054d813e013de073603aa13230a43852e72979839ae97441001125488d2046983a791d54851e048d219e119ae06725f090f37a5cd08660edd076e428f03bdc84580f3e03cc02d28943e49316834019c10ce2867246733353e6a6410010b8cd2bf440b025e81ccc073403a801d480f020f1303c601e400b944c79076d2147813dc086617d5a2d2819a406b80a34496382e334aa11cfc0eba03df03e9c0fac07da05c9931e41dcc851e07ff87a2d915686620663051a1171424fb435c233481abe2fea0800892a6905a28c80a420a4a0523149d911a408d30235024c812660eca07690201c080c0e9e443303a9d12348cee4677a19e119e48cd203350335c19b40690034d01aa80d6206b8035f01a081a3c0d33069f0359c0ce406a80343051a013dc04624230a2d281d7ea94793715221290e527282a082a1dfd9c17190c74d267432083a580ed40b9205cb81ec9a46689ee94d5523729299497ca4bc436b4777827b8a0d132be1d1d2606a4b60f5f28344957a92aa17190c748bee02fc027ba84a427b8a0d128221254863a45af816c00b620e8a03f8831e818fc07ae47b9227b8a2800b8b42a0817191ffe51564669019c00d080d5f0231211857db8888f13b0217585fd42c483d1a52232919329ac779d48a41f9e0eea47b7a3d69a45609ee9411054128109468a9133489516943bbe16950daea0d009ee98f5073145a50742a90f22198398cc928a7a5486ca142c6930ee308660eed092a431d22dbd2afc24a91a9c8d534669019b819d40cf30d0921a609ffe8957045784818200a24ad878651d342200111011160730039e01d180e90074c28fba27b83da68cd6466b835cc28d01f473e9109ee250f851a0a3aa89170495218e953b822204fa3819c10ce48ce646690335c19b40cf3035302d3d16d44c7b05c5aa06c1ce4873642df024dd53c80a5f03222eb6c0a5c09d345fb9a4783992147a835c10011254d1be42340234811a60932049983b281da4431a074f2147810cc091a4677233480d70146805a51277875fc17190c74d1794320019040c840e9603b502e48172e063c031f10c681de6851e04f7021981254892b47ff8a770444086704338a19c919a4066a066b819a019e6069a069f81ac41a660d3e03580342c1abc0bde04dd226ed130c0b4a146e83f4d942099ca07252586c1b0c0de728c01353c0f648620176e0251912ac0937422402dbc17f4a88608008fff05c50171086da0817422a31be8495218e9a26e8b5f02d8016c4190e0e8a03b201fc418f40c7e218d01dd913dc051e04331450017169e8d45a501504269a19ca05c73455919a406700230a118908ac088f07a5a9d8117ee83ba080085c647ff819a01a1e0d3f035881380a28486714335034f80d60484044478205d08a8325502c1307582c041001a270118608008d4e46a92563519a40cda033403398844a118aa13c512d2898a397c0ecc50a6a257431a039883bbca14d43da0eb4431a0ee304014495b43d911ac08d702360236812740e9f684fa124913dc0a93250f933e828d007586889a88810ce48cd7035302d3d16d543fa61e43089193a01d810c248c2645b50180417ee29dc111027d1c504c8b8b43382c9dd19a4102002bf0344c20463aae15a429dc263d02e2d1d5c8b7a14f20cc089ad418e98634076e44f71287c28d050d0453f81508457ea9e409ad21c910d8243a514ee088810ce086714339233480cd40cd70334033cc1a1e0d13067d01af00d4c04e005a7a2da81716cd9702df03b7993f21912a1840eea650833d743394312a4392239290d820d862125a39681cae29dca12504004495218e916d429dc111027d1c98f4281b05c5a19c10ce285be0669019a80c88b8420334033cc0d280cfa0341024dd0a5c41e31cf4a205d823a8a8a10b6509f218d01cc40ee209ee02171e698b708e9f828f017190c74c6932848a2fb80bf00e8e04f70219864ee28d01255493a93cd09ee04335086847b0132212741504150e14684edc0e7a41aec94799b1704004495341e908820442045fa19c119a406b80a3402d2893bc1d0a16944a1f28341353c874a29dc1110219c10ce286724669019a819ae06680679c948845d941a09261091e0cc40cc602a082a1c0a8c39e954bb04014495a31d99b8e0b3f272813aa0a05a88d6046b82368094204a2076b0206c0820093a075f21d810b4205a603b123a7d149443c327ae85b85092488bb02a610f14087c8be71ed32cfc46112872447252392d0d820d86036201c380e180e570707907d56cb00c9a49c98307d15de0af20b254ffc45190148414940a4619ae94004a005405e171c8c764316031590d4c10010d708d73651c2334819ae08de0677019f019acfcf6a01609ee078581f840f820fbf03ba21eb110cc4a0842a082a1e1ae416980eec0eef076d01dc486d6877044f70219e7c04d06c3a043e790b4c3b9a12549a4464fe4cb78495a31d99fb885260295029581cee078207bf81f180f9007cc07cd01f090b4205a607c521dc910ce09ee2699a14709fbc8bd71cec3108c1c548f6a46c301bd9d0ed33e89f003daa171c8c7667d8a309c0c2c0c2e030c0324c1d2e0e9a03c883e5c1f6c0feb07f9817480fc887ea4637a16840b4c0724472523f7d0ef486c106c307aa10d800dca06f58379c10b62b9c04f703cfd9f100f66428e13ec89f003dea874ac916121ebb8a12568c7667baa2d7816cc0b67074581e281f1607d407f301fd80fc08fce42d0816980fd88eee67c322f5c73b08714471521c590d820d8606c5837981c3c06f20433827b80f38cdb507b9a14680a1409fa221183d790c400a5f04790a0fa69083dcd0a34086704f7134dd86b03edc5922a1aa919a4067086990401424a2249d08f0090e082909b327b6a11000e78074803a601d0510cee9369e9e41f859ae93d581f3c0f0b03f081f041f7e074003ba22d180a3c0fbe67ae8219a00d4393d1ca486c1036201c901c5639d8942105a102d301cc40eec0eef03b88219dc7fc17190c74cf1942e702e7818540c2b074b03f1d1fa685a1045d9372d9dfc0fde443390f0c735e09ee07a7a3cf99e4219ca0b0d8f6990e488e4a4725a1b041b0c06c406ef837ac1c9e0de706fd0d720990237bb03d921ef114d604cc028821a419d5a1a4612568c765cec21c511c548e2b438b33bb471753c3c1f3c07de478581f840f820fbf03a01372d10b7009e0b424efe045d8219c9da8c3c3278233be01e5c0f3a26c343c683e801d081e1c0fcf03f303e1a6b0c2a4c0a982ebb1cec0ecac77fc3f2e12568c766768ae6bc73b087144715238ad0e2c8e2e4a1621b041b0c06c406c5836381b8e0dd606f3037dc1c2e0724070f036d81ba60e520379038580d8c4d0502710dec114cc0532064d2dfc44a341f101d0e0fda878d05c6431d336188cdc3a4d45cd02e6c17de0bf207ed227b8878639af2508267280f4c872447252392d2c3606c106c301b101bbe0deb07278379c1bf435c8264083d7d6f7607ba59382344d0d148cd20335019c00d080cd39c2f0400449522e180812040a0234024c812660730075983b1c1d940ed2076981d791d7e85a102d301d851d3c8a4a1ce110f0c9ca408bb1cd78219c13dc0eaa4753b39bc28684a1059f88ca9069d299ca0392239291c96961b0360836180d880ddf06f58393c1b760de7072b837e81c1e35c8264083abd73e0852c6d9f39d8438a238ad0e2c8e2e4a1621b040d880d8b06c70371c1bac0de606fb8385c0e480db606e9839480de40e160363137289a0a04e21bdd83abd6f60852c73e10a9302a63a5384f502a7c15240a97054d813e013e409ef04f983a9c1e7c4e13079b9074d0b4205a603ce136640ea80f3f07358219c84580f2f03b7338d41def38be080085c642aa02aa815560e7e26cb079a439b03ca91e6cca1061e181c910d820ddf06f59340c09f80f2b670b333e80a38324543cb21aa909980cd21ae1819c00d083ad808c304fc0795a14726e8c2f5c17be075420e9a24a90c7485a102d301e709bd88c87074501d181e2607c607d381fc41fd60498063f01f990eec8fd747a5a219c73b0c3c3038a21c590d820d8b06cb037980e4806f221f310f601ee4b7bb72a90f3f039b0e7610e288e2a438b21b041b0c0d8b06e3837980dec06f2073583cbc10ce076e592381e6927eac21b2692013f0702c0f3a077b92c141e548f364795ae280743a1e5a09ec781e9b92d08a716ee54e2858e762149450b29b8a8b470fc94d9c45f38e7610e288e2b471721b040d880d8e036b036d81ca406c626db22d1c3e0d361e6d9c316c121e2cee9b608b470fc1054687134d8226d6a2d1c3a0536ad168e1f86168e05a020fb23e780f840ebe03a083c2c1f7e0fbe4525047a07aee885b20e9bec9a6cc213e0168e3cce10cf0916167f362a0b8c863a66c92301c180d35a60800892a42762276d108c0458268f0817a1cd8400a6c422d1c7dfd360d168e3f1e1254849a073bb58da6c0a2d1c3af535fd149507da9ae8885b9af9330c08010b4702d0107d90f840ebe03a081f8083e83efa168e41f647cf01f081d7c074103f003c2c0fc207c103a04d398322307882e841b01275c1ff36645a1b040c54509e1d0c0f879a730c76456b21c010e048e06436081b101b160e4f071f01c99869c100515b48adb5870b2eda3b6335484fdca818593a15719a7433480cd40cd7066d019a019e606aa03410349c1a660d3e06858354a4a1c16983c350868278d33e9151e0a92644308f266770b3f21e3402787af334883f04168488ce3f6e12568c764529829580f5487c245a382cfc1f0e88f203100697d141eb9d84f180de6847901880509c2cfe680c316c121e32a1167741e3126f055117e411e8880dabf66664c2e186b54092b463b22b7889ae8a8f0298814c01934afde44a3217000cb80c0a030335e38479439987ff83c7d199c1e526f688a8f7025062004794450a67e02d1c7e75232899f61f46160ec92611e4cd6a16d507a618b732e60dac8db24360836380e280e4f072730c0a18d22a7e646416b899c084014495a154465b88e4f472921ca90d8206c406c701b581b0e06dc0a4d4cbea6699336599948e2e6664a36380d8c526a1ffe4c8c03f7333500b403f4a60ee6a3a1526054c054f847a15d763bf5036e3332842f6c3028ce22e3a0802892b438a238ad1c5c86c10362036380dac0db603630249d09288476047793e685f30786a5063a1da5f1332e852d0937877b216b077542a780aa22f91200b092a665605c6849521719943e222054ee131b00ce0867246690335c19e6067e06830344c1a7e06b4035f0342c0d4c4c7b05a7a2dec17168b6e05b792555126ec796447f822ac09001ea64d2b02e3c0989311a53bd087e18ec86c046c3a1b040d880e3b072920928935949a85d5a302d0aac31d9121f300623d01eb025c3818c86394168016d531e214950c6a1254a2204fa38a06c0ce086714669019a819e60cfa049ba239a504c1692622410011254ca1f11102a7700ce0867246690335c0cd00cf3033f034181a260d3f035a01af81a1606a605a7a2dec17168b6e24aaa2dbc8f2c8937424002cb814e408ff04558bec5102e9a5603010261c09a026da199cc2760b444c3e192307f893c0e9b19868106aa4669019c03c0e7f8a0b8c863a463b23ffc184e0614061501da80ff40b9205cb83bcd9794cbe7458508881167e067043392334819ae0d0f06898357817bc8f3e4270016880b4804f807ef27f891fa689d6022b040700f788520048792ff5293486c043612361d1b1486c106c301b101b1606d606fb81bd81b6c0e520379047a0200a1a0602492326914cd0ed618ec99fe0d05850b02c181a6d492f01b591b5c8daf4360836180d8806e806ef837ac1bf404e20d030326914cc05fe88214bce65f2016907e9c2d6897972f860894cca21e7cb32b25daa5268153c0520183781ef10c248c2642ff088818590067047a7a334809980a6b022b1a1283ff23338863284f81e7d4bc003ff23338149405ae11103295c0f78b1fc184e18498200231ad1ad68d6e46b7a334819ae0cda0334019c80d0d2dee6656149a0a16067f9834d2eb90ff44b771fef05c6431d2406d0e288e2b471721b040d880d8e036b01c841cac0db6072901b18200a4b8e430a030a81de687fe4635a47a029344b8706b5a35bd0f788cd2066d019a00d0cc28e96ec0c4625bb83bd91fac91e80a4d4b858495a148176d41e8196f89eb0454b014801ef6bedc5c258fb78d56416803f8426ed1374846144c3c22a82d22a18858912dc81dec85a28d23149a0a16214825b0c17190c74cb6602e8230d891640c6b45c5a312ca0ac18e9918e862602df0bb74635d2d7516541f7d21b48f7b8200224a996a20f7b5f6e21a111a168cd2066b819a019e60672942905a203dc30da0ff1410010b8c8fff055302a9c0aa80aaa0555839f81d740f0a07bf81f501f5c0fb243ed03ed810140b9302e603b99167e4af4257f22f5c960aca83080da3ee90e288e2a4715a38b90b4406c106c301b101b1c07d2436b037581bb60db60363047a029341eb0454d81520152d2c6e160f2c2653b8484e4669019c00d0804614231226ed13748798422901158088c098604cb83d1909d48c0f09e90401455b885dc685c2b5e1f3c8b4b02d082d1c1f748a4a09ac39d0a57d03e7916964a821f754a8307dd216880b4807d2657987d0854f134c8495231d926ca8a9b02a701520152c4a8b254d22c1c53b8484e4669019c019ce0684034701a78291e046142312239c0f308452022b022ac088c0f46449ba19e919ee866a033701a801aec4ac343602361d0d8206c406eb0394895568986027522fdc0bfc28c80ae9040145c72526842844ab942ae02b3c0828890e105ea1798200a2e390ad88ac602b10105108f04aaf44c3086a2555c82410840871443608d8f831d231d9136c89bb44cb831a814148a5b23d20191115fe865803008326909e891e521070dda8200aa770909c8cd20338011850f308456199583d192934422950a101570685c2b6a08780b0a183b0cc58184c861245fb81804819c2f9814944d960b8c8fff25042309c0ed4079203e603edc0fec07fa05c902e5c0ff8ca4e05a701ff994988b3f253682d187ef4159894d40b4a1fa72220420023ffc0ce08672652b8334819ae07bc43340342c1abc0bde04dda26e9130e081744cd128d87a7c3ffc0ce0867246690335c0cd00d0b06af02f79851d293117cd1a520b4c3f1e0e50ca0a0b3d0b8e651f9284165b88e4f472921b040d8807000715926085c721c910e4c86c106c581c501c0c49820d70946f93ef0b8e42908316c0a744a2c439221b040e282f3544d50bab85c73284165b887284729236180d8806f60378838ac09f80bab44d50a2b8200224a90d708d7346bb2334819ae066e03380335819ee04614a4781189437024de26b4a1a7843d1b3018ed0a2b57070c7282d307e286c30e1e852d32a882d349fa8495a31d91bac0e3b04e7a1849112e060647d90c7646ed0393dbc0c133008b06902168d23561c9e0e5a927504004495235c91ae68d7643350335c0cdc0cfe066b033dc126e847e048d2684d11be08ae102f063a463b219110cb04855464d218243bdad4ae0800892a64c09258d081208d20469811a8100e0406048d233b919de86784679233480cd40cd7066d027b80d20069a035501ac40d7006be0341034781a660d3e06b3819c80d50068614a38118908c28ea742e3218e908ac49aa05c5a16f80afc064442ba21938193e05fc0503813197d2418e918ec85b405b7015c415ce0b8703222196093220c9a4727a1b040e4848ca1ed321d590a4225d14757a29f8918e051142b08bb1c9cec30f80bfc0a660657a395d1b0c071e07250307d91940c6e430081d590c482fb1453f25d18200224a90c74844102210221c100c080b045fa19c10ce2867244f7033480cd40cd7034d034fc0d700d33069f0342c528e0aea45b7019110b7c058242c0218082b0c10010b8cc95744bd017285f3c89ee0f4c2342d19ae06720a47a685a49d827ba4aa42e1e41548881874a29dc0338219c50ce48cd203350335c0cd00cf3035c01a081a4e0d33069f0342c080085c64fa391ac08ed685d04f4ca20bc263427ba46ac31d919360b6e064d22e2d18ac0606053d02de83304781c7954100512568444044581cd01276093f04f712494919448d51ce50b860725a1b100dc40dfa04bb9235444408e724338219c519cc8a460669019a819b40668067981ae019f40d2f039b218e973ae8658032222db88f40852e12c902a396b9e39ca9190490245a30744831d22e18168c0e8703c4027b891ae872447252392d0d820d860362036cc1bbe0e1206f381c300e220dfa02c4059844440a9dc246a83d290ce08f5b63b5a33480c400a46046d8123019e6067e035c0d7b0164cc7960ef501911193616f291940f5b511031e0d0ce08a5a052d833485d8841e963fe019a0902320aa0c400a4618e70b460ec3063a45c5a2db80c8886020627029b832d42e39170c07244725a1b040d880712038a0393c1cb40e3e02e102ead181659be0c748b8702df0191114b6061c02fe0651820021719154e0554055502e7c1cf60eb7040702e4c0b98086605a301f4913dc0798449523ffc53b8484e4669019c00d080d2b034f01ab85f56846142312523c17bc09860229022ac08ac044604dd224dd1e8c8997033d219a81a0e06a003590134190ce0aff45c391e910ae88c9b22d982fdc151c8a6a2435a1b041bac0e3b0392013a9183e8a963bcf0c7646ed0393c3d6213d218ec8fff0300818110cb00a6e0547214b090aa8548027a237691bb686c106c3037580e50209109d50c7649a68bdb4183e935a42ff0bde0392424a919e60d3f242322dbc5d92093744558580849522e2d16fc2ec0449ba1120efec17191ffe05764a480aea820031ea51716844806a72353d1aa4a9dc4669019a819b40a860334033e819cc094a445fa11b9154410010c748fff0322250750d708d7246b9a22ac19a4066a066b819c00d4006b2066b08881117ec7cb427b0223c0ae20604440ba15802c041001125485c64679819f80d5406b8049ba22ac14e4244d234430845102ea4d403010223c0ba088bf42ad0262cee2424a90c74c7a423d4b1ee119a40670067701a3844408540054311f9119a68cd643350335c0d400cf606b9824dd0c8888ab065947cb8200224a90b8c863a63e485075126e8cb2033d233d90cd40cd7067581a801aae47cb422a0205d11be091a4483a3138143605d044c58502845fa15c42c1410010c7488ab045fa223c0ae20817447d8684d19fc86804335033681ae406a20322232c82c1424a90b8c863a4679819f80d340d3f035c024dd0c8888ab065909134160c85e20ac30b8b46a7233480cd00cf38f41092a431d22df80b7c50660800892a449ba2df850368b8b44478a771102e85405017092a42df02e2d16de09374455b2a6a34a892508ce008660b1982d3813dc469423b7214b02aa88a5f07b3a88813e8e06704338a19c973d28cd203350335c0cd00cf3033f034680d700cde067d034781a16255d0f97909f8f5351d1c8e3688db02e328881874a1f4714ee11c5c0ce086714339233480cd40cd70334033a819e60d3f035c01a081a4e0d33069f019e01a1646b0048d217418e9c09ba44cfc6c1820021719177e0bbb05df08a8908051af64440c3a50fa38a7700ce0867143392339919a4066a066b833680cd00cf3033f034181a1e0d13034a034fc0d6806b8035f0337819f40682069f0342c0d4c0d5e069787cbc8d7684e0213211c814b22244d213e41e08200217193d4c881742eb277c9160b1bc5147e0f7b4200224a90b8ca22061d287d1c53b806704338a19c919a4066a066b819a019e60d1a034801ae019f406820693834cc1a7c0d0b04fb11ac00ba09e9944cf026e9648884c6453f014d814dc082f049ba50744a541001125485c645c7218e918eca22061d287d1c53b806704338a19c919a4066a066b819a019e606b8067d01a081a4e0d33069f0342c8d6005d045dd07a65130c46c205d5a1c510d820de60509a188419348658032222db850362a214263224dd193e082f129521a8171d05c644cf01784178e090745bf1fad831d2fb7086803d3c463b82db85036bf3e0b8cb2f40c751633218c16368200224a90c74c6a10322216f817168b6f049ba22ac14e428171cf4a205d13151a7a16dc05fc544309ce83f305c64f4c87ba50ba085d605d782bb916dc0b6f14bd0b4e1fed0b4e0ffd0e760433466e877303b680e620e9e077783bcc0ee2077622c48ef68495233cc62187706122717da183c060a0306017c17d942e3965b886200727a39490d8206c406f301c900de20e2b0507a27e918b6063842f88bab876ba2d3874f427b9934c10051c9e86c106f30284d141e8837020a22138109e0b860727a1ca11ca486c106c301b101c2e0e5e037b038780de2460a2303827e97a6a333e1ffe45f32319a1b011b0e8d8a436081b101b1606d606f3037dc0e480e520379012498bea890f03308401465b80f7743fe03a4c1d9e0f1e07c983ec81fce07f807fda28de2c54100512568c764a4d050b02c2004944b79849780dac8dae46d7a1b041b0c06c406ef837ac0e1c0dbb06f381c301bf445f542a5118108c140c9a465b832d88c0e859c44870242c121e041444a3227e80a0c8a0f441d016320fcc31d90ca40ca60b290c76465b832d859f41005171c8c7642ae02ead0828890e22fb027e8141e8621058d83269196e2cea0c60cb668bde37b48b9305620ff98526828584a3a8bc2458422c42526910dc087603602bef1287206c119248ccac0e3441fd5fb9040162d8050b0400604944cff04978203606d646d7236bd0ad886c106c301b100ab80ddf038701c481bce0dfa020a21549121d16fa1ffe07fc074983b3c1e3c0f9307d903f9c0ff00ffb4663c58b8495a31d9170c45b6064d21884658e1390167d0c76465f832ec59f418e90ca00c9f0ae90b8e463b2526910dc087a02b502b480d8086c246c3a36290d8c86c106c301b101b160d8e036b037981bee0dcb038c036d81ca406f207170124943ae890f04fd0283d0c420c9a45d5a29e8197c0cbb2bd30a3e04b7827b8fbec50b0400619fe080d947f843d0bdd883e205f41001867f85db0c1a612d40a9304bb012e012e611e8575d836cd0db48db646dba1b710d820d8603620362c1b1c0d9a036b0371c1bac0de60380038381c2e07100719838ec1b960ddb037b0396c1b0e06f1037501ca88a1c0926442d85268573844e504f703ffc8a9a454b07fda2d2c7e343a6d16961d020800840145c7314550ba212fc229803c2c0fc207c107df83f291f8e0a3e20eaa2f5c0bcc0bca0517827e80a0c8986041b8bea83dd284144210a1b7a29722d2c7fb514b116963e6e18ec8b8605a581ff81fdc0f27056f1147c19348c0a05858184517eead46080286210509a20dc843684144228017f85e82af993cdb0b8e45d5a2e3918ec8bf302fd02fac60fc2e3918ec8fff04870243c123c331144fd0c3900a0c8a0f42640263c0c4209ee2274a17d817e605fa05fb03a3c1d960f1a07c783eb80fe40ff243fd017441fee8c1f426c0331c17d684f202b3066287a742e3918ec8bab62718c9a876ba2d2c3af513741e668fff02b1015b120361e7a1ffe0b4b07fda521915bc0b3327fd449c024921251121c090b0487913200aa48df7437e21b041b0c06c006ef8379e2374100518ec8a6a2259a1b041b2c0dd606f3010f9752288370378a284d0d88062106e98394819348a7a02710d1e03d04100512568c764360036cc0dd00ddf072781051128cc46e441501bd10d8806de03760dd010b740c9a453d01ea109c434786f9f092b463b21b591b5c8daf4360836180d8806c006d98377c0e1c071407278366c1b760de703860395c1bf40e0f071f0154988dc44790507ad85c13f48c9a453b02519841a85ba02ff0d7aa0fd42e3918ec8b8603108326917568cbb065f832f8167c8bcb35d3040144870243c082889fa0283213203d042e3918ec8bf302fd02fd81fee87e8620510f48886088f20310110e488a086d646d7236c90d820d8606c70377c1bce0e4e87b10401424921251121c44474360836581bcc32da087d040143600377c0828841c1d48a379d1bd48d8606c7039281c360c6f459b0b278549847a177ea0db346db21b040d880de60378c3d883d8214701e76c41046c3036b80dec0df6037e038781c94442207bb30d61c254243c18b60c6f620ca2a4c23d0ba1d46db3080027e4154934da8492453b014e811dc0478058f0dd71988c10050dc80dd704e9a13a11074132a0a58054c054790f4c0f60851c21fa03dd9121e0c5b21fd21b590d820ddf06f5813f1d0ec124911dc32c14360836580e490f9a73e0435807a72fb7117ae3245460fa1aa91c768cd20360819c01bb4434208c3040144878316c34da84924637a11e0163c043e42140213c0b3c8a2f59978e1f84790188018de8a0f462d89fa852f8f3b85eb8c915183e86aa438f233481b0c067006eb81189088c09d31e770a4a749b0d9661e0c250836b2ec550d82071473b10c764727879d5960c31d90924aeb4036b232690d820c5f658304014495a23b808f00946453b015491bee8dfa436081b100d801fef46d781051109e5266080086aa46aba1ab119a40cd70337019c019ec0cdb2111846185650b3e8200a2a680aa210054d05a393d1ca4aeb4436081b10121c06d606f30361c0de23a910829040042e321504150e14684d56076e00d708d7346690335c0d020d3706ab8cd8c648a09bb44dd30dcd1064098a193c0ace820021719102e84c6442502edc5674100110650096148c0a4a1dbf43587db93edc43422342d19a40cd706798343c1a260690035c034b809c10d260a420a4607b72fecc3d641001125486844685ae12c19a40cd70d56219a019e60672052d21bb8a4781189111ea1a212548a6b080e21330151c8a5a17b59fe9822909e785b9b79e82e3226ed137484c465b7040145c730c84137e89be4a0310cb10d8206c006e50d6a4360a041444d9220fc0bd415b20dac0e1703880125123d08973025c036d9662286c4038515ef8373237390d820d8b06d981b6023d0125253bd07d21495089e167e155b4f7107b803dbc2494212902c48858842c62185a27a80aa10b0a15bc1554599590b1d0cc2054a054d02a78200a8e4f4394239490d820d86036201b981bac070006ed838ac251eaf9a042d852744548096f04f71091485d48b4e074f03bbc1de67df61dae0ef647fb01ff853b822204fa3819c10ce286724669019a819ae06680679819f81a1e0d13069f81aa80d6806b8035f033e80d040d3e06858138084c807a8612d8ebb4288c8ac63cf1429218ed09ee858507ce45a70772877722d387f7c8a9015bc425903e703fbc1dae0ef647fb01ff81f36096e212d031d910cc07a059958a770444086704338a19c919a4066a066b819a019e6067e06878344c1a7e06aa035a01ae00d7c0cde067d01a081a7c0d0b0270051a03e8e426403d430a4461160c265839061283033070a12d830991c76871e471f21b041b0c06c406d9837681bbe071407278375c1bce0702213688b0584f6869a489a2805446f094a8200210050b8c8b8e42ac015701756841445dd010840ba0881744c50237c419c100518ec8a5f1d7681051158c1e7842a4029ea0ffc24a908ac18b84d2b068f916fc0a7e049baccd44a542fdd564c13e0aaa4331c169c0e9e077783bcc0ee2096f3efb0e9f45a7076c86cb308f03664a79026b48620842f0ede45a7a115884441a9a0e648b4a1d0d0e7664d30eef45a30fda836021b19288e06c106c704e92119c1b041b1607142aad05a01fad06c1211721c50a0641c013c60537684600eea45a30fcb85a501680775c1d890b401d8209f03cea16b453d2108c205e6498949a4285333642d730ed822a21b7845b84b49937a2a8866b819c8230c50d15ce42d5e0f5431d916a445e211b6cd6a65ea10061166251a14740a361ea50e4a4aee0a138727839681cae0dfa6c07063a4322216f97d8c4eec60fc299caa3c10050db48db646dba36180d880d8b06ed8361c0dd4bd260d9c06de2a8706c40de30c9a4310b5ec831086008378837b8ff6c114408f412aa1dd485a60fbd0b4779f10b8616173b151d82a1531d95c38b928588d8e03632b9c8a1607ff04006524a762aec160ce08ce64669033685d880d52171708923d0f05fc061b86518495219c119ccb9e946690336819e60d52049ba25685c5c1780302426cc83a484f81e670400601081dd1837a85410543851a1355839e90edc035d90cdc0cf720e0a118908c28416455109b642003046c64de205e167e402707e5216880b480fbe43ef305650d088d0a4685a1a1919a4066a066b8336819e60d1a034d034fc0d5406b8033a034781a4e0d5b035e019c81a5c06a806b78c91882d0092a431d306604f1b056a125485c6431d3062417168b7e049ba16f814b406444a44018680ba08c6b43131bb58200224a90b8c863a45c382dbc16dc09374322229c882e4840220b5a17190c748b8f061b015680ac20c6b42ee232c80ae02bfe11ce416c461b031ad0a088c4b13ef05c642e82cc2c0c04bec61254863a60ada131082b48b6f05b7024dd0c88b30b0539031ad0a022a3a811e2ec0171704004495218e98234412719230933913748997202a904d0102e86684669a335919a4066a066b81a041a560d4e06bb834a819ec0d7305c5a2df8126e85be0322214b80b8c948802e821319133c099b5f9f05c645c72267c099c099a02e823db91e8e84c405d981480121e053a81f9092a43552355d19a40cd703380353819ec0b8b45bf1895826702668539c7b08200410010b680b87202290359080440ea6087826e9648c8b6f50d1040042e322e39132e084602670211c1094099a04cf83db91e8e85200487814e881da05d0426202ecc1e6687ac452f823c815bc2ebb05d5a302c0c602f62436081b581c76216c57568c1f8495218e91fff037e0800892a431d23ffc136c9e99126722118108e084a04cd035590cd40cfe035001ac8160c8604465982dbcedf410010802892a4495a2e390c748c76604521aa91aac8d574356233480cd40cd70337019c01a4c0d2b0683835f81ae60cdb040ba20a8811a09b644dda7a64132e063405b782db8811e89374322227ec12ac32a7032c02a390cb48c9a4296018041e6685fe060fa38ed0e3c8e3e4360836180d8806c006d981ba01bb4071403720375c1b5e041448f402519121c08ee024922ead099405486215092a53c6863a8495218e9130e9e36080085c659230933913748997202a8205d0cd08cd3466b233480cd40cd70693034ac1acc0d6b0683835cc80e205d06036226780a403dba0b8c863a45c782dbc16dcca960b8c863a463b21741133c099b05e303db91e8e8c6b4487814e818640c9e030f2191113f606580ff7a3ccd193486c105332f2982e322e391314098702e821eb15f180f3345dd0267813360a5f07b723d1d0a742ebb175704004679a19e919ec8cd203350335c0d3c0d6606b581a800d640cd606ab8c918499c89ba60188205d082c7dfa080085c64423021281334099f02e822ed818d6aec7160d0c6605253c6d820023ffc082c098a41cb091717542319880320f6e429082d187d6a3efa802e0b461f7d04004495218e918ec8b2a1f64a1520152c0a4603d62fe147f668a87052d0296c1e66bfe24669019a019e606b8035f0bb10126e8644423f01960193485fe1ff8a1aa119ae067806858246911be05000e2e081785c5a16d0167e0b4a03ef230f8195e8e5746c301c781c940c1f4637218040c48196a080085c6467701a100d1c0d4e1f6e2ff48123488fe023f07750102e898704db29ced7d5c10010c748c7642380237c0a0004fe03ef226d916a404ce040ba334d19ac9dd443350335c0918069106b9814450c888624032c02dfc19348b8b461f017f80b683ea318dd04005d3aa6ab03b703f9e4669033b80d1c0d2b1fc622a3911be1468440ba35c9099c066a04db2b6a10d2209fe64890400434801ae028d00a8e434b234b90cd40cd7068f019e07f1888df02460205d099c09b644ff0a1f82002246911fc081744c3826d90a18140a12548a7e02a0829b80a6c0a6b07a3afc5c7ef40937459fbf6182002171919e6867a467b233480cd40cd7067701a100d1c0691066b0346c7db8a55d17da2bead177e05de04c38205d11fc091a44ff05128200224ad18ec8947046f025197e983f3b438a238a90d820d8603920396c4fca3ef8464d21ae119360cd20eea3f3f8200218e918ec8e3b4360839684fca0c9a464d819113ba806b84669033b80cf8091a5786af3682e322e390c748c765f8e233480d5406b803222326c0b700c9a462b018180b800c1f433022fdc1cb486c10392031b918640bab4328a2ee81af485d0466b813101a3e282a171c8cee048d214385878b6a20800892a46d9a1b691b6c86c106c301b101c760724072d838ac7dd20937446f02d280fbc8b521f7c21ae11ae68cd2066b833b80d1c0d2b066b0346c1234a7df447f309f831d231d90c888c9b02dc0326918ac060606372307d294e0c3205fb82e2d361e5212171c8cf3467b2334819ae068403470346c7db8a55d161e2fb4852d0296df6bc1719137689ba5851a1311c23418e918ec86844685a334819ae06b8176201aa00c888b8b432c016d03c06326a18ecbeb542a2014780a38051a1ed2a1dd10f588f6e454782d5c18b60a771910a326973b08c3f038a2a048637c27b87b4a8a6a054782a4c7c5239d81f55a586d16aef66e7d428dfa43620392c7b384d6a16a405ba09ad232bd41de392a171c8bab45dd0f8bd7c5685c645a501f7916a4143419b48eb6c26b4872447252392d0d820d860362036780dd00ddf0717839680dc80de703860395c1c1e3e4b5f33abed10bb03e3b07a3a13887cf63e63136d04014495a31d9132e04cc07b7229dc14ec0c9a44a3230f80b740caf4304844e50ac80414445d0b60c1126232e7c760f4742710f9510d088d0b4d562334819ae0a87035c01aa01e668c765b0a218806c2e0c9a42ff352b863b226ed13748986026603ccd1edc84e8453ba0918200217197c760f4757c2219c10ce48cd2066b819a00d540d0b02e82cc3d0b8c85d87c7536031e670c7645c30be110ce48cd70685826d9161684cc1b2c0be8c7b74f8ad169407de45a934ec83ba22d5ddad41c511c548e2b438b238b90d820d8603620362c1b1c0d9603680369c0dac0dba06e3837581bcc0df7037f0385c0e480e5606df8372c1bb60e1e072d836d81ba606f2070b01b187bc83deb45eb82f7c7be007745ecca2d48716e0f6e4799ad80c1e8e84cc04dd21a111a168cd2066b868490ce408a704550d69c23142d5c7aeebabe5bd381389e17cbdb40fbc8b4a03ba22d5c7aeea9e475ab3d3303ba2f7805edaf66617ae0f335ee30f66516a436031c5b83d1d1edc84cc04dd21a1119a40d0f06898684909c004ec42290180408cc88ce57b4acb3c5e1409ce5e4d092b463b23068169407de45a90d80c716e0f47427103db9099809d34274226e9112e044a03422342d3558894642652334819ae0a87053d8188019e606b8069701aa06a54326a33944d6a7b308db346db21b040d88072407158e7602c36b27105a901dd116941f7a7a628bd705ef8e7610e288e2a4715a1c591c5c86c106c301b101b160d8e06cd01b581b8e0dd606f3037dc0e480e5606e581bd81ba606f20363025bc7aec885b1ebc247a1e5acf2d516ae7ac27a7007de45a90f59c0ee8b56a08f40baed73ea3a631cd7814b013f407ac5bddbd40828f0f58c0aa4852c792904014495a31d90a983d525c4b2188009c28c6f462b0316c193489fa02ff0cbc9141cb2ec70e307ac427e0f4f8444085c64338219c50ce4b9e94669019a819ae0d1a0355034781a1609ba52aebd3687a3af1bdbf5c2a1c14b61f470f74a131041407a9a16243d3479f12f140ba10c5b145f0b57757d0b5715cd1eb09e7b81f7912de3d1e5e942216c796a8b570f541ed79e8f82d280ee88b5708f40c9c5762a3bf542963b49859fa9e4859f831d97a2687144360837dc0e4207240639a311d1954f3ea26b487244725a1b040d880dff070901c381cb40dfa0587824ad18ecbcfa4799a14c814cc0946464d231580b800b3b42ce2521809102b2a0aa4bb2b05a50774858902d48269a19ca09ad2d3b10e488e4a4725a1b041b0c06c406e501ba01bbe0deb072d0395c1bf40e0f1e5a01eb109f8051c04b78f2dc7982055257a20f35920420f3345c33caa8495224ad0c748f4742710f2941e66af8443382e7a519a40a5a052d833cc0d7009374322225580cb00946425339d78495a2e3918ec8f33429902998128c8c9a42e0052185d5c216c684408660ee93ca757a202e3918ec8b860799a2ead79520c9a46050d4e8585c2e1865e62c2e0aa48a5f1e67092a4495a3d1d78de8a6b053782ee80c580f6e571fa1459132e091216d42251919a409473bab0bd705f382f7c73b0851e038a238a91c5687164360836180d880d8b06cd0371c1bac0de606fb81c901cac0dcb037b0396c1b6c0dd3072901bc878e607ac5e388f1d113d6e9de6fd6e9de6be404e2712d04fc1d3b03d1d7142eeaa18ec89171dad03ef90b4007de5e1622f5c17ce0bdf1cec21c511c548e2b438b238b9285888bb04f701b041b0c06c406c5836380dac0dba06e3837581bcc0df206fb8385c0e480e5606e58376c0dec0e5b06db0374c1ca406f2070b01b1823d005881bd383d1d09c42f391e178baed7024052c03d6213f00a3837eb5dd9a29ac14cc2f271edd0a8f1bda0dec0799c2e18379c94341a762ec38573409ee1df78eff915263c144392239291c9686c106c301b101b660e4f06dd8395c1bf40e0f071f36cf863b231cd18e48620061f032ec19348e4f4729a1ca90d820d8b06c701b581b8e0dd6071d81ba80db80f335bd82eba82714baec77ea13564727a1ca90d820d8e06fb81b7175ac1c911c9686c10362036cc1bf4bad60a58054c05478ee382cce3bb80799a31d9170c0a5f053301eb10a383bd543922392d0d8206c407278383c19348b0b45ff0307d0c0c3bcd1e8f1356485e8613c0e508c1f47b7236181bb6ed8e18ec8b8603922392d0d8206c406e50377c1bd60e4f0707813f019348b0b422b02ff808c28c1f4ede830280cb8d476170c3ba24725a1b101c1ed6aa080284e11dd4810515b22084f042703d1d14540a6b1edd0401441b01070164e8592461f077a829a42e3926ac8c72485e8613c0e508e53460fa3db91b0c0d8b05d5a2fdc14d60ddb037502f4c1e8eaead50bd04f28200a31d90e288e2a4715a1c5922e686c106c301b101b160bf70304819580dac0df206fb8385c0e480ddb06db0374c1ca40e16064d231c970240588062b81eb11edcb7bb1db1a29ac1e8eaead50c902ff815e40aef020a2cd6d11e6164a35581db80ede811851e6684521d6c0272813ce3d1e18ec8b2a1d398eaf8762a3b2d429601530151e3b49438a2a7900d8207210392031cd1954311e2c36135a43922392d0d8206c406ef837ac1c24070e0727839681bf439f505878da4c1edc87ac5bdd827b874f01aac0edc076f408c28f335d6c0d7e47a3cecac7650ec16152611e8575d961b9d920baec0aa4b27f1bf53b0f54f20586c26b48724472521b041b0c06c006ef81be81c24070e06f382c3dd4cc1b591b6486c106c701c501c9c4d6a760cec16573886c046c3a1b190d8206c406c7038ed530c26cdd80c558c124e890e09ba135a9d6a8c9d02c363adb0799a1005171cbaea05d5a18b018e48724436081b000dd006fa070901c3809c40b0f750f0401441b81068275424ad13ac053c04a32eb8d17ee0bfe5d5b04014495a307d275c09df04e9ad1e0129e866e1bae8d860725135a820021330114e88e60e288e2a4715a1c591c5c86c106c301b101b160d8e06dd0371c1bac072406fb038781b6c0dd3070b01b1818e48b0f03163a8b85eb82f9c17be39d8438a238a91c568716471721b041b0c06c406c5836380dac0dba06e3837581bcc0df7037b037d81c3c0e5b06db0374c1ca406f2070b01b1823d00b0f0f58227b875008a8f1d45a10051256ba91020a221386eb88492429e10258200a20d8106e049242832243c4fd43ccd0802ba8502710dd7068f010520802892b429e0bd746e92251a5d76852c1cfa8da4c6f760f6e43d62e9d514d60f475afc8f338d56076e1851c2c4873840b4f46a5a1a9919a40cd70339022ec13dc04624230ae6bc1e8e88a7045535a78479014c074b0b9d8438a238ad0d8206c4036b037dc1b6c875e125699ca0a060586c2730124a5d7639d809ad2586c1c9691e842fb04014495a2d1c0b4c05a11ce8211101114088b039a039f80e8c081a040f83a190e6487445cf1826cc7430b9d8438a238a90e2c86c106c30362c1b2c06d606e3837581bcc0df703920372c1bb606f603790e86c73f6854c04bb010f83580862004790283d42d827ea18b6090f0a2d0a8f05498ded0d604672826b49bce4a0601c911c948e4b439321b041b0c06c406c5837281bb40ddf06f581b901bae0dfa0366010f912ec39fb454786b0111e415e142492289c4fd415490a5839f5039d2146873e06afe18b6090f028b21249141613f214d632b2426606ab028d089ba595d8d7383382339919a40cda035c034bcd53427ac1cde873650088e76026b487245ceba1b0414f4060665bb143a171d0c764392239290d820d8607278375ccfe424a90c74b8ff45af816c01e260fa7024c031e818fc077643f323f5d13dce6fa17ce19ca0a1a0586dac7c26cc117639af1cbfa14700a3407ae47b92188018b6090f1ca9a31bd15260a76724b0b8e5cc922f7c175687144715238ad0e2c8e2e4a1621b041b0c06c406c5836380dac0dba06fb8385c1cac0dcb06ed8396c1b6c0dd30729038580d8c11e86f4f19ca09ad2c9d02c36072447252392d23d006c106c301b101b3c06e806ed0393c1cb40e5706fd0383db11410011e96b95745eb817b8648a99ca09ad21aa90d58940c0b0d81c911c948e4b4669019b823d006c106c301b100ce0068e06a70359819b60ddf06f3837e808c4846145c5a30ec6b9008a7054381eb9102e898704158a0a9c990e54c1ee48a6b72390c5b04878e4f10e488e4a4725a39393d5086c106c301b101b1c06c006d98377c1bd60e120386037e81b6411e8028b2e04827e42e3918e48bdf05d5a38a928588d8606e581bd85e7228be171c8a6a05498e4701ee48a76062d8243c724a38b746392394917bebd4612568724472721b041b1c0db306d90251911dc124a099809ba5ae181a111a168d0e46690335c0cdc0cea06878344c0d2006b40339034ec080085c6423121185114e08174240820b8144c84e00567218a10bc0bf8e171cb5b71b9f22f5c17be0bab438a238a91c568716471721b041b0c06c406c5836381b3406d606dd0371c1bac0de606fb838381c2e071a071d81c840e480e5606df8372c1bb606f606fb038781cb60db606e9839480de40e1603630de0170500eeb476d03b9813dc38841c40013881dbcb8a645350e2dc0ee084cc04dd21a1135588cd2068d01a4071720edf44fb018800a20862418df0a5b052d38b2863b229dc18b60c9a461f0c6f8495218e90ee0b84a43422334819e606b8049ba191112ac06580a7d3896027e03b7d714238a00ee10c5b660f092a4535813307094b7eb43422296819a40cf317e01a128495a31d90c400c6f462b0316c193489fa1979814c465e48a0e42a92252c11ec2f440228067ec4c9c8afd0a3406201aa707708200a24ad18ecb86743100d7c918de854c062b0316c193489fa197922839129608f604c302519082889bb4f74a255808420684466935a7831d231d909f80edf43b72d80d1526054c1c1d01dc1709486844685a334819ae06b80354051a070961aac452d829680c88aec4032c02e2d193485b43c090536708505c65851a26e956560cdb44cf019b80d5817420d088d0b46690335c0ce40461423121151ad3c100108028c5b0515a1459132e04d4047d026e96b8604144342220a819a40817466f82afc08a8212e23d0142c5ab50de9c09c437e5429602a3c702404fc04f70e05870268788477d2c3c16edc0a6b1dff051c1bddaddb87adce005c04c10050c4008f210eb812490b10084e0593a107020a413f00f300f2b47952dfad14d60f365bb707968495a31d914be0a660299013f0193489465bf881f481e948f5b5bf5a29ac0f70890a656b0c5602e00242c18de8492458f0b3b8200276e0355809bb44dd2261d885c15496f6837b004f70dec51dee07980495a31d9170c37cb04a3223b80924b7404487816e816e6053e4300032f8161618460f2c9e074c5001330ec4c100512568c76453d8242c12ce04b2064d2124919360c3e023c010510850136145fbb7b9828d014707a943ca90c749b0d1a33a301c3224188011e432c718df0f364200ad1e0082884ca0427013a109248bfe04771cea8495a31d96f3a0552453d014f01934894642dd023b9ba04100512568c7645478864808288836020e012496f1405880593a16490c6c06540ef503269128c86065e71092b463b2d80c1216090f02708251909b00a6717ee8c9a877523f2d161e11e80f58227b86eda852c05478da4c09f80f5a428e0ddc56bf21e6a0f48b76e19558f6f8487b2b58200a31d90aa4b7561bae01051106c083702492242c121e053e44fd0322818ac050606238c6f8200a243808500b3a42cf2316d975c24ad18ec8a7a029e014e81934894644fd0d88c0802892b43cd2bd746e8604925ba02213812a42ee70829092b44758253cf3541005433812aa170c3722438a238ad1c5cb0f2436081b101b1c06d6070701c901b6c0e5203630dca41dd48fcb48f407ac15734d6aa339411734ef383bad6ad40f3645ff2b6a9add8db381f9687880775a1f4869d8940c0b3386f39573409ee1b88247a1123e091e06d9abad0a074db990a58370809ab2392d0d880e0f05c335aa8727a1ca11ca4872a4d8201b041b0c06c406c701ee11c2e071003920376c1c8e070a036e0146818e68c72485e842400b100620060fa18c91eb68bba161a03cd928d00bfe19590afa47a542e186db88e4f4360838380e4810bd060fa3cd917fc2c2e170c13564392239291c9686c106c301b101b660dbb072b837e81c1e36631617161b1b0ea47a064e836471b2404d690e488e4a4725a39392ac686c106c301b101b1c2b9a1ae681ba01bbe0704070901c380e380e5a06cd836ec0dc80dd706f3837cc0e0c070c072b837e81c1e0db20271015b86d14b5c8078702c3c0f4889ee022b011850ce0867246690335c0d540d0b19228da4c64420f6f428d013304dd424ad18ec8a8f0298014c46bd08946464d2242c9c9c24ad171c8c7645c30d93d69d88b0b5b2b0d98d151e366f060fa77b435720c9a460722dc814ce062c05e78b60c128c889f0485815f10b3c858e09250b8e463b2cd6d0cac0af20577823b819348bab4249216491666521a12568c7642a92d96019348cbe053d8307d128c8af202bd330385b9030f97ebc2ff86ca404e85a3c04ca863b229983572326a1e1c07a447ad227b808ac051c19f084618b0d0e4f85c72d90d1c9e86c1226f092b45c304d690e488e4a4725a558d0d820d8603620ae681b3c06e806ed01c101cb40dbb06ff01c181cae0dfa07078d8880f3490195afca2c2d151e053c05ff025195f2acae608eccbca170c34ec5b0182c2d09c2d7721dd4b4ec49ad2392d0d880e0f6bbd092b453d829dd155c100512568c7645478d81c19348a7b04a32225c2f6a840c1a3c022e8465c17f833f684e8422504ca8495a31d96bf28a8f053d014f019348946461f017f8aa3c24ad18ec8552429902998128ca7e519350c7643100d7b00aa4b5e842989eb18495a2a3d16ec7b6811ec165212568c7642a9214c00a62bbce08028912059f2bb9908544d76170c08bb6b55102105c7231d9183e8bfb05d5a32690c580a7a03302bd1d39ca05c0116d0a6a052f85528200217190aa80aaa0555935983100875d11e4329c05479ed283342336d19a4066e034201ab0648a26ea1aaecd8e0d8094340360844e07e5c2f9c6b448b861acf03ba969d894340ce504d691c9686c407078d68c15bc2c2e171c9ffd137d04004495219a019e6c3c66b06d4c21f968eeb4a1a0ae70de74d6551c568e2e4362036381b6c06c608f40ae70d38c586c23d035914b0d06c095ce0558d938cae7023d06f2e0800892a42200110408840887049b01cf81d1c35810e8105841973b30185a381d09167e0b8e5a9ea2f7c175687144715238ad1c5c86c106c301b101b1c0e0e071d838781ca406c6056f027b86a9ad5a6573450b2170c05a602d081cc51d0e942c55cd02c2c08c086704338a33480cd40d13069f834f86a940611431d231d917ee057645b7019110cb00c9a42ff0e6b862d8c6f835c233480ce022fe0c748c764300816050b048abe02df0191119360c9a430307779121e7b3a69d89434056f353985ff0c1f82d301cc5379cab9a05c302c2d0b420e0f59400e87976a0d47022e6166719c50c1f9a8f863a8495218e91936064442df02e2d0b680b6f0657a24dd0a589e2219360a6641d933071edd0401463b2d41469e086c1038a06bc91c94872646c30362c0dc8070c071b03738137eb0f4030022659187c0cab020f020fc2ca431d9170c1ddb02ff031c935e487144715a1b040d8806e606fb838381b6c0e5204dfa326909cc0cbb02a92bd10585c1c90672e8c3e18e70917621b30ed045d826cc0802892b463b225bc13dc33b51a16ad24516bc05b205b383a2c1d8e078a07c581f501fcc07f61a6181f810b4c05a1077721fb167e2061259f921b041c2e07240639a18801ebc851c19ed0105108f0041c0b2505660a4d03bb90a3c34b843608d2ed67e2d2e60c24b3f205a307ec871d81c90184c86124639a31c917ee0601031003d79444084004338219c50ce48cd203350335c0cd00cf306830343c1a2606b8066f034f81a1606a606af0138028d00b4603f62316c1ee6b27012d7a7d1c08049df2691c8eb318950ea78495a31d968a085661a3b2294c14ac0a57024f0ce510b4215e107c52cfc4184c86124e2a03cbd17fc34780e76a7148e75410050834bcea625430f217f1030990c248bf7030083cdc20423390077b839ac64d20f3a079f03ca9361a1e07422b051a00ce086714a6b833480cd40668033f0343c1a260d3f035a01af834640d3e02700695865b08ab315dd344c4a4d01f0862543cce6880312a18790c9445fc40c264309242f51c948d86071b0d0cd9c8c24ad094007c25a1aa1b040e283068471fa362c1b8c0dfb28a706e106fb94538495a31d96670849c181f3022856304149a018d0986740b39d048b8c4a861b8ce320acc342147598ce59122e6f3a68348e7717f1018493bce96f302d30731993481698682a07721895076e8495a31d9379c8a5302950295814ae078207bf81f180f9007cc024f012800c8c0c920d2fa5784ed9431d916bc064c074583b1c0f140f8b03ea03f980fec064819ea81f810b4207ec59f88cfbc3094cfb05c7438ed66ce38fa171cb3e7436081c380e280bab45e702f3caf6c1c9018e6862007af214704440867043392334819ae066803550342d9b1c10843ce89ea6433926c61595c1005171cb08b03092c23d0d82070003920c2f115b68ada4639a31c91c54871642ae02f3c0c400d8606c5810510dec0e3a072381bc8085808570563030390c6484fc029d0a2a8200a216c10ce086619d021f811ddcb08b03092c23d0d8206d6038001c9015b68ada4639a15700b200414442ba16e99ce8c370379c1dd212568c7642950295809400c926707071a0c01075e42d30e9e99c8a1f090b4c1dca6254ce32080085c642aa02aa88ac41db90b4c3cce171c90bd45d5a1c990bd00d8b06e709be8200a2e390f84b36c1834218490e288e2a4360836180e000724037b0391c15b68ada463921570179e04144563010b010aecdaa5fc4b06f0f850a2a0c6506d0436921b040d8807140725935a820021719648a2b2b04ddabf304dd43f1d0b4c3bce27c831da12568c7642d902d9c1ebc862064f9092b463b2294c14ac07aa431015df85c7231d90c2c061807b32cd0918e6b33b452f8392913268d860dc90b8e463b218581eccafa24aee8c738aee8a0e8310031cd2bba142261e4166760d10a4a649b0400423702378102e899a4545048a16750d8e1bdf097605ad0cc58467c361d54e2bb4a2ac8c1a608028b5a198b0233d119c8897198ea10a810a408b210640ada8200a24ad0828b31157692257c153c7ae60da086d2436081b100d80c1ae0802926e125709bb44dd22629885c217d7c1c17190c7486aa035c32ef8200a28ad0a2c8856135f08ee09552813167530fa176a0cbe50d8206d0071d8c405419451b61b660e4f1880abdeca36c20dc4c9c186997842fed966414c4187e283e186c0644462505d0841f89968ef51eb28495a31d9197e09670a7d07144715a38b90d8206c406c701b401b6c06c6176a310186ed09e799648c7684cd85d0841b8a13826b0a2f8200219a01a26081744cd09da8271225190dd48d8b1b6f0bfe044d0bdf0308c14c57b74236c4a542ffd7b74332c0cc8326a0aa48a0f428a09fa85c722ead5e6e2faa12568db306ef837ac128c84fc5ef30cd706abb245844f0be59432688eb0abd0dcb037b0bce4515429ac09980a8e4d56026e91a56aee3648b0a6b026606ab04dd416d84a5414d97ec429c84adcbf58322428c8147c32a01daf281318e5051a028e03abd0eac84014495a2d6c0c4008f20a1a031cd0e488e4a472721b041b0c0d8e06d9838481bce070c06d9047a00924890a048781218128c8588020a214c03db42c9e3394135a43620e4b8a142f628639a2c991c948d860e190bc70ba1326b4224103e85253271871f21b101c960b5726b50a6b5fc7092a423121185111cc43208900b6f0aed092a431d21498149c0a4f029401cf01d64075a03c081ef81f160f8e07c783e581f2e092f063d831fc15bcc8ba133408a70230a77bc4ebcbf8861e406125893146d82d7322285ad0526856dc85c038041b192014c3ea09f03cba337e171a624a171a616a171a0b8c8cc705a702a390ee28d2b434b234b90a4405200669019a819ae0f5343da219a00d540d1e06858940c2b88c28e117631fb451901468147c051e028e01ed11f36877147a9a3339907c526986e424ad18b6090f05ab831c90e488e4b472721b040d880d8e06d9837e81b6411e802492154908ecbe0a167e31fe03e0a1684168e07c447c32316c121e08f2063921c911c9c86c106c7036cc1b64baba63f831110f890c5b6263312d03e222cfc63d28cce054f040151f368e5242d202d38169606c407c321dc50f828d870a4d1a0b85c30c7680f828b4705a5816981e5c8f8647cda1dc509f00a4a0ce50c4a956ba4d6a080085c647ff8c5fd171e31bd420107fa90ce0867143392339919a4066a066b833681a7e06b10341034781a160d2f128182a39454485c4042502118133480fe080085c658d5219c10ce28ce64669019a819b40668069f034bc102e8a8e44478c4bd0ab40b8a02eb0aee82002118908c28f2e4447813e0102e86684669a33480cd40681034201a381a560ceb068381a441ad42503054723d4d45448cc704cb83e6d0c500a46022b02e390f4284d04288a120516940f864ce502ead26b4862c02b10302c3fc81c92080085c645c72c51c62c0046244478205d0cd08cdb4669019b80d020684069581ab0151c85d0466382ee83d328f9b42632c2cc0f688521062d831c90e4886c1038a0bab8200217191ffe06704338a19c919cc8cd203350335c19b406680355034f80d600d0b06978205d0ba08a8e444787a6517140bfa04190aee82e327fa90ce0867246732334819ae0cda069f81aa81a160d2f02e822a39133e05c404dd22ef817760454160d0f864a1a311286392a778f5442628111e7ba61654312302d087c198790bf880c2490194f051de782f702f682e84c47d19cc8cda0697b11682002118908c2888f022a0205d0cd08cd2069582a390cc20cc718888f9b98868771859f86135168c309d0ee3149a379d08ab126f099a102f04e8427521389088c0c0b027a2114845f4251914f6326a0802892b57a2051ac119e88ce57e5094683602361d0d8206c4071d83948a36c4f355fcc26fe61b431da5ed8205e0f1807900d5622a785c721b010d8c86c106c7038ec0e480e2e085e06128200a20fc11de141a080293cd44dfa263c0858105218ecb0ce438a238ad0d8206c4071d81c901ca406124613231cd18e48ca7219b0b8e58632392d0e4c86c406c5838f81c0c4f3218e490bd18612739830942e39616e2b6a171c8c764639ac2d863942e390e000724056d231c917a42eae187e4d460bbc0bbf0a2105c643342334d19b68cd20335019b80d08068e034881ab04a0605d044cf026e90bbc1442080089ba44dda1338130e205e19a4344e14943077379d0401437301c00137c8adb456d210b0a3841b010d8c86c106c7038b89f1c1b000e2810bd4a4fb069871da8675837c31d9170c2fe20309230993bce8724472521b041b0c0714072781c300e22146d0ef682c99195616f2288e526a1c7686c1036005275837c18180bfc2a7a19350e3b471f21b040d8807140381051c8200c24ad18ec86124613242f50e488e4a4725a1c990d820d8603620362c1b660ddf06f581be81bfe0e12038701c480e380e4f036a01b901bce070c071b01b881bf40e061814ac09028ac149d0a4d0514c3bda1019081082519607a8c8a0c01040145c7231d9170c0c9a42e10303919560bce02f402f3c5b06041444c9821385db80b3e027e01620145cbf9e171c8ada49fe051fc179e2b2e171c8ab75f39092b45c7231d9288e2fe20309230993bce872447252392d0e4c86c106c301b101b160db306ef81be81c24070e038a01c701c9e06d403720379c0e180dfa070302519203210210ef683269181c8656065582f380bd00bcf0ef982b5915b4855c128e0526813262fee02a92bd8812bcbfae12568a7604b3827e8167c0a0e02c40772859341005171c898f28b104cc09d911550b33a4ed17b4c16b0d8241800308c18182794371c1bcc09931427086e28730a6f09a10bfb195f05c642e82131014bc0a8e429c029b8268418e90c888a7336cb098717da85d0844b022c820a436cd27760db6436e21b101b1c0e2b03952fbf84550937880d946d8374037690ac41b010d8c86c106c7038ec1c5c101b184d099f102f05c647ffa7e397b50b8e831d21ae00d7c065a0c89079403b6149a87ffa80983342336d19a4066e034201ab17cec7a642e8429dc64d42e3918ec8616030c0a0f84f722a784f724ce85d5a2f3c56b45158a4942e3913a6901e09c5089e09550c76444f02dd85f12326a1ca486c406c38526827724f2616962ea8429107ac90cc8be051b0c0dd206ebaf3b822b046182190817853b0946863b21bf00e3c0552465f0c1f823321c811b1c369a1214145a26c8326a1ba6138a1c768e3e436081b100d800db306d78ae70a4c42dc8ae1c2d48ce54223849bc255c49bc2ead0e288e2b436081b101c760e520802861186ef837ac145e8518451f84fc85c7231d90bfc0bab438a238ad0d8206c406fb83948200a122519351a631757092b46d988558080286c0037403768082884e139cb06e806ed013844f3c24ad12e404ba128d0db346dba1b041b160dd60375013884e9c20dc4e7cbb78200c12c4330478c0719c23f840bc377c1bd604fc1457092b429902519116604f1427a2271809c80c165ddf05fe072b0caf8d968a2b8200a24ad18ec841a04630225c10fc8abb04a3223dc109c135d064d2299826a005524274214f02714265c1336099e07a3a3db918b6053a14570a5a05b7822484a54100512568c764310031bd18ac0c5b064d227e80a620a0f42a92283911ec047a04c9a21f9128c85fe0427010980850096726c30946464d231580b801982125684664459825190a64055244ef09cf88028552841b84ea86e5037ac135e28be19a41aaa080285164517214e8109e26be0c3419120a60047a142709274c22902985c7231d917e605fa0c21040144391a6083602361d0d8c86c10362036381c760e520717101985b782db9762418e91ffe0cb20c09092a431d233cc0d704e8a125484624230a1120095824de0e288e2b436081b101bee0db608f405528727a1ca90d820d8e036b01b7023d0124a58442ea617542169816963bda1f948b4e0ee904014495a2e3918ec8b860633033385cc486c043612361d1b1486c64360836180d880d8b06c7036581b740e170388038ec0e42072406d58376c1c3c0e26072d836d81ba60e52070b038b82042144b552f01849529e054e02a402a58148c05210ff9a21f910fe8836020e01068118e04f444f3a17a817a604e14637217f82cde8c47464d2a60d093804aa42e0a12280b18167a5b440fc707cf03c2c0fc207c103a001d781f7e077444b702d28168c07de47df210051366051e16ca0b9080f588a460ce504d690e4886c10374037681c9e294f020a210713944b6d85bda09ee5c71052117092672826b484fc439221b046efc10010802863a463b2b74d09882e0d4669019c00d08068e16d42265c1e6685fe16f5a32690c580658053d0b5880828882a170d2296c0c888d73466b833583d8a205e0800a503427d0b8481edc84ce050b076e040bc1484145699ca09ad2a0486f5c17190c748c76468d01ae028d02df74335034280d2c09bb45d70b7f80c88865856210b6e052d81945151c8d7a52aea335c68fc18e918ec86bc0799a17f819348658032222db814b6a05217740f3345c7231d90bfc0bab464d21c511c548e2b4ce5229e80d820d860362014841b2c0e3b06e58376c1ba6061254a78136010fe88c709e905c642e821aa91aae8cd2066b819c01a9c0d7706b9851a04440863a463b22a181e6685fe064d2196014f40c56032222db8171686514a53a30c81cb4a81218dd0e4f4394239490d820d860362036580e480ddb071584d690a901e6d045d887f87ff81a100d5c09b644dd213105ef416980b420b470775a1cc40eec0eda03b883bcc1dde0ee6074f03ba95b00860603048a9e96c848624200c100518ec9021464d21c5119560ca703608385c5b06041444278109954841005106c041c0b29040145c7231d95a968dda46eda37790d820d8606c58385c0e480e2a039401cb826ac8a3202a4029180a420edf43b822ead0c580c6e46538b5880828882a168b2d608200a10a11b4c1005171c8c764415020d808381350064d2196018ac0660463722de818640bab45dd0b0ed0a8c0a861648a334965ac100518ecac31569484d343394135a43092586c0e488e4a4725a231c119406c106c301b100dd00e120727839680e18071106fd0a53c08288836020e04d4019348a7a02a92279d55aa138608028a3202a701520152c05240523014843cda0edf43b82105110540836020e010685a2c2cd050652d07820021719151613a04679a33d919a40cd70342033581aae2b2b040ba1741099cacb2125485c656682393d0e5086c106c3036e81c76072406e581849118e04f444cb813611774062c0637230c859ae05d043552355d19a40cd706a7035dc19ec0d730a340b38817168b7e02df024dd14b4b36e1254892b42da02dbc0954093744ab0946831d2b2d50c888b870ca305ee055901310592685dc4685219a86adc1719171c863a463b2b20058ca8546054301db90bfc0bab464d22ee80c580658165321b041cb4066045bd0b2d519a406aa035c0b2450ba0861c0c89040042e3218e90d080d4e05c5a2db80c888d73466b833581aae081742e821339649c17190c748e3b03920184918dc88c70619013d1132e2c91466901a101aee2c9302e82355d19ae0d7346dd05ee026204dc8200217190c748668035501ae0102e85d0432222afc0bdc0ab205b701945159c86bc4335069c8495a2e3918ec8714471521b041b0c0dba070b838ec0e480dab06e58387826a00612464d2a045118e0c56024e012a909e88c6e424501630272a1362171c8c76562d03269194e135045d5a1c310c580d8607250c6e82e322e390c748658062b0b1050d8207240637230c817568bba161a0b0ed28d0064445c38296c0ca28d77435e233480cd406aa06852b7b85c7239680cc08b7a161da2ee85d5c18e958681468032222db817169049572b05c6435c2adfc6b9c2e18584685480292079b410fe8d9646cba1b040d8807140707838f816164082170cad8612568b8e463b22e18122e2b974727a1ca11ca4872a4360836180d880d8e036b036e81bcc0df707070385c0e20071a071d81c840e480ddb06c381bc40e140e2b036e047a057342be046670292818e4ab1b46538a9e9175686004304831680c5809fa02c40afa416ee0c47452f815490a780946423b012a9139c141a0802892b55d101051106c041c024924ff909386d1e12de2bd207e383e781e1607e103e081d000ebc0fbf07e52331c0b4809ee543304014495a1719171c85a105a581fc11fdc0ed707dd03c9c1d360f9b03ff03fd813dc2ba443308152815340a9e0304079b40828882a041b820d80924890f0485827e81ef68946428301468128e0f67543402ead177405d055c7217b809881ee944559f1e8d7521824810410051256884e0f36a12490a7844020802843a430f0401421a010e020a440141176adea0b8c86aa035c0174128d02b2b4ef80b8b8495217191f948fee076b83ee81e4e0e9b07cd81ff81fec0f67449ba33cd19ec8cd2066b81a101aae2b2b0ba1096f158d2168416960b4715b903fb81d36adc214942b2556d52b2515b30adb11494adaa1dae0f9b56ad0b8608aa8184956baad6e170c0f0e4793a1e211494134d0ce504d690c248e4b43622ad685c30ab650e2886c107070b0b87dd01ff81fec09ee15950a770444086704338a19c919a4066a066b81aa80d700d3e069d051a00f4085c645c7218e918ec85fe05d5a32691774065802e8219110bdc0ab205b702b390ae88afa171705c6428e0acac0ba09ea644cf82f684dd417b931642e180e2886c10707038ecd74c31d90c0c1021464d21c51194e05fe036081c900f408a4a18e70c7647cf03c2c0fc207c103a001d781f7e2b0e4303032690bfc3cce55e60612471da1c791c7c8e3f4360836180d880d8b06d98377c0e280de706d78392c1bf611e8156c83f29198e05a402d1027b83fc487de556d0fbe85c30ab5d0d880daf037881bd01c560e4b156c83f29198e05a402d101f791f7c8b0b470721c210d820d8b06d9837ec23d009ee0ff121489569431d9149442ce170c0e0f16170b8e42990a60c5d5c31d911e421d74547814e814f409fa064d2329c507ca9cd0802841c0569815a05572872847292a9e91b0c06c402a5018201bb60d870f3684148200a401455600414436021b190d820d8e071daa708200a213c109c042615532408555200e2b4b1b21b11552ca9f8309431d9170c0dd303770389c529e8c0b03030408519348e2a42ff0361809c20e1e0723813c50a74053c03188170859f431d90c0c1021464d21c511c548e2b4653817f80d820d86036201c901bb60dd30639a13840a9013c61c7686c10374037694a7c2e391c9e8e52436081b101c760e2b203f29bb54df0d874eef9005871710208200224a953882a63422081108110e0742445fa2da80ce290450aed29ca04f72a5a8392039481c5c052428970462444781121278ca9511d7e85a405a503b5d54163a7a0800892a431d2a770542e0f8607e783f4c1e1c07d01110219c10ce286724673233480cd40cd7066d019a019e6067e068301ae019bc0d270699834f81a1606a606af034bc28d02a1907eb2a82c1dd4851e05a307d1c54428b6f05b7024dd0c8888ab053909134151c881753be0a5e820022e2d15dc857654a3a15f80ab408323d310a3e02d11f7d85b50a7a40c7485a405a50168053feaa0b0f4583bbc1db40ef353f5149a452501b011b0e86c648aa81b040d880d8e0392039481c5c899e0c748fba07fb01ff81e4e22204338219c519a4066a035c033e81a7c146805c5a7d1c0b7c28264577219110a5c0b13129505a405a5061351f36a9de0ee307144715a1b040d88072407291ed78a4d229289d44100112548d4e46a92334819b4066806798339808c4846144478112011560454049ba1e040f7c205e199c1005472921b101b0e149a2ab707e654e0a3338f6e47b713d1a85a00a4d2292827503f5e1254863a45890a1691c768e3e436081b100d800db30374037680e280e4f072585268293a145608108401412de294f0a23220a853208b5f02d883a281d8c0fa703bb227b80a3c27600230a19c50ce4866a066b834cc1a7c0d0b14a3857494c3a1ef80ee2a8fb04f702d381f36a63d139c8f5394c2239ec1d6ea51a13dca5fe1256894649ff282002c4410011254863a463b2a3ec52b8294644690234c1d940ed2074f2246919dc8cef433c233c919a4066a066b833680d700d33069f019c80d5006860a3401185528e0ea742ff032690cb025cd0c890400449521104110e04624338a19c90cd40cd70699834f81a16294715d70401463b2213c084c1e6d44f3229e8412213864e2a171a125685c6547d8a4741dde0ee6076d03bcc51f28b6f04f70251c0890222044a3219c10ce286724673214f019a4066a066b833683cda06aa035c034cc1a7c0d0b035303548288c9468057722e2d10540b7b055b22d3d176e7cde5100291644f708a9d1a168cd7033926888495aa3e5128e044805b7825190a781e6d0a23220a8080085c65435233480cd00817422a022fd0ce2866a0699834f815dc8ab645db82ebc13dc7ba6146413564549092a42e3218e91ffe28d642e70190017240b97031f03bcd13dc22204338219c919a40cd7067981a681a7e06b1068583578126e8604045582df8160c840047ff82d38168c0bde02b0a21284dd424a9513a28b054400a32513dc222043382334819e60d3f049ba22ad440ca31d434c5de0a0ec10010802892a4338219c519a4066a0334033cc0cfc06aa035c034f8126e946804558a06d489a0817441507a18082884e14707092a431d231d91dde0ee604f7088810ce08cd2067981ae0126e9468140da2db80c888658064d217f83b741001111e288f077783b9813dc22204338233480cd006b8040ba51a008a87c7a0800892a54400a1f513dc22204338233480cd00cf3069f8205d126e845405bf153384f702d384d027b7a1254a86e422a0a1a919a40cf3033f01ae0502e89374a34091340a80095a0a79a22082002205d0cd08cd20338027b911041001125486aa46aba1ab119a40cd70337019c019ec0cdb0230a24dd114c205e453c284f4585052751b0e86c64362036381ca40e2e080290208200a25bc5058854a0802a182018360e4f4394239490d820d86036201c001c2e071006cf8376c1b0e070a071582b593cda14560a23220d812568b8e50d882ead0b1005ea09ff213d1093822da49c88c66128e09ce4457e09ee4fb1092a540d824dd19e68cd2033801a781a9c08bf42bb215f85c5c2df811560b8b4a7908bf8495233cc499e77060c3819460e1c86c10e490401438a29fe90d82083606d388f78457023ecee0c1a100d5c1e9905ef09bb84952171919be0cf30355024dd0ba088ae047d81580133e212e12568c76438a238a91c5687164360836180d880d8b070b81c401cb60db607290385827fc8946464d216210a7805c0030314a082e822f790d548cd20d5d0a5a046f02a3912348502450b89f782b885808200224a90c74a76413dd216c00b620e8a076303c4c0fe20fea063f01dd90f5ca7c742012751820023ffc4ec604614338233480cd00d3f03588205d0b00858242b00604820029ed9100c263d0e7104004495217190c74a76142010201c0808088f0231219c10ce286724673233480cd40cd7066d019a019e60d06035501ae019bc0d27069f0342c0d4c0d5e069789df01ea60f5f076fa1ec828d0278702e827a6510640aee45b782db8126e8644452f029c854741719171e055a04c5020cd15dc89b6423702db809a08a5e356d092a42e323ffc130e1e9904db226ed09a08bde42e402e480ab408334577211c411be0b6e03b886ad93e5e0937453f02d3d090077061f4e9a064ec28ec64ec1262b4e4b04004495217190c748b5f02d883c4c08a808174334233480d080d32034f09c542ba4261c11be274d0447846282e3219c10ce286724669019a819ae0d060355034780cf00d0b048d27a64136c89bb42e821341175c050c0a090401463b229180c400c73439221b041bb407140727840844e5014464427810983cda910f4d7f0401441b820d934ac1001125485c6537089c51088208870231219c50ce4866a066b834cc1a7c0d0b0575a8ea855b410011254a6be43c0824b80ee28f5345230188018e68724436081c501c5e0e4f08108184915a426f24338219c50ce48cd203350335c0cd006740341019e01a160817447502469108e8a8a08008b8e463b2118508a80f2e440ba17f80cd08bab464d233480c540681034202f59132e8a8a0800892a463b2102411a408d3074f21d5912348a460310033bd0cf08cf24639a19a819ae0cda039221a080ce406860360811851bb4071407278114845448ea748108265c0bfc04f4453d0c9a8200210051254863a5344219c10ce286724673233480cd40cd7066d019a019e6067e035c034cc1a7c06bc068583548454e0817421085119106e0836134a83d7c1dbe87b20a34011504ab2a44d05c5a16f816fc06444297093785c3029180c400c734725236181bce070c03888284d26a00594429805bc8231211850890092a5110222ac3f148a9e0800892a42e322e3918ec8fff05538155015540e7b075b81ef80fac07da05c9817301dcc91e505a301f494c8c88ab132801189089009374679a19e919a4066a034201a780d5c06a002ba22f78283a8b8704dd2196015fe8997064d218040e508e5250d8a36180d8896ca125486704338a33480cd40cf3069f024dd15d684a40ae904614338219c519a4066a069f834f80b008b870ae904004495217194c5684410443811890ce2867243350335c1a660d3e068582bad156c8baf026209bb8200224a90b8ca60e44bd01d400f02078c03c8017281db4a2a74f4c21a111a148d0b4455833480cd40cd7067981ae019f40d33069f019c80d5009374a341e418200224a9171c863a463b295344b9488d20469811a81d940ed2074f2246919dc8cef433c233c919a4066a066b833680d2006b8068f034cc1a7c0d67033901aa00d0c14680230a3a9d0bfc25d1453f0296c0c888658064d2393d0e508e5245a301b041b0c06c403b0a1c900e300e2b10d8a2ead26b4860905690148422728eaf44cb8a1f8503a93fc4a060c3b45b702e2d0afc15d2080085c6431d23ffc4b668bef02fc01720172c22204338219c919a40cd70334034fc1a160d5e040ba2f7808a809ba4425058192d7a220856901c601c5644ea080086704338a19c919cc8cd203350335c19b40668066f833cc0cfc0d1a069f81aa80d6206b8068f034cc1a7c06bc068581a981abc0d2f06a90205d4b22960a11bc78261254863a453f0296c14b409374453096100c888b7f04ada23ec11fe2d3e1de688fb342704004495217190c748fff12b6a185018560b9205cb818f81de68a0745ef0181008a808de04dd224dd10940b7e160d05c64a3402a394aba05d044cf826e917760bbe022a0956410968b0645958b4f85b70780849bc13104a0689b6450b09f782e3218e908a8244d05a302e2d3e8e05be057721911156c85da0ca3092a431d229380a500eb207c703e5818f60771528d010010b8c8b8e463b2118508a4045407972205d0bfc0668466da33480cdc0684034701ab04a0605d045dd02ead0e288e2a4715a1b041b0c06c403920372c1bb60e52064d2181814f41e6d027a213610a420c5718e505240a2394568200217190ce086714339233480cd40cd703340337c0d540d1e06b38342c102e84541281830ec0ba08a0744cf815800918212e0b8c84c4050322eb84ddc1719156c8bb702ed0a068200217190c748aa7055501f580fb40574432224e5034f410011254863a4322276e00d708d76440ba33480cdc0670067b87fac230c9355198e054607cd83c9c1d360ff607f703ee81dae07fe0a3421ae119a4067044411ee04999040044952237c11bc0817447d893782e327cd44ddc2e3918ec9636459508b6c0c248ad21215091102aa885fe1249229e819348e4f472921b040d880e2b05d5a2ee80800840142e327b783dc422c1524a08f0513dc22a402da08c6d48da8b4e046d820d81f360ff6076b81ff8288c9f470210811893d4c86704338a131019a4066a0f74a19a019bc0baf041988178398a2d3874dc100512568b8e463b217f848e08dda46eda1bb91bbc86c106c301b101b1606f806fb81b681c540728071901cb817568c9a51b4818b8290c944645eb21700106c09aa04a3291b5149677aa3cda14464415246a870b81c840c44165208009ede0f7108b0513dc22a4118da2d381f360e9b07fb03b5c0ffc1f470231219c10ce28cd20335019a019e6067e035c03378102e9f2f122688f8117748f061254863a4a2002dbc16dc09374322229c811f6256e18ec886f0a2b21b091b0e86c646c301b101b1c0d9f06ed81c601ba60e520717090c90bfc20a33fe70b8e4270890b83ffa13ca171c853c045b07ff44f3427ec136604014495a2e3918eca31511fb232ac0cac0ca702ff089a90b288836023d05119109e084e021308ff0128c853c0f36a37691bb686ee46ef21b041b0c06c406c58371c1bcc06f00715038c80dc0099305d5a2f590c600b3204fd012d10a9c283a0db48db746c30362c1bb606ea221104014495a31d947ca8836023d0511947d68a7a029e0832c64d42e393cdaa36906eda36181c542eae4738059442da08ea047881ede0f71027b8454805c645c728f0546368b9605cb82e3c169c0bab47cd83a6c1dae0e2a4fa38361808c48ddb0338a79b40cd414464699834f81054559617741ede0f710171913dc22a4118da2d381f360e9b07fb03b5c0ffc1f470231219c10ce286724669019a819ae06aa069f0342c0ba08aee45db82ebc4ddc31d9151e0548029d029e819348e4f472921b040d880de603789ed28200a31d9186423814547815200a740a7a064d2393d0e508e524360836180d880de6038d0376c0de2060044fd01419106e09c70a232213c084c279a08028b8e463b28da817568e2a4715a38b91b0c06c406c70376c1ca406c60f3683269082886580415236c832222db8328c1001467a18ea46ca8401463b2213c421479b618ec9446441508d001934872846c301c6008009ede0f71027b84548231b45a703e6c1d360ff6076b81ff83e8e04624338219c50ce48cd203350335c0cd0068206858205d45448997026702f590c603dee0800863a432c027b845481ede0f7108c6d169c0f9b074d83fd81dae07fe0fa3811890ce086714339233480cd40cd7033401ae00ce80682035e019e01a160817432228a8916dc08470328a24690a5c23aa0e620771077783bcc1d3c1f7d1ded04014495a2e3918ec8e17470d2386d0d8206c406c701b001b540db306ed0377c0e1c071407178393c1cb406de071b837a845cc0c9a453d079b408288837041b010680c008a5f05d5a18b8290c8bd642e0026a8128c89fa0245014191424859e42a701630255424ad171c8c76432b0329c0bfc0bab515ea15200a74053c45570c0b03030182445a88e17436081c50810c1005171c8c765161a32ac194e0bab42ca21c511c5c88360360836380e0006c6056b210a020a431d94362326a1dbe8b4e1ecf051c028f0edf8200a385d1c3686c106c701b000dd00dda06ef837a809c21e6d02792105113540837041b027e85094251913f4047a141f0454102f040042e3225ed0f1c28f80a3c3bda0b8c89ba44db21760263431d9170c086e0a4d210f00d8086c246c3a36290d8c86c106c301b101b160d8e036b037dc1c2e0710038d01c840e480d9f06ed838780e300e5b06db0374c1ca40e160717047a0200a1021030922b4844cc05881133889a819348a7a1136a16f111dc1dea4593a1488311416450b2488f20c450c7646558329c2c8c2928a25c31d944320c9a453d0875c436c8a3202900124014941ff34317052190c440bd645bd01651132e05b404f70892d0f020f1303c603c9d198e096f441d0400511ba3a281d8c0fa707f721eb912de0cc705c5a35390d50958d46690335c08a8066806858205d130e26da12de222b4495218e9149c0a4f07cda331c17168a8e46a9a19b834c48879198c0cc7054383a6c1fec0fba076b81ff81ef69ab60230a1150f3a41719441c8b9a074703b290e8c24ad171c8c7646558329c0bfc0bab42ca2138411dc215642c1040044952171918ec8c9a453d0875c436c8a320248029283fe68bba0a43218b80c440b7a05eb21651132e05b405c5a35391a9e86a846a9233480cd40cd7066d034180d540d1e069f0342c1adc0ce60230a110843c621e0455382aa82ba410010b8c897a136d040044952171943a288d20769010181dae9f8b0ead092b4291023c80aa48492429813988200224a91256a1b6424807fcd290c862205bd017000b28894642da0251c17168d4e46a92334819b40668067983398126e8461423122298111e205e0aa48b8e45d5a180113948582171c8e4f472921b040d8807000715a19f86c30728864d22ead34c6394a171c8e3b471f21b040d880714038102ead0ac42b5a0d821b0208340492442704148303029e8183e8552471fa362c6fdc15b82be4100518ec884f0213079b509e286060270a299864d4213c084c13c6086c10521ca4326a18ec8db30727847a029328c9a46d7a29e80d880dfa0aa50d8e0e550bfe09c30bab42b220bf8495a11e042dc890b04a32113816e612aa0d82071428f1092642a7049182900243c4934157008f0056c456da12452806859a0593a16490b74188a12568b8e42792279d17a608b644b30242c59f41384279480cc200c14f04a3431d9170c06d6038d038ec41b409264a4ca249d183e860042c701b6909700c8a06c3038781c4c05c216750b8e438021c051c0c9ec14360836181b16054e054f015200a4006c006cf036cc1b9406e806ed01c501c9e0e5a036401b60424a8ac604870832108b420bf175704014495a10510ab804780248a242c116c0946508c213854116089b084104f14d5e1ccf8a7a21c013d8286c1054f01c50b0cc291cf60c1c010d820714072784014a3c4376d0ddc8d86036201ca01c64828a0802892b45c7231d9170c0bab460582f5909e8862e042901168193485c204a3217f8167485ba060fa2c6c2b781c7a1b0c395e17568c0b183f06444657a16f8b08c100528581406400905623fe70bfa15dd092b45c7215b10b1c0bab42cf22ce918160bd304b304f4863b21b581c76149944932307d0db486dc42c7017f81b0c0d8e070f01ca84142167a128c872a46c706dc8495a1c011c0c86c106c5836cc0db009464477049184d58302cf73c24ad18ec87144715238ad0d820d860362036680dac0dc706eb01c001c3c0db60729012450ad888ee02c70251908a004ca059d213a90b80824609a40bd643170c9a82e3218e908a804614338233481a7e06aa035c017410c88856002df018085834307d0bfc326a171c84204364236180e024982171c8c7645d5a158818161857060fa17f8138e0c9a4e67a1700a434100518ec8d8f036b036e81b8e0700070b81c401c7607211032281a40828847802ae012450ad8859a0593a16490ca8188a171c86c646c7038b824c2132a0802892b463b23ffc407c041443612361d1b0c06c406cf8376c1cb60db6072907fcd17740c0b060fa17f8193486580a4322de80b8008b604a32279d11dc09cb0255216d017168d4e4669034fc0d620604160d047802ae010810922856c444d816689ff4100533fc142c0947a80990d8206d6070b81c402932927546db225cc0d880d870385057bc20a41005171c86c024c504014495a2e390aac0aae073f81f450ad88700470321b041b160db3036c047a00928892744771398863b21c511c548e2b4360836180d880dd606ed8394833f60c9a43031b4b820a21b011b0e86c1036201b581b6c526609a42eae0dcc8dce4a32a1b041b1609730360036cc0db07ac2171c86c646c7038b85d5c377c1bd604fc1455098e082908a6126f045408c3063a453f0296c144c8c4b0c8906c107178bd682e3218e9147c1f7d430a030a818560b9205cb818f00c7c07b24fe4a10c03da6866846690339c0d1c0d6b0635a13680a088a06452d08e78200224a91ffe1fac42010223c130e04624338219c519a4066a067981a681a7e06b1068f034f80d60056103020141117f40418023882bb9126e8b8704558b06820027c8108a80fff0a6b811850ce086714669019a80cfc0d3f0358819d01a3c0d33069f01ac00c080ab605fd07e5116de044815dd04004495224dd11ce0b7e0503a2c1914fc042434271f870ba10684449ba3348679c1719171e04c405ed830d8136e85044635a28682684261cfaac10010b8c863a4fa387d203e8c04624338219c50ce48cd203350335c0cd00d3f035501ad00d040d3e06b38342c1adc1f374faa81319102e8b8f05ed82ed817660bb7022a026e918d68aee42670212818a68b8706590b068200217190c74898a0419017410bd809ba45e3031ad0c3c864e05b70aee8f7c092a8f92840082e3211890ce0867246690335c0cd006aa068587cd13e6e84c402e8217b0133e26ea0b8c9ee94f4c9ee382002205d3d4c898705ed9ee98200224a908a808ab040ba7a99126e898702ad011c4419c223c08901f070f8f21150102e9dee3ce904004495218e92b1a14d70230a24dd0ce08b7e066902e2d0cd0067e069f81ae00ae20b6e040ba16090b0086444212032ccd09c24a90b8c842e0f69a117819a6958d0a6b819a8126e8d36035002df8171685712b5b04300f69a19a119ac8cd2066b819c00cf80d32034f0353819ec0d730230222acf2141189363226ee10b484f4436521b1037742f6c2e843c9d169c3b6a1fdc8b4e0eed0fba45a70ee683f3216907f741005107c083f14270c764639a31c9187e44fe299e100213f4283e3bde1182171684562b1b04004495211081cdc90231ce705c6431d22fb80bf015d20800842e04db22118230c1c011c0c86c106c581b001b6606d808f41eb083602361d0d8206c4036b036d823d0249e14ce32be0c0c326a0802892b4493a12511216090e04a3223ac20a41c9125e2558e080085c64f3a219c10ce48cd2066b819a00d540d0b040ba1741130e1e890b8d05c647ff8219808c28672466b8342c1abc09bb44db22efc5ef41f9916941dda0fa08b4a1dcd09bb45df89b68239094a82e322e390c748c7645fb817f819348bab432c02ee80c8885d045b70156857742e3915b4901e3cdb0c5f1935040044952118908c2888f0224022ac804c1005084c084f09e904ca09d5040044952219c10cc0430077983b981dde0eda040ba19a119a68cd6466da33480cd40cd70337019c00cf806840693034ac1a64069e06a5835381ab40d6b0675833f80d2206a006bf033d81ae606ac0a34078cc126e8b6f022402e2d08c085c6431d216f80afc06444575215d90a5c0bb20a66094a84952125816fc78be0d821c521716863a45b502db80c888a720f13822ac230411780ae40ae702b88256d3c1a05c6477b258cc147c090645472312c14bc865a4f0981741186c04c405ed85dc82e322678177605104635a27fc4dbc3198169e85960b0113640e490448129506c10e0104624230a223cc50430f80bfc32be14e41912195e8b264533814c447bc10010b8c86704338a33480cd406aa069f0174115542baa125684ae0258055289c70d0b881f8d138dbe067085c7231d9187c40521256894e04a98552863b231cd18e490bd461f019701c568c9a43620e52863b219780cb82cfa0e48872643608362c0d8007143b8b0cf3126f092a431d2335919ae0cf606b9824dd0c888a5a05371db88495a23dd093804a804a5938f86e714928419a19c50cd4337a12548cf3033f0684c49bc3399356c8cda0663034bc547419a119ac8cd2066b834ac1ae66a9a0a381c4407b52735838b61d4e4ec402b7808028b8e4797a73a939da86c106c301b001b240dda038a01bf00e020e4a020a22ead0aa48c7346392739417a40bd3048d816400f44856c042d229ac099807c242290219c08c2903f342504014e2a076083ad0041448009d518ebd842f51c948d86037203cbd17fc73e20e288e2b436081b101b340dc7070581c901c140c73458f8164009941d6c45ff04e8844f815b80af8860915ef0b8e45c3075450e288e2a4360836180e000e0e038d038ec0e481cea0723831cd18e4859005e7018c90c000c264585a2b182b6442f51c948d863a6f1ce242108749138a81d30085ea1c911c948e4b472721b041b0c06c406c7038480dc8070c071f036c8124c890e02c4074d839da3cbe1e5e97b545ff030990af00af30b250b8e438a238a90d820d86036b01c901c8e0926463922438179c18ca080085c64e8121c511c5486c106c301b580e480ddb07238249918e49ce5047d024380c4807a24319229ac09980bba051321a410d228cd2033501a1019a60d56040ba17410860098a136d0b8e4797a2ead39ee8bfe060fa1c791b0c06e406eb81328274473a90d820dda0e7281e8939da8d86072504d6830803e2a1b3606e406eb9ce786cd0371c1bac04502f6b146e1c7d040144f3a214c27941005082886c0436121b190d820d8606c701b580e480dab07171c468200a103008f01c4e0e2d87169394073321b3c0dda045b09e7849522e391e5e8bfe0e5a02ead396a90bd4605871c11c9c87a242240363808ac0a6b026605a101b6414d70493224dd11f4684e395c184a080287144e37a1b04107e0dd6139f040145c722ead3942883f04e7a37591bae86c106c3036a81b5c0e4a388d0b86392b040145c722e18088c083b0797a2ff838de0bab4e38018493906872447252392d0e4c8e4e4360836180d880d8b06c7038480e1807110707838181b6415ef16170b8e463924d6817a60f8a4e3da1b041c2e71e21bb404f20c2007a2836b01c40124c93fe448b216211b568d861c27060938c50714471521b041b0c06d6070b81c400e480dab049324ff918e48b36122d102003d1229ac099804560b091a12826709b6827c0f2f8200a307d1e5e9c5404e9a20e8274437591bae86c106c301c501c9442f61c768e3e436081b101b54071406d78392c26b40916124d0b8e4df0a2a7c37ee84780e100613d0e488e4a4725a39390d820d860362036381bd60e12036401b901bae070c0388838d81c7c0db204932243c0b101bfd0e110307d17568c5a02f40a2b8e03a7028200c10050e28871643608362c1b1e06d606e3837580e000e0e070b81c400e340e3b070b02499121e05880dfe87011380e89cf45ff020fc9ff426480c008aba08410b8606132274c2bde0992021022ae8585c10051076059249ff22bcc15ec309a37d887144360836681b8e0dd6026503cbd305c84e845ff04508200a2e39309e8724436081b001bd60414424301459292a28aa08029bd80c27a1c911c9c86c106c701b001b646f4608028714471721b041b1c06d603630249d09288486283d1afe0de5a3a68d2dc2e3918ec9bad45f9817e81d2405d1064785bcc18e49bbe060fa13e079dc38ed1c7c86c10362036cc1c8c0daf0a4c869b431941a111a148cd20335034681a3c09f7140d0cd21a5704014495a69b90888088a044581cf00e8c074803a602068103e093f0d9b01ce9368a14dd0a060599c124e84944479039c914661b4709ab21c911c948e4b439321b041b0c06c406c5836a81b940dda0387038bc1cb406e406eb81b481bf40e0f06e70245936f69b1a35890cd20cd1063a463b232690cb00c560db2218040c0c0e6f4535827b812de04560811a344d0d148cd20335034ac1ae4146803222296c54742e3918ec8b860da8227c8137e93cd44658307d0c248bab44cb217a817fc04e602a9232fc0b388b0b42c7056c8d8d0184920489b4a44d7229e84f3c2f59166e182c0e6d0e4f4b0d1825863b21c511c548e2b4360836180d8806d60392036ac1ca409274639a31c922ec245a18ec9b040d9621c510d8207240639a31c9187c0c571935140c0c27a249d0928872447252243c11e406c106c3037281bbe0deb0389039681bae04fc0d8ba13e039b419c919ae342e18ec9ac545c3029dc18ae0a2b4d8286c1cd654353d0cd41af20d7094f046690223c0ce018a008c30606060509af8d330b8e8727a39490d8206c40392038acc27c100512568a9302a602a7c09701a9f42220222c1d240e9a040d1ae885c7231c926ac8e4f45d5a1b0417a606e6279b0b860585861284d986b7d0e2886c106e3837580e480c7343101ac08a0606a950e488e4a4360836181bbe0deb03890393c1cb406e406eb86b0c0e749ac6462b86b25121e0b86094981704330424990a2c88f209f90c76464d267ec39b4142813f415e10bda87368737a279d09e28c0b09b1060006050c1f85c72307d18142eae0c74867046732334819b406b80697851a00c888a6e151d06844685a334819ae06b80697051a0547431cd26ac86200727a1b04305c1cda171c8c764d2d85bcc23d08db346db21b710d8206c406c7038ec1c56072a09ab22fcc0bf4307e1ffe0ffa03a501f281fe416f30d42869b934ec47a208028c7642a88199019960c9a4727a39490e5486c10362036380dac0d87036e14de86db21b710d880d8e07159613838a24f810d824f4a27ea52ee12568927424a21218121408ee0a13094684d30bab8525014887b3c1b10715c1e0118b63c4a10d4105212568c76452982958af142e3918ec861603bd25bcc639c24a90b8c863a45b702dbc2b8414400322224dd180e065a4d09a2c1909dc8b2f34850cfb06bd855784a54146814d62a3a143c0bc718a50b7e0537979682e3218e9342489db42f08301c0ba0864442fe02db817168afb0aed040044952223c08900817449ba2df814de095b44239a1282002150428d086b846b9235cd0d748cd203350335c19b406700345033581a24046142302223c09c00817421109d785bf095b86878344cb3f4662830ce2d3e0800885e0218881782a884978802c68150d248cd71a2d090f33f3101c4d00213810d22866a0d1104cc05358a1f838024bc4a73432690bfc0a6613a70c5f053b814590aa48a5f09f904560ac68535c33ba19cc4715238ad33940d8603620372c0dec0e1e072d836d81ca4198b0495224ad0c748c764c338669c5a7c10010a82146846b9235cd0d7494f043350335c19b4088f0345033581a2404e0040ba26684ebc66f932f466f618ec87144715a45cd0d8206c403920394818e48c73462b10b185ed95c48cc618a38495224ad0c748c764380238190d820d8b06d9837281bd6070e0727839680db0198c03a7052641dec84560ac68535c10cc04614338233481a1e0d13035c062e109c00b7a05bf016f820380937432223ded128e0c9b04a32326914f60912062f85218167c8a2f456309af866382d3808ac158d0a6b86605085c04614338233482b0462e2080095820c5c233480ce004614218159a863304d690e488e4a4725a1c991c9c86c106c301b101b160d8e0360036481b6606e806ef81be80e1c071207178393c0dc80dd706f3838d81cae06e206fd038f81c0c0db20947a2c2830de18f10ca6865451cf40eb307bf98a3863b2646819348658328f063a463b21f300c7c191a064d23158320e1943027118e18495224ad0c748b86073f01d301276093f022b0563429ae186705a7a245c10cc09770230a19c10ce287364669019a81a1e0d13035c062e119f404e0032222e1c16fc101c049ba1ce90a5c0448053b825290aa488de052f8e7285c7231d919140c9b061f02ead177405620316015b10ab0055c0c8521cc01cfc074c31f904014495a2e18c75c1001125488d2046981cc02dd40456074f2147810cc154408c3063a422b0563429ae188d4217011850ce08cd2035c04e64c5c424ad170c093a049f05b8412ee54ba082898b104a32170814ce05ba059f232bd10ac0609227304014495a2e39175685620605015b117ac8c1f42ae01801082898b1042b01358128c859e44fd063250a640b1b02c70283c094c5ed608028c764c600326918140bd6460fa215820f8180218ec8b8606450299c0b840552459f2244c29f419f81a26069a069f81ae00d7c14682bb7092b45c7231d909100b3e44af0259812ce05c0042d21549193485e8032b0c1f8200a2e393128498a0800892a44550229c102e8668466b2334819ae0670067b0411823142e3908420ac602b62156017568bba0200217190c7484560ac68535c30ce0b4f4433011850ce086714669019a80cd00d13035501ad00d7006be069f0205d0ba094680a65a223c170e05be0577217f0322424ad171c8c7645b302d9c175685620316059c84952352d0d4c8cd2066b8344c0d6806b8035f019c828d014cb423022df8823433fd19ae1a4a08028e3b471f21b040d8806c003810472c20a42e39303831ca1f0c85a00f890f0e42d0078887ef216807e9c1f490b401f42080284944493a23ac090c105216f604560ac68535c305e8a6f0b4683da918b40c72439221b041bd60a2b428b2265c11f45e5a2d5a24aa1b8e0dd62f6b0b8e45d5a1328139e89d2454781824b37c2e391c9e87284360836180e480dab06392245918b42eae0802962f458505b2d122e16ea0b0e860291c9e8e52439521b040d880d8e036b0361c0db85bae171c8c764bb821b041b3406d606e3837581bee0e17038805ed112d40a9302a6047a112e606da46db236dd1b0c06c406c5838981cb6070a0375059a82bde04e2022805f350b440ed707cd83ee81e4e07fe05bd811582b1a07a04a6b8273d13a6860902ff02ead09948c9a4479019600cc089264b45a317811f40a6f07bda256d09985a120ec207f043e203f780fa40788022b05634198e0a3e0a6b856082b228b8b466902db816de15c20693034ac151c8a5e479b227ec0994273e09288927423c023c811dc08fa022805e540ec207f043e203f780fa407880ba8a25bc08ac158d06638509929ae048603dc2133014d61582049522e2d16de09374b42095b863b216881dae0f9b07dd03c9c0ffc096f0a66a2dec08ac158d0a6b85ddd1b6e942646c5812180dd40f7b42710133014d604ca0b420273d2d0a0a660b45a196064d424ad18ec89464b7e812c019348a660aa504014360036cc0dd0071c08f4013882ea285a2076b83e6c1f740f2703ff025bc299a8b7b022b0563429ae17594362036bca6f431d91bf40e3e0b7e832690bfc0c1f4b970c0e83b081fc10f880fde03e901e2012de04560ac68331c147c14d70ac1024a91256959145c5a33480b680b6f0ae1019c01a56093745472118112ac052c02230251911dc04944255236b91b0c36ee171c8c7642d103b5c1f360fba079381ff812de14cd45bd811582b1a14d70b8a2157008f0056c424a22f3c1b5e8c1f4362017f81bf416fd193504014495a31d9082893f946d7236bd1b0c06c406cd81b901bae0e5706fd05bf4193485fe05330274d09d0845044a90570c265424ad0cb0168b44ab029bc128c853202a9229dc2d1a3dee08028724472721b041b1c06c006d9836c823d0537a2864140c0b6e84d590e4886c106d985b8423d052e60802892b446b0235c4934100512568b8e4727a1ca90d820d8e039201b7018e48c7345d5a2f480ad88590024a2249911ae47a212548b8e44b7858d918cc166145a303a780ee20ee6077983b6816f604560ac681db929ae16670b54a393d0d820724063922ead18b407704266029ac2d081685049ba5a2d16de066217170b8e463b22e1826ac8724472521b041b0c06e80389039681b360dd7072b813881756967d4304817f8193486580b45a255814de05c10b37a29dc0ee084cc0b4216858495224dd283a044805c5a53c0a34412004adc33f90d00866a066d01a201a2e04e013af092b45c7231d9183e8bcf0605015b11934855c061f0299813a68caf44a90450863b2307d0bfc0c9a431506608495a2e1812bc17061c768e3e436081b101c9e0e4b26ad04004495218e90ec20eeb43e203f780fa407880433011582b1a04614a6b819c10ce28cd20335019a019be0d0f068981ad00d7006be067d051a029968b8702df02df809c00644449ba14b80890094a4246011b8102e899a0425a2bf84ed458cc1dd68b4e0fe10b4602d10ef683b122d1874fc1005171c93fc056da2b690ab80bab45e7818491c768e3e436081b100d800e4f07258105126ac076242d1076c86d9a1b0489c42c1c28f055720e8885a01d0d0fce42d007ec83951356881f846082da0b8b86d9a50990d82090e24b5040145c7247a10970097306d9a1b691b6c86c106c301b100dac0e1703880364c1b3e0e1e06c381c2808b815ef020a22438158c085a4493215b10b1c14950b3d04780a0189268495a31d916cc0b670b3909ae17ad0f2f2b99051e051f014700ee487ce43d52188011e40c734507a39291b0c379e1254863a45c5a2dbc16dc15c2049ba191112b68c07032d213b9160c8b2e02f215c58a87a2ca82a5c1561448b8558c26b45702133415860bd817420c4232be14de0538283b096f03d02331c2b743caa1b0c0e57195f092a431d211581e7415ae45af816c01d140ec6078983e9c2b1a2e2e1cd656aa0b04858042f00561820023a9c1dee0798079703cf829ae15820ac68564519a40670023021185111e042e040ba334d19ac866a066b833ac19fc068a06b995018675019f81a2606b82a03040046a72354919a40cda03340339808c084614447810b840bc24a90b8c863a45c382df80b7c093742240118129e006704338a191119a4066a02970343c1a2606aa035e0522009c005d046030266c4ed424a90c748a4e05278a8e855b0aee881a06c0872724d8c9bec25bc2aaa155d0edd058a0ca30b4a0f350b07251f155845a702d287eb43ba90b483bda0e4c4d6a2aa4076e45a707a08a190537426b4947f439221838182e06c10727839681e6e551a0b7432be0edc8f2e2a8514411235045109550866079f03ca908ac046143382339919a40cda069f81ae01aa41534479d14a78a97a17190c748bef02fc05828a3414b88200a24ad171c88d6046b82368127c151c074fa2d380ed8935a439221b040e1c0bab4316015882cf42e3918ec8b86024a21b590d82070e038902ead0ac40b3a42cf232e82e14100512569503446b01d890b400b4602d101d811d3e876c4a0604948a66a168879b424a90c748b8b45b702dbc0c888937429c0301c09dc895b48118266848342c1ca34c2e2d19cc8cda1aa50400435c235cd19a40cd703380335808c08462445394ce8200a1c011c0c86c106c581b001b6606d809fc941f8380238190d820d8b072781c989ab4100119e68cf646690335c0ce00cd60230a10b80860205e29803cda16262ada0b8c863a45c5a2db80c888c07029c013b92046065a45e30c5282d002d180edc87a043cd250c82818149e0803063a463b24d690e488e4a4360836181c9e0e5a072b8529c171685b405b7019110cb0135b1935063a463b22de80b7c0644464d8326918ac1982204e1c9a2828507e0802887304358414899e840188f404fe493ac2e39291c51fe17a62eae1254947b0c7513cd4a2d89bf85d90bfa8224046283812381d0d880d8e071f0373c9eac17f0186619460c5c0c0a0cc1052e0ca3040042e322aac58742dec7e5c16a015b6840142d4147185b5816d8a0cc19b867bc1c010e0486c103620393c1c7c51b615b693fc02ae041486690cee836207028613240bc309412e80898233e156e2b6e0c748662066306448495a1b991b9c86c106c5836cc0db011e804a32242c493c1005171c898e05d5a269c20a4100510ee086f0829092b463b22e1814a6052a024f0128012ee154a18ec8c7349d7042c860fc16b0a1a410050828887b436021b046cb44d5c33c424a90c748b7e02df024dd0b70191217be2eae0802901b443b100286c3841482c405928363240280d808d87436081b100e480e5226ad0e2b49faa1b101b6c47a20d82072418e5040146d9a36d90d8206c4036b0361c092884780829092a431d22dbc16dc09374322233dd0cdc35da16dc19122818092749fca12101b669107036081c909ab41b591b6486c106c70393c1c9c4d5a171c93cd44d38bab8583815700ad893fe42cd0588863b22e1896342e3915b48ac71757092b4493a1251090844020802892b438a238ad1c5c86c10362036380dac0db603630249d092888ee023c02519090810520cac14d2171c86e6071d93d58200a1c511c5c86c106c701b580dcc06c6024a226fd083c10520c2493cd42f40bab8200a1b580dcc0927442b027c84df42b690c248bcf175704014727a39490e5486c10362036380dac070006c381b7015b6841448f413ba83608e3b841f04948200a36bc0e040927442b8ada871da38f90d8206c4038a0392c85ec1b010d8c86c106c701c901c5c42f60d8086c64360836380e480e2e26b5093745bf86448495225ac096c24de0c748d3f035c02bfd0b7c19121216251a15d490451a9f05ea0b3d0cd20d710c76432e0197859dc259c2e1414f82a94335c35441005125688ef023b126e83620db68200a24ad1c9e8e52439521b040d880d8e036b0361c0db84da60802892b4392239390d820d8e0360036cc1b644da60802892b438a238ad1c5c86c10362036380dac0db603630249d09288414448591e4859f935983608e4f86c702438813412d116748a8f058d0caf853d8170025a430f8657c44d85c744cf109f01e6219ae19ca171c8c764639a31c9187c108819350c76461f032ac2ca445f863b41005199c05510802a3ee91ca485a202d202d2c0d8807d243e823e791b0e125e443713288200a4728264e8cce02a8840151f748e4f4729216880b480b4b036081b100fa487d047cf21b581b0e1275443b04148200a31d9262c87144715a38b90d8206c406c701b580e480db6072901b1823d00414498391f18200a31d9254812fa442d84bfc183e8e3b471f21b040d8806c007278392c0828887607cf2168416960b4703e923ee922f01f420c020b8e44b7917587dd22d2c7cf44bbc183e92e503e9216881f7490bd439224af90d820db323d10401471da38f90d8206c40360036cc1b5e041448f411f18200a31d9170c12c344b9847a11b668db6436081b100dac0700070b81c401c76072406c383099082890bd07dd21690169607d047cf211e0160e055c0493215b10b3405924593a19502de44ad40fa085a407dd242f508028724472721b041b1c06c006d9836c823e2105208028b8e493aa1b590db08db243608362c1b1c06c0070303938082890bd07dd22d2c24c23e7a18ec922407dd216880b480b4b03e921f411f3c925908f284a350c12129208f40497819348c0a20490db3436081c0015b485622049040145c3049a824ea897308f4236cd1b6c86c1036201c001c2e0710071d8361c0c2484144583811e00ab805bc0493215b10b34164a0802892b4493a1251121608ee023c0251908288db643620d878200a2e390dac86d843608362c0d800e06020a215700ad8856217570e4f4883a1b04121606d6124f0401463b2216c10ec087a020a21b010d848d8744b781b041b0c06c4036b037dc0e340e3b06e5838780e300db60729047a022b0123f08f28c9a863b2322812568b8e430922c1c15a412320249223b8128c85c008488b3e8495a2e391216090f04a322ead0c5c0b8e45d5a180117ac853204d7229e82a94100512568c7645c30455423c6872447252392d1c9c86c106c301b101b1c06c006d98393c1cb40dbb03860383c1b64041448f28326923d011f1442d810e010ec041a041b010701f3c849244b781684168e07d243e8231581216115804a32184916168af2025521649151e0b330cc1092b4493a125111d6047804a321f41121605a00fa5092b425c025cc4a3417f83cc423ac4a341005171c8c764639a31c921200ca7064d22ead1c9e8e5245e9018b00d8206c403e921c001b0e05a102d0010511f3c87d0443b015702b64100512568c7642060464d0970097302a8825191b6686da46db21b710d820d860362036380dac0700071d81c901b260d9f070f038981c56072a08cda42d1171c8b8602d1016901696104b03e921f411f3c886e0563024990ad8858e05d5a2ce90b3c862e0b850c1f4613242f41f748b4b082583e7910dc433212de0401463b244d110b6043404370213c08500f9e42d082d2c168e07d247dd21f41199c116708b984560183e8e3b471f21b040d880e4f0725831cd18e48c3e227f1044080f0f46863b21c511c5686c10362038ec0e480e52060fa31cd18e48c3e219b0c7648aa845650c021158482201c511c568f46436081b100c0c07240729114d88a6061283008411020423d1a18ec8e3b471f21b040d88071407278392c859c42c4639c31d9170c113e438a238ad0d8206c4070701c901ca40b0b463922fec18ac326a171c91384360838bc1756862c17ad0b8e4392031c90c582eae08028c764836a43a511f408520243024380908085607b5a1f490b4405a005bd83ee90fa08cce087c02bfd0b008601022b03d1921fe0c1f48838443c19348a7a027a237691bb686c106c301c901c544242187c05fe0639a1c910d8206e806ed013844f3424ad1c9e872a4360836380dac06dc20a308ee128d092b471da38f90d8206c406d9836bc828c18e91a7e86a04350a33480cd40cd706a7035c81a940598462781911198c0b6e17170927436b236b91b5e8db24360836180d880d8e06c9036781b66070e038a0393c1cb40d9b06dd838d81bf40e0f071f03938200a10ba060fa4330217a3eea0cb8326a12568b8e42d102d2c0fa48f9e458502b18175685e805e70302c10b48b3e44b3045c85c7231c9179c2eae18ec8609085822c281f3c8b4b07dd231cd21200ca71935092b45c7231d9170c108f04a32426419348bfb032b0329c16168552463982ead0964096707dd22b1c10b485a205e982cf83e942e3914f6109007dd216880fa485c00330218b85d5c42245c742e3918ec9079064d2421c1f748c7243150bab85c7231d90b440b4b03e923e79158c0b0705d5a18010c5c0532059f232fc2a9431d914ce0bfb06558329c0bfc04510639812a91f7488ee02d207d088278401420c40927436b236bd0d8206c4038a038f820321e620802892b44870121010ae07d242d0816801f3c87d0456d21c011c0c86c106c5836cc0db00946447704948727a1b040dac07002091090e02d107d286690d4e881d82cfc493c112049bc19a869f4115809ec046142c0a40a033843348338411891a7c866a0ce3040144870215c0fa4903502d08f9e859f8ada836086d684672233d08a4044620590b8e463b22fec80a42bad0b0290280d3d090a128d0cd21a7f0d8b1c0d0db2124f0476128d0bab171d0a6b026604ee880f0b8e85c72184918162eae112e251a13d6404a171c85f017570b8e463b230990c2485fe05d5a302864d429ac0998275e0800892a47ff83e4c1f640fe720130d8e1c5d0817449ba335919ae33da18ec8cca03330c9a820a238b91b1c1b1a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21963 26058 == neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21963 26058 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 24 (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114)) (b8 : f 8 = true) (b20 : f 20 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b40 : f 40 = false) (b44 : f 44 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 44, 65, 77, 79, 80, 89, 97, 193, 206, 228] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 22 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 40 ||| neg 44 ||| neg 48 ||| neg 96 ||| pos 103 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 80/2=40 by decide, show 80%2=0 by decide] at ek; simp [b40] at ek
  · rw [show 89/2=44 by decide, show 89%2=1 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b40 : CertH5.Sinz.extAssign p w 40 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (40 : Nat) = CertH5.slot 39 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, true, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b44 : CertH5.Sinz.extAssign p w 44 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b22 b32 b38 b39 b40 b44 b48 b96 b103 b114
