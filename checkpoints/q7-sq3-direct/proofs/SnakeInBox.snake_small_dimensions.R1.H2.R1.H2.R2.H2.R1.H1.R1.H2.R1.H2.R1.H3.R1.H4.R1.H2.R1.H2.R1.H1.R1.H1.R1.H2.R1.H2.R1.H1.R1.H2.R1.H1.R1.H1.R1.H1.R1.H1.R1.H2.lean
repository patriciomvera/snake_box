import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 118209782145159))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 101715094446217)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 88521223397517) (leaf 121506840682651))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 100617059360903) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 136617030286623793684693124)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 98531217821735768226848834)))) (.fork (.fork (leaf 98530627489893313900199942) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913)))) (.fork (.fork (leaf 128107132035269) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (leaf 59929625468997) (.fork (leaf 59929625468941) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330887) (leaf 52232104501263)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609573945487)) (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 51133264076869))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 122610110881943)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 138003542139035) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 53332690051105) (leaf 106390194929471083827036192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))) (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710749391465442033838) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021))) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151124878140404171691163828)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 141303956283609) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4342029) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4358509))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4456863) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4440499))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698528846)))))) (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38119047188)))) (.fork (.fork (leaf 38253281302) (.fork (leaf 38656098346) (leaf 38790381618))) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39193231434))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39327498320) (leaf 39461732434)) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 40535769206)))) (.fork (.fork (leaf 5210681) (.fork (leaf 43491762747) (leaf 5390985))) (.fork (leaf 5472915) (.fork (leaf 5538369) (leaf 5554845))))) (.fork (.fork (.fork (leaf 46176444995) (leaf 5636775)) (.fork (leaf 5702213) (.fork (leaf 5718705) (leaf 46981849669)))) (.fork (.fork (leaf 5784135) (.fork (leaf 47518786119) (leaf 47653020231))) (.fork (leaf 47787254343) (.fork (leaf 48189956681) (leaf 5882565)))))) (.fork (.fork (.fork (.fork (leaf 5898951) (leaf 48458424905)) (.fork (leaf 5915337) (.fork (leaf 48995361355) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 49800766029) (leaf 49935000141))) (.fork (leaf 6021709) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (leaf 6259443)) (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6406917)))) (.fork (.fork (leaf 6423303) (.fork (leaf 6488847) (leaf 6431319))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc75e84b802d498edc0f70e3af429b0392c1d0e076c076d83d681ecc07b6c1a363af429b0392c1d0e076c07b301ed8c06a1ee2c7548eeb03bd028580971874e0802848e718b2209c10540896022702278113e0450025001c600e38072603948397c0e680e6a020701264126e0a16025c016a4bc58886b31c58395dbf70e317422044e782be178e80e348736454f37d8c14d60b7a31b121380383e14bd681914f34c4a48cb7432f219852d3a0e5a4397214b80cb80cbe0331038fdc6308e4646af835b80d52103342a00311d870a0e07460d01c850d780a17037109f6838f2c148c6bc0b861cb5058c318c01cb9bec6631e22a098ce8c6526346719d838fd51bae34d6e1b814401c0e86bcb88f0ba66fb1909e81c7e87216e1b87150e3fc2e99bec6633b213d038fd51ba87216e1b81440396e5c578aaf05c4c0f95f6302a916bccaeccc564703e245f41abe8d66422a019700cc44c14467d01a9819ae60ea09dd0a9e6fb1815789d50850c0f69181f18a4e07214392214f915e42a79bec6285166fc17151143438febec770aec2358492c61c872803b701eb01efc0f86050b016a6ba94174918fcdf63317fa17600bb20624032203998142c04b802d4978b110d65f1fa27162d0050b016a4097062533176a10010ba4df630206012f012f4097b071b01ce00e740ed703ba5f8caf16221aca270e2e4472781d181eae0f7b301a875ca89c38b54c5c01059c5b35f63073381c651cacde2c6a95021f871dd8b5d1ed78412c3b88752c4c708ca071781d100e9c60351cdf04813163a38bc0e740e8f03a703a9c142c04b8c4a362c1289c221ac142c05a9025c5e2c854f22e9918fe8a6b313f2313c0c500649073381d480ef20f6b03e103ea8177c0a16054f212e00b525e2c6b8c221ac16de33c2314921380088014bd4e0f98431c4788cb7432f2198514b4052e032e032f80cc407aa489d2357c1adc06a921c283cbd152e73860802878670922303c60928e1e438821c450d7806c00361035dc0da40db6036f01b440918b0fc048d223ee7aac2858c4f28774025c016a708358988c4ec1059c4df625a425c016a4bc58844004359849c3dcc16a41236e2634495012e0bc58886b3093984681cac8e3b712ad544825c625c85bd839780f7c0a16025c016a4b9b8886bc2095f63072781d181eae0f7bc4a90b6fc207575f1dfd05a8bf73624ec47905a92e6e221af08441005091c844e044f016a4a79a57602e6e2707c297a8cb7432e0357c188c8c47430b030680b84e9be153c8ba6463fb7d8cc3aa85a929e695d80c3b8d7522e6e22de810d65f0f4e0f852f510dc56ce4627818a00c520ea705dd01f490f9cd0002963832dd1974865e465fa19850fc08f1e432e032ec197c0660033101a301a3c0d5f034a0339c0d320d6e069f01aa4188c8c47458b10e1418340f2f450b8246d18fc85ac02ba015d80fc28fbe43f621710125cd02b44af02aa9407c0b5b02d7014f014fe864647e3214400ca80fc747ff83ff80ffc0ffa07fb81fe80ff00fee07f503f981fbe0fde07ed03efd0fd407de456d02c99c3fd7d8c0b5257522e6e380d410d60ec6be1f513842d4e0518200a2e99105c097704bf025fc09800e37071d01ce41cec0eda076f01dd81dec081f0209017780bc061b6076521df18e1e91594354a19880cc205a90a5ede2c8270184a50af85c95054f386400ecc8a1a024737d8c0b525e2c6b34221ac16de04e9436e236e90dbc86bc06bd81b000da40712036601b400e20077c701a8303c215a07564ece024694e6e08ea425485dece4c42a790b525e2c6b34221ac16de615742af02af80a180ecf70c101d59c0541df20902077c6fb18303c13ae9c81436e236e90dbc8dbe435e035ec0d8006c2036501be00e180712037801b400e200de70246230fcbec641d4539b831a80b640b66023e015180ed2861e02c4b206508c21d7642b822c7c1696452742c6561c848db7d8c09d286dc46dd21b791b7c86bc06bd81b000d8406d2038901b300de00e1b036801c401bce077c701a8303c215a07564e46a18f93b38091a4246307514e6e0b6603b4a23a90c608589640ca25181936057062d7016300b54092e4773b37e22bd41dc10b515d4ebec6057c2a955445b08a98474c23c0e5703e503e3ebaac16a306b43d79c21e85a8be93050a308bb841c72b5844dc20e1d260f7485a8aea56110633503d7b086584311ebc85a8306887b882d4953001cae07ca3082513882d45756871b03b5ea94d7d8f079c1239bec604e0307922328093c0e2f039d01d101d1e074e289c216a4c06a60d5450797c7ee6e583910a6c0e4b074381db01eb40f66307307b88200222ec9d208419118d05a9301ae0d1afb1944e1aa545f63050b016a4bc5890592fbd98034c1b06019be3f0e5642dc5f8682dc5f72824737d8c127c5e840e79048e454f231fd09420539029d029dc1c9c074507ad83db809340c8f075ba29acc01c8b6f304b22fec142c609703bf2edad0b700a9e6fb183d79206694bd4703a1c11196e865e4330a5a740d780d7b032e032f80cc4078943710372c0cd00d5f06b701aa4188e8c4661c2830680c2c0f26450b827d90a0c8451022c88c68607b946b04a216322aa41ec1c11e0f5e450b016e2b6d57d8c0af8607803bf2223c142c05c42dd997d8cc0f485102dd781ec5c0f80789613d13aa0988c1c58b779091b48bec57b854f37d8ec75c246d153cdf63027001428c0a26050448f14f34b9b887b14a5ea707cacf08cb7465d219790cc2969d03792197019760cbe033101e251af6066806af8333c1adc06a906e30311d870a0c1a079331369142e045113ed086bb9b90a9e6fb194f34b9b887b14a5ea707cacf08cb7432f25a74a05686f1432e032f80f128459035e033280cd00d5f067383728188cc4fd030b04c0879341204c054850a301723b6c1eb405b9adb552fc42b083b780b737f7ebec6601d3010215840e520e8f076f03d680f8460121dfd6011476d816e700757ee50b745fae07ad600eafb1815840e520e8f076f03d680f84575cbfbf05b930062285ab344285ab6d438daa94d7fed112c0e2f0394039781cce0e56450b17d8cbffe0e3b6fde954aa89c413801cd6df632fded593848db7f6509c0050a2ba917f7cbfcc849007372297c90e48cde433821970197c06a10353035ac0d4806b108acc66bafb1959d5a620071a0763039bc0ec15672bec6072903a303a3c0f7c07c2ab715f632fe8215840e520746074781ef80f84554f1dfd0a162ba917eedbf8e8718038f359d9b9105fbdae290a9e6fb197ef1bf7c88ca074d81d489e868a6a0ea94c4cacd3086bbc590e77ac110e5703a4d61182be041640b705fab2fd717e2c1dfc0764073b838ec1df7584212ee0eda076f559f828517e8d12ee0e37039c83b681dbc53100ead5f632fcca15841c9e072903a303a3c1eae07be03e155a4820021749bec655c3425e025e812f60e36038e01ce00e740ed703b703baae6ec1380bef65f8642dd01c6afb8c1749bec65f7642b0817681c9e072903a303a3c0f7c07c2aebf0e4a03a201eb00f640a16980704006fb9a1026fb9554a4142d3d92153cdf6302dd140110e320ec6075d03aac0eb80eb6073781d8014d40a169f670ba6463fa17840bc40bc6030503058182e060c064b0325c0e620732074f81d401ddc0f6703e003e9c0fb005dc0647016a4142c04b82fa45f46a3354f69af1521806ba9c1f21be8451384435de29af9eb150917f65c9e4e0fdf31854f21d8514d60b7a2e4f221acbe6894bd4e0fdf2183c22303cbe608b86600b5f212f9482e1889dadf27675393aa0c56508dc83df13b689da8f9a675385cf99d50186f3285454122994ffe820037a88be1e88ca074d8201cbe2c5e69443fde9a854f2138010fc0440073721d2514d75116153cdea54270021f8088014bd465ba19790cc2865c065f019880cf40d1e03560357c1adc06a92f78a1d101d4c074a4737a9818aec053cd053588d80398ca47f1d2f0c7e6f75a19141f5607c94e9b54278247231fd22b20c464623a185818345ecd45bf02dfc0b8005c103d903e3d0ec0a6062bb014f340f988f9f42d5015d8168cc785437c22b680d7851360378840ceb3c57b250f5c9d15452bd445854f22e9918fea6062bb014f3422e847186a22a295c14ce0a6b0757a3af90eb2875e69dc815d8548686f1435e037dc0dfc0e07038481c4816b4475f064d2326c0c248bcb04c582f2909c8863683c95e69421e021fef49c1005174c8aca0565815981d1c074803d6576a848db7a4d11940927074d81d44b94e39ba61f68cb7432f219850cb80cbe0331033280cd0066c068f034fc1a8c0ce70354de83a1d81cc6af15a246d0ba48c7e4625018980c8a0fab19cf21d893a6c0bfb057d82be80ba28b8602e20c4e90b60c74242580235c08e085bc0e8c875d83d4d798cbcbe8ea607c301f25aa541e1611940e8e03a4b54a873bc1005174cde56456502b2c0acc074803d603dfeba341239153cde39449f01d100e94873c582a029a8bc740e6f45bd073194d029f3921d8297100e848a1a0286039ed1cfc8a7a02a302aa91a3c869167c545278240cc4caf1ba1ecae6842a79bc648a6a293483e3ebb5c2a791e0e07806a22a29aca2e03aba20b378a63ba205b8ac1b0400448db77d10812040a044b024a81c5e0e37072581ca01cbc073107330399c100c0406239e219a10cd2866a466ba197019760cbe0331019e01a4e06a60677833dc0d2c0d662eff039591cd68a9e6efe82dd81c768a6a2934af66d7d1c774482bc4fdc22b210511119a395914ae0a5f02970296a942c2a790ba48c7e6e76a17600bb2062406250312c189c0645039a01d441d4c077a03db03e181f5607d802ea017580c820c8619cf22fecbb9c84e0030081f250fb4ddd2453582de870e950c60ec485c4052f816e583bc1e150fb48a9e4535173d40ec485c42edd018090d548d5646aba1970197c0660065b819c80cd4067102dcbe4c848da15f00b743e0b62918b6510aa00552052f0296c0ba287a043d4a17200b840b8607cda31bcbb3c313a049724e6c3e3086724463a7a001674065c38650400448da2a7909583db944af81728095c065c175b21f45196e0cfa068301ab80cd2866a466ba32ec197c0662067781a041ab40670034b03598120e88d7023702d7c103484c8057f2213c0ae2085e2e7c213c0ba160f2e4503218580c4009ef422897588bad85d022e9cbba8854f22ab8155e0558054d17531775086bc1dcba1c2638d41005153c8c7f6ea3a2ab8155e0558054d175310d780d7706fb81bf80e24082f45ad0326908440b6e462d829285ff013aa1b560e1e08a2031dd18b6d65208028a9e6e81174790d7806c6070783878089284220423174dd137404ea42af02afa0e7c2e99ba528e264713a35ec1afc0d96037c81c1408c20b4b45e522d290b2149ae174c8c7f485693d2818ee8bca462d81c1119348d7b07170659824722a790d9406d2037c01c480e2c0461025122d2d215a065905a5215040b2022ca462d92175366031de08028a9e428602a5c09b45d021dd4213a90844bfc6174c8c7f436e2bfe10d78063a03170316c1c0e071283a509db0309027fcf19c1204b9de857c02de1079851a2c44e0f92888fa4d3040042e93737108180977025e025e812f6071c039c01ce81dae076c03b703ba81ddc0779aec95cc3429b01c981d0c0744076d03d5c0f5807b207b383dacb99e4fb91df73de91f03a1eb90d4c865c07b7a34783a2a8a57052f829680a5d4a220800891b6e4f2205c11940718039c83a1c1d1c0e9b074f81d48100e091f2e52039b9b94e84e003aa22a7914d65caa45b782de8ab861d26aeac07494ec95445854f239dd0a695dae153c848103aa3727caed839dea8a2bf0a1236db372d9997219b926dc9507652f81d6270353e153c8a6a0ef90a9e6e47229a80a6836edacef5c8c2d9f8f0e854f229aca2e05b481d5d0a9e453507368200a1239b8248827020a020a8089c089f0228024fc09400732073501038093209372da416ba10e3c84812e0b01cd9af920e5762920a17c170c0a9e472d370ac0e5cdc62450d038fd46b8cdf851470ba66e2a08d7084f45766471fa1c850a205c372e23a72dc0d7804ec4703907e9451b37e00a200e3f6e1b872dc09d8dc47435e0381c0e245c3d4856dc34854f21b881c340e1e22aba2afc156c063e44fb230a831842e991bee06fe03810381c16b4a07a132e0614227c928685d3237991bce86c0036101c401b7c0c7b6b7d1c54863fa15d8548685aa0378a1bc91bcc86bc06bd81b001bee06fe038901bd80e200b5a23af83269678a865003288b2f85b797010acee8b7a1caf5bfe45b7959a0aea456776b6d1700cb808561145bd16d2cb6b255b868b80e6f9ef4d544863fa19241d4e5a944240d7188200a1239174c8c7f6defa2f1c0bc80c4f0314019240c940ea72da416a511f6c8786424095c61678405b803e52a150181e0c7a470f21c450d7806c206bb81b480da27d221236848e463fb6ea909420539053b81d141db60f5b03da01268191e5b4703bf21ee1af9256da47af216e4181e0eb7542d02e18153c87b06dd988d700f128a1a0e2c13118acf007b1613d03c993a749c2c436e215e00c6c06bc240ca2b6a83b4a2650a205baf264f87b1854f22e99173c2a4342d5569a8200a246d091c8ba6463fb6dd112fc097f0260039d80eec0eef040f959a1b69005b802dc83b290ee0877c43ab2303c111e41d444eba1b711b7486de4e40a1af01af606c0063501b480e242a870366037180da007100ece03269215a0769448d2326c0c7c88ea432802518095012860497316b83b355d48b6965b482db703aa80fb36d02091cdb6743a8024d80e78d7c905c359ad85d3231fdb69c860a060b0305c0c1805dc064701e11af925755460782e1adac545c03b0cc0141f34c4ed62a108d702e7cc1ef275401d85111f3feaab70d7c902dcd76fada403ebdaf9366721236be0743532353d0cb80cbe03340339def555dac7874246d09c03e075db62353d45e88cbe06739244848da12b0123c5b2142b081ca41d1e0ede07ad01ef80f8007c22baf956e116de0a9e42dc016e40f8887b943ae229aea5cc1005091c8a9e6d6d2209c0828082a022702278113e0450049f812800e640e6a0207012640e6cdb0a2d812295c14d658370e350b6f1edca19700d4c3e072aa20395d16f56ba2af920b86072ba3969b5d084812c2636be117f63b6c8a495ae7142f96bcc50d2235c51bb0a9e4288014b00e489ed2463787465157e08ea463da6cc0366545c038d413807c0ebb6c45ff01800ad9ad8014353235391a9e86a84354a16e6cbc42e9918feda9345e381790189e06280324819281d4e5acb2d6123ed9153c8a6bb5290b6f2b3baf6e50cb806a61f03955100f948b7ab52904016d5301e19a79a3de91f03b5d8076d887d243e521a9923a207ce45fd8b2b40b54065c07db233280cd030494232238790e2088ab435e01b0008311c920802848e47db35f240f948c0f1824b19c41c3c8711435e01b081aee06d2036881289b528b3c28acb51701d8d048e463fb6664aea45a554250814e814ec074503da01ee1153cd6da45b796a0d14d75adab4ca077e5ef48f81daec03b6c45ff018000d4c8d4e46a7a1aa10d528bfb032e032ec197c06600331019a01abe06940673819f80d320d0e069f019840b7259ccb24904e002dc02a791ebc8c0f02dc82e18b2588eb74447969601e8e852cb1d70a9e5d7022afdd6b5693116de56775edca19700d4c3e072aa202ddab08c2a79b45e8a57055d01564b486d8372be482e1ac96559d9a2708faf054f23aa8b47885346ddb0f0e5db6341a16ddaa2f44942a1118110e04890228835dd0b843ad46e1d0a9e6cf6959d9a27085b902dc0dbb5170c0faf075503e59088c088707cf2dc39111e12854787341a81aee8d7a5f03aedb117fc0600281823e990d780d7b0353235391a9e86a84354a474417f622f454ff8116408b80576037881be40cb80cbb065f019800cc40f1f422882c390cd00d5f034a0339c0cfc06990687034f80cc20a8602b60b051577a851002c920cdabe482e18b36259cb43ea03c1d7c0ebb6c45ff018000d4c8d4e46a7a1aa10d528bfb2b66a197019760cbe0330019880b72066806af81a5019ce067e034c834381a7c06612c6ba14b961f41005091cd9ae2cdca11a008d2046a039e21d297c0ebb6c48e882fecad9a8e7b42dc8dc3d4a03635eafbed59d42dc95dbd7c0ebb6c45ff01802cbf41380b33859ad43a857cd8200a1239b33c84812ccfa11a008d2046a046b020780822049803a53617074bd3d5ebb1d45c01cdf5dbe1d3c576828b807608200a2e9912fc097f0260039d81db607760777959a116de0a9e42dc816e00ef8875645c301dc114d607726cb4a13807c0ebb6c45ff01800b28c86a646a72353d0d5086a945fd814b80cb80cbb065f019800cc4066806af81a5019ce067e034c834381a7c0661587d048e463fa3b29181e088f04eba1b711b7486de46df272050d780d7b036001b0818d406d203890aa1c1b8c06d003880379c09448c9a485681da50c7caa430bbd819401dce92861ca5b37e03b342a797c0ebb6c430001a997b6491d1032e014f00ecc866803560357c8a688464643d0184808b2045c0228818891d9e8616050b814154c3a13e2174c8c7f6ba9164910c140c96064b81d42be541239153c8c7f6c6ba12840a740a7703a283d790f60d6da475ba2dbc14d658f769e68f81d76d8860003d8a1a997b6491d105fd819700f1286ac06af914d190f40612022c811700c448f26430b0285c0a0c8dca46e5a1af01af606f106bd04a16b3c42a790efc8c0f0447963645d6c8668466b219700cc006912c7383cd94e268abf02af27fdac6e03c993ae84e6b07a3b59e0151c07b145552172814f66e6a0a900aaa453d3955845d01172b5449818091c8a9e463fb62c50b820e9e07c7a1f310ec08a6b2bb434f347c0ebb6c430003e7d0d4c8d4f4354af6c923a20bfb02d501970197c0662033401ab01abe45344673819840aec487a16160184808b3606e08008401448da1239153cd7df4234011a408d408d6040f0104409300e6f43a523a5d14d6585c69e68f81d76d88bfe030003a690d4c8d4e46a7a1aa10d52bdb248e8816a80cb80cbb065f019800cc407e0433401ab08a688694034c834f80cc20576243d0184812b4045a224782ba8162c05ac040d21f711f6e8fbe43f0b34740fc887f607e521fd01f9687f203f321fb81f9e87e947eb23f5c1fb687de43f821fc41fce8fbf47f5a16481fde87e243fca3fec0ff83fda153c873c582a0a1744e509cc643682c4fd0d80055a050d037984ae68e7b66fc0a90c74d41005091c8a9e420a020a8089c089e044f81140127e04a00399039a81cae8e5a438d3600414d60b7a2292160d838f416e5835c1c6950be571442e102e1c173e581943342335d0cb8066206b31608c72960c464397218580aec05aa284905d267e91383c394e872e42f3015d80b541424430b0622854f22e99118eb747422e015d80b5414245521a1c85187606f143792379d0a1806bc06bd81b081c0e06f606df02f290b2c8bdf13b50a9e463f231fda79a3e075db621cb90d4c8d4f5ed9247440aec05aa032e032f80a780e3f55dea33280cd00ce706b701be10df2c87a227e819190d780d7b0390a329c0dc40e26050ba2e2854f35f34ab708b6f02dc95e4914d40a670299029ac0eb2875a475722a387c0ebdb2453d8170abe0c2e9918fe860a02ee57c682be016e07bd33d920f90c4ed5ca5b4f3417f6a34a091c8a9e463f356e10b70579242ae02ae80aac055905350299c0a640a6b03aca1d691d5cbe075db62c0990d4c8d4e48e881970197639550665019a08a689c32468b01d6108c88616032a1409908a208ab46e52372d083006bc06bd8365c1b560da6023a1163820021005aede84e029e68f81d28423b6c43532474417f6065c0665019a00cf4453442322116411568418041d0271d134c577020f303aed0f8c9b4d0417a2bd811f6111d443534070ece4be8aa22d5d8d9eae5587a88b0a6a27abcfb387bf83e1aba343e3d50c3580e0e34a85f51bb080faa310a9e43c0229aabaac13829e7d5d700b5204b8ab71575a02dc875c83e2216e00f72888faa5505b8ab8707c827d9878082dc55448200a2e990ac20aca0565815980e540e8e03a403d6c1efe04b82b9022dbcae4e84e02b9581ee90b7253cf07bbb4f341ef485aa2b9622fec22b29c1f058721a9923a206f1432e01af00cd006f80463a11655ded5ca5db6416e87c008eba4435c838877fb5c85090205b803dd2223e7f2c16e475d55c65ac360eba6ae215510adc2888f0f75561b94b50ba6463fa313c0c5158020802848e441501138113c0450025001cc81cd40499072bb1490ac36071a45bd15bf0ad624e8e02e108ec4188c8c47430b03069d37c2e18adf0396a153c8a1a37370c7f45cf08ec498ba072e42d50a90d0aec14244378a1bc91bcc8616035e035ec0d800622437b01c040e200c1a19e2a8df4597d55100e3c0786077f81e100e780f07ab3b048e463fa12841c9c074507ad81ed01edc049a064795af8ab321dfaab3091594e0f81a991a9ea68d48e881970197c1c324665019a01a8c0ce706b70bf763a142a7909c00a6a2aa203d79181e56b54447945c075bd586c1d6e8b7a2b52d6ae9313908dc983b3ee247620b8603d8313c99d1c11a203d8aa90d9cd63c9a153c8ba645cf02e180f60a9714288131740f6285aa2b3c21bc91bcc8de746bd81b000d8406cc037b01c041c2e0e1b0388036f8171e5686455f815780c7c89da45ef06308200a2a79174c8c3f2396223a915b415d204250166513b48abe050d144dc31f416aa93841ee0acde073607db03aa80fb20faf07c555a3839b03ed81d5407d907d783e2aaa7c3aeab0641005153c8ba64417025f812fe04c0071d039d81db60776077783bd8103e05de2b0c9586909c0554403b83586c0eac853403be2303c16f409d74e40a1b711b7486de46df21af01af606c0036101b480e2406cc06e301bc01c3606d003880379c3b3810ad0246224690c7cd62c143502d980c608589640ca326c92ac057042d50ee78247231fd50d40b6603b4a18c111d48589640ca194009500b8602b824a180b54076666fc0ee78240d170aacc8eca843595858aab63b2a09c0554403b82223ca2e01d5a0e95583e5a7358360f9007caac09057c96d30ec6073781d840ec1553e0f0c0784039e03c1ead1c3e3eadc41f50602051831e0f0a9e47db229acab8255c403c3355100f948b7a0607831e967840e1e438821c450d7806c00361035dc0da40de603689406861f8091a43d0a1ea911ae052c2ae9a8ec4abb205d142e202e1c170c4c4003e72a90c3e9435190cb806a605c3131389c673526ab2e0c7e42e8b011149a0065c068f0357c188c8cab032322e18893c484c63884d158270559982be018065b4c21acab7284e01f000edad0f948bfb05bd2cadaaa2285482003553cab468405020403bf90a1455a403dca1f11ab26886b2ad381d7180868a5f2316d543854f229ac16f4763eaa7031faab3c857c25b4a1804142d5512142c555e6ac69564c0f00d55a2acab53a8a09108de27954f3c2d3d13ca153cd445452b8299c14d60532a96f086b2abe81e01ab0c454220ee8e1d075742a7917f655815f8a2295df0dc2a791d5ca6470535afd2854f2edad22b2d31005ff0180017f606a646a7a9a350cb80cbe0340034781a8c0ce7033f035b84c0c471f20f32bf3514ae0a670535814c8815a075943ad28c948e2e70caa25c8f0e44358edad22b286a646a7a1aa54d1a865c065f019880cd00ce70330bdee827002858aa84512e43e2155109f7acf4344478295ca00c3b1e0af93d925fad1cd2153c8a6a2a9da303caa549d9f45bb1b4d863f33ecd0f72d52b2024234a90d2c865c065f035ac0d4806b102e8a311d188c8cab35390bfb8bf7057ca4d3040042e92103012ee04bc04bd025ec0e380738039d01db00edc0eea077701de4101e0a162a80a2dbcaa1007646a87221ac76d6c1e6477bae1d1aa2544e16a888a9e4535816e0a82c3b7eaa0a513842dc54cf9aa222a790a6849f71def54ce03b2353dd10d60ef7454f229a8142c49f72a680eab854f344e114d454cf450b153441d56d4d842af02af81434050c0765a3b390b781f530ea409bd43da4076843b5215183aec8d1e4349219700cc40d0606b58352c47a014020b784f70227f216f03ea64f6c4ea43bca843f914816de549a476fc13800a1405a92a5c03aada97e8a57052d014b81dee876a43b4313e81dbe84407bd3531b4e9c818041dee8edf45bd0e1d2a22c297e98e5525c1d7e0eae43aca74d80eb48eb6073701d700e32050a02d488904a79e53cd02e8b526117fc115943532353da89a065c065f070c944768cca03340339c1adc2fdd89fb52c789e5091b463f3524c0b7d52321c940e8607ab83da81df6850a293b1d15848da174918fcd47242ec0312c189c0e6603a881e150f5287a04285016a40b88547b2316892e82002339919cebdd5465d832f811b60d16032f1da682003519d08140e3b4285016a496bc05d163a8a2ff80c00f71a142c040042e9216a4a8b0874602028102017540bae077f33f908c5a087e1f0ea45482002246d817a8807048f839dd90e4d30a2a03a3379a4db1d6e0d4c8d4f432e032f80d000d1e033f035ba38bc4164a8620efe03b2038ec1cee0efb03c282dd8a874896fa86b05a92a1a02858a86a85b9817b52db1d5d0aa6296d931307574174918fc850a2a0b217600bb20645073301d440b520b7605c303e6d0970339e45fd8c6c8a5b453cb03b121f450b723dd902e8a1728627415887b4f05a9299294c9009700400448db4df0a6fe53fe44930201c123e0b7605c314b6c1cdc887e17e12337d0ce08cbb065f0332c0cd4810e0800d3e7420502dd8153cc73c43342335919ae865c0330019880d4c0d6b06a50359822b217862495a396d0b7205761ee50719820021749a7b08405020402ea8175c0b76296d81d7110fc05b927f2118b48c3a9152a5f8260629e694f3ca5b60eaf475f21d79a7734f2ea064d04922b31c4d22a0c71985d3231fd0b540576293821bc51bcc86bc0360037dc0dfc0e07038901c4016b410ad19e2b1d7db4f42a7918fe8bfb0302830182066bb6c68190381d0e0887054383252f50ebc86bc06bd835f80d800cb7432f219858a8206f1071501be41bfc0e2706fd81970197c0662075f22d68457290ad06af835b80d5205aa02bb02b689e9c8c464623b0e148ebe0616060d01d6119348a17023002a1c2354859105930329918b6826e1c940e8607abd295852f829680a5c5279294294a04a6e68eb66993079a854f34d4917f610335db621c111af606ec29a8b40c8297a8b6f065ba19790cc2c541032e032f80cc439a806af835b80d52075a43af23af9870a05aa03ac22a5c18de05761cae4583a99d14d3ca06513ca0c00115944e3071340d4c8d4e46a7a1aa54d1a865c065d832f80cc4066803560357c7b7206a2067381984461d388e16de52da03acb4cd122b2956ba65d3b6c6819052f50ebcc54120078ebe88aca1a990d52865c0331019a00cc2230e54830b7aa557531a471b01ce01dae04b8298f14b70755c297c0b72087e7c85353209c95290296fa120412de530f472503a181eae1d1548adc1e0a3384542820034c0d102e530a27a04872866f219c10cb80cbe0353035ac0d6246b20800891b697ea1028112e044c2ee552fa22a1216e6338410010ba48ac605638101408100baa05d714bad0a7c05b9130f93f90188cc62d8e690c7e42dc93f909896261f05552311d188cc668032b01840a4d8191aa53252d943ae22de8451a4606153d529b295114acca5a48e6e531f94aae957d4b144c0c52cd438cb4aac39144600a58e91594354a19880cc34ae22d3a14bd6dd50a7a04c314adc230052b148aca1a991a9e865c065f034781adc5066155514bd23a30400448da225c113427ae0d00d2a00d03169d0a5eb66c82002246d119608ce8ebb29895a1e040cd1c0e8705435e035f80d9c0da754cd0d0f434421970197606a606b581ac08d64339d83ca45f61c940e8607ab812e03a2a8d1e432e01a9822b2f686154e0a5f052d014b8a4f252812942949f51e8c8eb6627d079a932281c651c8eb4470e450e6e473fa1d054c7ed11ea4f4915944e311d18b4ec71983ae23cdd89f41e921a3c8690432e032f80d4c1159a031058a42c4a15b27aa442508acc649048dc18b809a017c212368a9e463f2138014d40c0f28c1947550b1805be02002246d153c8c7e42d4948bd141e055e055f02ab81434050c29202225c0898089a0495039981c7c8720425c11cf10cd08669432e032ec1a0c0d6b034086e208b16191a980604b805bb13c6ca4685185662d8a90ca3ae85b928d5a1ce27fc417490bb2075103b1216e60dfc246da438892a0733012e0142c473c4334233590cb8066006b58352816ec521f678da172a78d9163c9c6e396e0ba48a162601812e0a3f685d802ec81d440ba805d619cf218090d548d5646aba1970197c0660065b819c80cd406a403389480516de0b7a205f8762a8fe916940fa2cf1b9c6f05b9278d876282002174916ec51e527a1a15900e8c0405020402ea8175c51c827f213c6ca30acc5b18740a90c1e6e87bc446f11676245c10010ba4840c039c02eac175e51c8278d946158c5806022286b167498820ee603de4f57854f346a5141e0a1a0286041640b5204b828e314004a3920b76a3610b6f02dc93c6e8cfc100112368c7e444b811301134092a073301cb11c7c87204463218440cd08669432e032ec1a0c0d6b034086e20235227ba98065001278d9467d60944f4343a3415ca8ce21698142c5001082c94689170c1cb298064ffb18254f43838c83afc1d6d46161236d197424b03928142d3ee6a3141059025c14004a3180a16182502e181eec072c074b4ef285a702d3c7cbd461816ec0576261a858985bd4f1b83ae03aae7abc123918fe8b7b05bf02dfc0b8005c1072f03a6c1dd407b203df03eac12740b7628b781d8112de05a9050b4c4c8240812e0142c0a9e42d4945710abc0a1a028603c691e56d15f229389c4d8b1045891e9f271362c413e387a7c2e180f98d14707cfa16a80802aa4342bb01bc51bce86bc0361035dc0d9406f807039156d1b7c0b47440d876bc230c246da2724e8e689e2357d0cb8067205cf82e1c0b881a9d37350c4662b2030d97ed5327d47fc3ebe89742f6c615c10050e088e0e46bd81b081bfc06c10ee985b4848da31f9a01005be07b783bdc0f8807da03aa039ac1f1407d907db03aa81e1c850a025c1437d14ae30390297089111d8e87a26882a2fec38e2860103532353d0d52865c065f019880cd00ce70330943750b1805a914292a658200a2a79a1ba858c02d4941a876d68fa64a5ea1100196e865e4330a5a741f2c865c065f0198889e48f1f46af835b80d520b6f0623b0e14183407986870a12e809724746440d82bbc08c008fa739d047e280ba791a8321436c1f3c8b4fa0970401448da31f90b18506842d4889040ba28b6f02e1141a81f4c85aa285a22fec38e29c1f117a21a9923a2094b032e140c17b648cca033d01a3008b20c9f0455adbb508301d7804e3a15d8548689a60378a1af1c5ec2a790ba48ba6463f3302176d694bd465ba19790cc2969d032e032f80cc40f1f433d01a301a3c06ac06af835b80d520c47462330e141834064e0309218580f30864645e5817a8142e0ca7032b0171009c88aaa6818226980a780a7f42bb011640a2050741521a8ae121ae8ada02fc941d90d780e1a1066a317c115e0b2628109150c90b616921bee0b5a6e190a9e4378a1bc90d780d7b06e50386c141c8c5f02ac485d9172915063b043e5944a71a461236c71e18fd504002d49412ca0a89c71430001a991a9c865c065d81ab01abe06a20e0f8713423a3388e76d694bd465ba32e98a82065c065d8357c0d44c156a0649c7143532353d0d52865c065f019880cd00ce70330a30e848da247812be05a9281883e79a0649c71435321aa50cb80662033401984e96d14ca3b041630a0569c714e0f81a9923a3409e76d694bd465ba5a740cb914d21236845904ad02839134d3536153c8abb02ab12175210a283a1b4c8d7b1b150a9e453326ef832f3da0836721b410d7806c006fb81bf81bcc0b5a05d3215d845728b6b5521a17b00bf2435e09c00eaaa00b0a169fa70a16a0074fb41f2d4fca43ed4fe385c30f9b83e9216a83e742e9918fe860a90850b861eed186f0c561942a0f1056fd1a8c8d474352235290cb80cbb065f019800ce4068a0693835ac0d020688034b0355819ad02aa90703aea17f71966153c8ef703e203dbc0ea80fae073583e280fb20fb627aba295c0a680ec744b7816e40b5302f612368c7e4339035ac0d7214cd04973353832342a790fb40e6b07d713ee41dee07c407cb23e280fb20fb627d333eec1f2c85a89f6d05ba029a0ec783d64c0382e8a2e2e79fc1f109ec83e5a0b743b1e9f4c886b27b403e590e9204b802d4927dc1d76c54245fd8bab516df0376097005a927b383e590e924f8145fd93e7498983aee09024f9a67b328d1854f2a1489ce69b4d0f6907d4c8b7e8f4b4286028680f288f1742a3075d91a3c8691432e019800d4c0d6b035c81ac80b880b870a66a63da2a103aed153ca8522206b149c9ee01f530ea406d343da44e7362dfa3d2d3aec850c02a307948ece2a3451b4e90a53a911f530ea406d362dfc16ea7b2416a00b713d9216de285265b4a2fec0bfc0bff0ee8a1a991a9e865c065f033781a3c0d460673cb9682be016a67a1d16bc417c2e9915dc0aef05e533d382278381e08028ba6456d015b0850431fd0c5c099a063ba17c118d60c2619354c21025c02e1a79bc16e47374246d125cc4a20a66a257c188e865c058f178782002246d9de488cb0467812401d2ccef4277a93c809e3e4f1e424081d5189088b870a09017459098865c06b5876689c6e1d329e3a85b9278e0e6ea78ca1d5151a24e84153d0e6e43aa26d34153ccc5b152182e1c0e98cefa22c7a35ad0d6c8d6e46b7a197019760cbe0330033781abe069c06a781a6890e48b16052f039fd5224850c039f222ecdd2c31f91a8cce00432e01724dbb42dd83aa41d5116ecbf029c6c45422746216688a824e8e45b793ba1111e2f776ddb4ea7275413b440ebc8eaf5b76a6d349db286dc436f21af00d8007120388042b62f5c2e9913b484ec4e9d114e5132e1c1c45fbb035a766a767151a23df91e3f048e454f2f7383ea60f1f4df6131189d5c8d77435f21af01afc06ce036e01b880dc0048c44ed274e808f808fb08522277c09448578054305dec0b1285884e8522c9c4fb41005091cc539436f21b000da07d2284f46cbe0800891b48be9159146b88d5f4358235990cb80cbb0331033e80d4c0681066b93a41114c08360463222ec117404ee132e892e8b44a623cdd6513c983c515929ce044f245b7939c9111e0a9e6740aa3447b9c9f53055f4618854f23c7d1f3c8fa6450d06fb054869d9c0378a379d3ea606bc0361035de29d4a345389cdbb55eef38ea46b8c52708be85a7410d739960de28de7435e01b081aee0e079c77091b454f2a1489c7485c40497339289c9a0f9e47d321e615486c867028601bc51bce8f56435e01b088e200d770703836f87bb61e8a51a2271363884cf88200246890a90045c06afa35994762865c033102e7c19d60cd70258a2319085247ea1b7c76be0ebc8ebe4763b316d521d32a10902088f9c41091b46a3235291a96865c033001988199c0672066b01a483aec8a8e02a3024b908a9136a18fc8b9757ec2ccaa6ebb38409bb20b87048da31f90b884e0f432e070c90c320646435c2198819d44535125d4df85307091b463f219c81a4e0d2f06b581ae43734892e458b0191912bc045e232d299b0575417491a8c9d8a432e018800bcc0d2f058b1b2c848db313814f44dd902e8a1710170e4dc50497219c919cc8ce7433a233a90cb80cbb065f019800cc40cc7033401a001abe069c035d019781a9e0cfe034d01ae0162d321a170e05c498814d4c45b78a60d9ad68a7a02e202e1c1236cdc642e4053350cb80d1e26e3824b98b5d33ea99f8246e9b0c85d2463f216b816bc4dac432e033e80d0806a606b581ae40c8c854a13360729d179e4d50434421a2519760cbe035801a084c7a04ee4cd505d2433401a001a1e0d5f26cc0729d179e266a66a821a150d0c8d0e465d832f80cc006ba033f035b80d509a0a08008c7e57f433631197606ba26a7019191adc8cbe032f01a1a6c4c10011974068526a8213d0131c45261236892e43392339919ce8cea62d70197019760cbe0331019a01a1e0d5f066781ae80d0c0d4f035c014384c7a05ae05af028a989b484f404c7bbe2848da31f90b880b8726ae824b90ce48cea432e01988386486b803232186a6ad5356908b839528a691b2f24368767084480f9e47d323c7d0f30aa434e8f1d3a85153131c515c1529336414b02915254c9a162631048da174918fccd15268d235191a8e86a446a52352d0cb80cbb065f019800cc40cb70339019e00d08068a035c8332c0d100d1a06ad0345c19ac069202e2024b989fa47422264a116812bc448f05c3819194c86a66c02f302f3c179c462a89ad0400441b820ec2324174547a005c405c386dc8e19435ad0d70865c0331033280cd00d460675017450b891d0a1236ccf146b5a1ae10cb80662068f0351819d405d15429017200b8829834497212c03aec4cac5468907c50da09f39036001e991e9c8de654874ce446a32351d0cb80cbb14c1a19c80d4c06b9034081710170e14cd989b0400448da2a790ba48c7e42e8a8f400b9005c202e202e1c0c4494cd4323230680bcc065c065382e58195c06680687834786274092e46732339d19760cbe068381a181a9e0bb654290a60d0be80a7a0ebb014389958bdce455f015687d888a064280222d809e404f1040d2119108340a2a462b018f9366121761f3c8fa647ab211fa42a531300ebc8ec754290a60d5eee4c5b152183af998bacc7b43392339919ce867446752197019760cbe033001988198e066803400357c0d3806ba032f0353c19fc069a035c02c5838e68a7a0f4022e7c18fca63d05c3813b80c8cc863030c874842214100112368b9f02e202e1c125c88ba0dcd21970198e0cca03340357c5d6c88c66264a1064088488562630a1ad91ade8cbb033001a700d34419e18fc8646430c81529803520fc989d163e153c8ba6463fa1bc51bcccc35435e01b00157c0e07038901c404e0418fa0b8930fa4d0e99e20b7303761a3c8692432e019881a9656e20de28de7435e01b081aef14ee986aa90e1236958e18fd091b46a3235290cb80660033903358125c88ba386d0ba64378a37991bce86bc036001b081b360df7037f0381c0e24071006df02d68215a063e44ed213b15256a30617f60c0f1ecd93016604419c919ce8cea432e032f80cc40d5f06a781ae2294c1001981a865c033401a00118cc863228f06a606b585a2522e8908f90c70ec743aa025be2a14120450a5213e12368c7e429b029b814de0538039303a181dae0eda07ab83d9c1ed40f6b02d492eb897da8bfb25f7a303c7b7c1eb90b712da697c007ae47b7a16e096d285fe0ee8a1a990d52865c0331019a00cc32e86153c857c25dda1578157c0aae0286028680f248788425c12eb01554bb9407a323dbd08028b760da6831bc3e721d9f0e40831ed606a41f1070f2387d1d6c86bc06bd829781bae070803cd2efe883a6275e1ede8b760da68767c61d0473803cd23d1977283dce075b225bc781a2aaa153c8a6a1edf0d1e468fa1a450cb80cbb033001a980d0206b2239f299a885cc12e061f62df31dd083ad90b782d0d0da691ce051a21f538b7f04b8048da31f90ba285c405c302e1c4c62a19f465702e5896d8cb87439403a384974246d97083dc6125d0400448da2a79119408cb023301c600e720e87074d83a7c0ea40754453512d081cdc85bc0e9f016f0531228d1073fa7b483aec1d0612368e3b073b892e848db291114ae0aa60553815400aa44b5b4495024ac90888d4a43300335a39e410011236cac644650232c08cc08cf0493812500e300739074383a381d360e9f03a90203809204b41073732d1410ff2b4a0d628cbe0338021fc483c2a79174c8c7e424092c5114b4052e03aa21d051cfe85bc023f031bc170c440d4a090174590988b8702e40197039fa86a606b581af022e8864662c781b381c3c49f6065381d31914448cc22a4a2459444205f102390d4301794862e031e22addabcc39dd95ec886b0e7a32b490d828d5f4358a1ac91acc86c2032e032f80cc0066207070349c0d2c0d4a066b816010ba288c7459b82e9915d685f105e521d510c0cc636170c4aec062321d510b78440d4a09017459098865c8ea90d5f4358a1ac90cb80cbe0330035ac1a2e069106a501d510b78440d62c781d3195b29d76073faf7cd4c4c1d050a60847e063787ea40a2035c9091905d2463f2311d188c9abf2564a2e9c67641b74932f05d259d5b22b52bfd2a2020b2091b655832ac9092405d2587da32dd19748661432e032ec0cc40d4606af81a880d5205d165588c46a403c21aa43c0bb6848da174918fcca8d42490321c95388d5f4358a1ac90cb80cbe033001a840d4c069606a502ed90b00c8790ba305d2462332a440ba28d46435221970197c06a6034b095fc5db4f6640ba486a10353116b863f28ec4188e864e02e23b71848da174918fc8ba7252a8cec820b205d1653da307894368c47429c234e848da174918fcc39f42490321c94ce0c474623217a40b028d2a434b21970197c0cb70350819a8172e8b3a7b9b040046afa1ac50cb80cbe065b81a840d2c058042c0a2e5d15cc0ad61035040145d322b280e9007ac92474a53610b0d5f82e92311d188c85e9187da32dd1974865c065d834a81a8c069402bf21745166cc3fa12368c7e42df0246d0ba48c7e64fc214d814dc0a6f072501c981d0c0744076d01eb00f640f6707b581248190e0f6f650a2142409700aaa468f21a450d24865c0330019880d4c06b206a58311d188c85d1460f02ed9185e787e0ba48c1e0623a42450d628bd6065f2ff9854f21e21142c4a04075b229ac94183d9f1df70a9e450d078643b38450a425c021ac90c02aaa12de0aaa468f21a410cb80cbe065b819c00d2c30570243321cc242c285a4f6c16f0eb0c31f91abe86b2432e019801ad60d4a0323232a82e8c100112368a9e42e9231f992c8863124da2113011360e2f071b8392c0e500e5e03988399c080c0e6b64df82e1c915a49ac2494831191cb68d5f4359219700cc006a606b583528176c864645f7032a80c64058042e8a391d10d6096b04b7814c8935c1c660ba48ba705c3831f9936a0c46432a019190d6c8cbb3ba5056992710400448db2615119608cf025c49aa82de011f9960c174990ea31fa0ba48c7e64c70311d188ca330032a02fa8933a8c1b030802ed92129148618fc864650cfa35ad183c065c87a905d2463f26afc0c8ca19f46b5a17a40cb80d2a0b030c7e46afa1ac90cb8066006b5835280ba28caa231f497324bea357d0d64865c0330093404b0044f60ba48c47462328cc017d444f24a09030780c2045490ba305d2463f212d823009b6f4673a33a90ca80bea065f0198837160d4f035c054d4623c1749922e492f45d3815a492840b8624a53254c188e8c1b060f1255892a313ca83de1ce808c045a586afb24651d8c46010ce48ce6432e032ec1a5406948093240602c0a34a90cb806720353035ac23011dbe080084062495a35190d48c1ef032e032f81a4e069690870d5f4358a1970197c0d27034b015f915d68b873b8d0b8705c312461925404b890891412451f05d24ee3273700cb80bb646afb3ff8200a2e9915960566039503dfc0f820f8705dd920ac75d4775c8c0412e241cc1001123688ca046581198119c08cf049301c600e720e87074703a6c1d3e075204038203809200754645102e1c153c85d2463f322b491788d5f435821ac50d64865c065d832f80cc0068a0353035ac0d720cef0338033dc0d220d4a05db219190be20ca70617122f90b901d9a065701d310a4007414299031bc097005d2643922aa90b78047e029e110353f520a7a073fb23300918c8c84435813210b0085f813970c7f59e12767118b67722091889165110821ac08e404e61a860d5e51cee9d48600305d142a88caf863f23119915e219f4323235ad0d6c865c065d835180d444878025c05d18617012e19d5c174918fc8d2a434b21970197c06a606b581ac4176cb9070c8d05d245d3815a4170e48964695a1a5919760cbe035001ac477f616c218fc857e42c0b2220188e8c464db98307887fe865c069381a981ad643fe0c8d0c7e46afa1ac90cb80660069381a981ad606b906a50191987fc487722c78aeb864f8c7e82b90b978617afd882a881740657c195017d4867e7c0810020800891b446581198090839ba0da48da75efc81af01afc3df21e1f0b7704479213c89c673da08008836020c89eb868f21a4148061a4618fe8e2681c306f8437ca1af01af606ce06d3076702464223c0b540b7702bb1037d8a94906b48549d9c86af90ffd188cc56411e821ad9197606a25fb147510ba30aeb0afd0ba642f081772276c35ad0d70865c03310351819d51696142d202608028ba642b082b2815960566039403a380edc07c107c382eec142c0f8a454f229ac0b78480644b5876710da485a9035e01bc4902c481707bbb14c88ec2c81803dd2303c2c44c3ed26d4163240842fec0b1007ba566ca7745220ac3ee901c48090f750588460788ae08ec2c5411ef543b451ae25a7587dc16a48f968bfb025c11f941ef48b8607bbb1ff08b481eea091c8c7f42c421bc50de48de662a9a1af01af606c003890aa1c0dec0e1b036801c40215a091a4bbd818f90954063043280598824722e181eeec7d703dd216210b5406f262a9a573d1af604a8025501bd82cb4246d0bfc1dd145ff81a991a9e865c065f0351819ce05b823a005d185c303ddd0970048e63d9235191a94941220f7819700cc044f247bd232dc0d6405b80623a1ee9183405aa23c2b1d858aba84aa060795cf85c3831f98f28064646b5a35b90d70865c065f019881994066806af8197819d40c47460d0246d0b8405c4049731e640f7485b8187dbb71a3c2a16a81ef4c564045d44c9863f31e0d0cb80d5f0623a311918340619065583de90ba285b802e101ee90b540b0f4a4e0b2b848da17490ce40d270697834dc0d4c0d6b035c82c588ede07ba63b603de90b92061917ef22ced0b880bee32db05b82108a8ec48ba416a8161ec55d4379237991af606c0037b01b402ef605c20b2d0eff4a5ebb6b82e6031a85b3c39fd14f5164219bc8670432e032f80d4c0d6b0358c529835081a981ad70fde12368491239e219a119ae865c033101a840d4c0d660bc6b055854f28b1d097204ce6e1d091b6287092e82e202e1ded1c311d771a311a0800891b444b811304634246d18fc853807434720848da24b9200a8cea432e019881a8c06b847a10401448d2573d0d9c86d0456d01af00d800d7706f3020bd15de16267b2e3bee7b4c1746170e05c4032321528497426e85fd452f5db650ecc75dc31f9130c46730ebb213b8151e40650c8d0a8e3aed040145d3225f812fe04c0026081ce41db40ede077581de88dec8b6f237d22de80ee085a82348a2a9c2300c3bd19cf075644b7919a816ec1dc2153cc6f34535c6dc854f31b7912d60ab602af016a48a843b6c43ab252f53b388cb74b4e81b490cb80766435e0357c0dc40c47460d04f9a34791b640eac896f02d4c542a35a11adc153c84b802d48edb1297a8cb7432f219852d3a065c065f019880ecc8d5f06b701aa4188c8c47430b03068757c43b20767a1dc9142e050446e521af01b2e06ce0371113c048d421ac097005a976d70a9e42a282aac155c04b802d48edad297a8cb7432f219852d3a065c065f019880ecc8cca03340357c1adc203e035483119188ec1db030b0306887640ecf427ca17100dc4c4c9435e01164d94416a08ceb084a154e0a5f052d01d591dac8a9e42d48edad10d604400a5ea1dc1196e865e4330a1970197c066206af835b80d520c464623aeaf875ac8a971d9f05a80b4ebdf582a30269c8b3421ad660c456514be3e144354a4410ac450fe02e8c16a00882f802123684b002a50152012bc05d146a3235290cb80660069b81ab80d64059e3e7f1d8918fd461a44b7918a08c620a16048da31f98c58461d188c118a40ba2959305c3017100b90462743de23dd9125c857602d50339d3e308589606fa32f87b7a8caa065701bc511d60686053d01af014361b51429001e9118de1f12142c462c23148180910fcc1ae0d54a57d1aad06540c450a5f0c050b760f89091b463f2564c2b708b8602e201970125c9c3246559f1886a3219700b8840160eb8c60a8c130ba6463fb07c56f2886ce4368a74cd0af006bc036102f290e240711062d1bee8e9b8a9e83e222a7916f445fd455f876710da48daa435e01b081c3c07148a990ba653868c7f854f215f00c0207c4477f229a8097005b822f4028588bce078a450d06fb0820444ff0eb90c7f4e40b152ce5bc285a2e2d17148ba01b4d054f216e08b9a075c54c48a3441e6e9f530f6901e918b7e850c0793a15183aec8d1e4349219700cc40d4b2b6f0b6f02de01d718b9215b8432e034aa2e341a91197c0696043fbdfd84359079916de05bc1efeab4ec3ae41005174cb129211222469091886d246d3272c511f606bc06bd82edc105e86dc06db821288a7431f90ce48cea432e019881a3c06b80ebb22a3c3235164448dc31f90b701dd146a7a9a35197c05c93305091b463f28ec4188e8c4662c6818400c32064646b5a19701a8c3e460ba309860a2505d145c39d9a8623a1840e744184014fc27ba0a8c75da18de047e024622da938b21b3a08028e07470721af00d8406f103608469c587c24b9123685d2463f315910b940d5f45c38197037348d270697834dc1ad606b904af02c580c8c86190657a2ced17dcbf7a6e0e246a188e8c1e0623a31190c2006190617a19f82bb1154c587c10051aee06fe0a1d082f86cb81b3811d4246a170c1ec2091c86f146f321af00d8006d2036816cc98d08c7f8e4b063ea2a20a9e82e9231f9176ca19f59d006a6829a3187847dc1e382dcc525865ba19790cc2865c065f0198a2734381c1b7c040145d3213b16098276a11740cca033444c9865ba19790cc2865c065f019881abe0d6e03548311d8764311a1a3c94100d230b86876f30521caf0d464eebc0c886afc50886a32351d0d488d4a432e032ec197c0660033901a281a4e0d6b034081a200d2c0d56066b01aca0554257e264c174989e48bab8a131e1989fd23b10623a31198a028c7e4320032ac451e174618fc864e45bd1d9c02de4224848da24b908b9132616f4d11e0dc48dc6435e035ec1c0e0dba0ea409da91d891318623413e5250c854084290ba6463fa3058182e060c064744dc94808a9e86af835b80d525e1a0db886de435e01b001aee06d20368343d87cd288703e841001118c8464421408be848da24b98992a632022d026bc89980aaa42910f6f853fc15488990c4c71455449508010a1b3a31052c0a1d091b463f22e1c0b8844b311e8219191a8c8d4a4655819580cb80660181f032dc0ce40ceb066b1124e245c100112368d6b435c219700cc40cca03340351819d405d1522a31278125cc48b44af810688ad4357d0d64865c033023ab82e8a1710299a85ac432e01a791abe0cbe13158c4684632f71c463c24b94c6404b1422d010011034841a020e0464a1ffa19701ad60b87220b21ac90cc08eb20800891b454f2232c08cc08ce046783a7c0ea4080704070247c09200e7a6230039b912de0b8603aa30ffd0cb80b8706b5910590d628cbe03380121114ae0a5f052d829781cee8741473fa2869efa4120488848aa705c310ffd0cb80b870667035ac882c86b04358a1ac91acc8cbb065f019800cc40ccb03320352819ae08ab02e8a7668118c8464445f2110909c495ea0ba48c7e425c02e1887fe865c0667033e80d4c0d6b04ed82e1c0c8cc416435821ac50d648d66465d832f80cc00662066581a201a34066403488352819ae08ab02e8a231908c89d9a0657022f908848aaa52bd2446414fe84e105db2315c28a41749188e8c4651e82351d451e8cbb02f4817a1a06410011236c3bf446581198119e0e9f03a90201c123e0749473d216e009710fda170f0f520ba48619061702ed961fc05690afd0c464bc32fd8a1e5039b9170c43e2073bb0fbd0880901a170e43d4432e035ac47a00c464358235991976066206658335c115645a6153c8a1a029a10f5539e88d774360a1af00d840e1e070701d513a907286879c1d520ba48d3f03560357c188ec3cc0c251e190ece422482f4017a42d8421fc120e8cde4338219c50cb80cbe033001a980d620d2e20af43b305c343bb865f01979eeec12e087680ebb42dc851f80b8814814bed05b8843304b8875d05d251890c7e83672f73189fc2a798738886b1db610e7c0f9007ca03c0214d039e886c14361038381f2c9d4850af05b805c30901a108d0e6884363c5e153cc21b03e401f28845807805db5a3e5914d64384511f252f5196e865e4330a1970197c066206af835b80d5241f0188f091b454f22e181f16c313455f82abc09741d9c425c81b491b4c8da74a5ea21b80d780d7b06bf032dd1974865e465fa19851b2e06ce06f5838581c340e1e06e581bb01bfc06be06fd01c140cb80cbb065f019800cc40b5a0334019e81abe0ccf068b035b81a1c06a90623a31192f0c3abe060d018580f8c879461970245d866c22cf5163a114484288af60230023190a203ae905b5a2839117c895e050d83d2d0c6209a604ad0a468200a2e991094082f447522bd8133c1c5416d7040145d3231fd11f6047e1163adc391e9684c202670267c08480426052d0139117949cb144d3018d80bf40a0e431e22d9d0b4205a20318219442cb41005153c8ba6463fa7d4c8542c2d1423e023ec3e7642eb43692369d0da88daa435e035f80d8006c206cb81b881bb60e1a070f01af80dc20714210a020bd215a084a2176a2a1c19348c6a063da18f117ae18c2153cc2d618ff0401424722a7918fec220425122a18115e04710417a35dd0d7c86bc06bf01b600dc40ddb03700389c83f810ad027c213f10ac089df46151bbe824722a79091886ce46cf2367d0d780d7b06bf01b480e2406d906e303778215a42a402b021514855804a24457811c408e40f3a4297052f5196e865e432e032f80d580d5f101f0311d0c248c1a05e5a099824722a7909680a9b0ee621e51193641db297b048e454f30a1463fc1239153c8c7f448d21b391b3c8d9f435e035ec1afc0d770369037380de80712036b037180dd406f603808386c1bbc10ad213201f19162e42772140a2aac150e0a8614961e48824722a790ac0c279025122a6c0f2888bb379d08af02e109578200a1239153c8ba6423e023ec08fc04a24417a287c150c08af04aba893444a40b8e05e5218c00c6c73be091c8a9e463fa52f5196e865e4330a1970197c066206af835b80d520c4746232eaf80f28c24b423e01289150c08af04aba1581171c6efa091c8a9e61228158184808a9b3503048e454f22aac150c22d93c91048e454f231fd0ac08a9b02a701289411a8b8e193505d2463f235191a94865c033001a981ad606b20623a8c4862342a790a680a1a2113276713c323e5a1f2c9e1918c30c4fc0918891a4200a123908f808fb0da69f4482dc02e1884228d46520321970196ec3ee115e08ae11d504e083f505d242e8a2e1c0b883b714a66a19701a5406ac06af8311d188c861251e822e9c0bd206b642bf232ec166c069461fd040160f40ba69db5a16e07bea8cb7432f301910cb80cbe06a3262b8da6a6ff9d5f0c4686a3235290cb806600353035ac0d645e1a17b4084a09a30bfb5e51219d22b309a617f5047c6e1d06b248a01ba8865b81a9822b3077216deedda2b10edae18fc8cb7432f21970197c0d5f06b74103876dafff82663aeb85e5232690c388b2a837e87be07d583cad170e40d0463f2339d19d48cbe0331019780d70148103232186a021c174918fcc15c42ec017500bac0c8603c723cb9673cc1ab43392339d0cb80cbe03340197829021e801edc9f18a064017450b8405c820cf219700cd00cde03550180910fe3db9189d3e4c865b8341829023e0b42a80154814bc0a5b03ed21e810f52c18b0301235591aae8cbe0330019a80ce2f9320800891b4247231fd0b88092e425601170095c0c6f1ee6a19a50cd48cbb065f033bc0d020670034b0241d11ae046e05af8206909900afe442f028190c2c062004f7a114482c686bc06d58387822880c7742512316d32a412390da422ca42512316c2288b94c18ef410020a206cbd0f1441552068304bc63f431f982a08672432e0357d12fc31f90c9c0c4746afa1ac51acc865c065f01988196e0670066bc0bfa09e08d7122fa14816068232dd0c20065c214f040042e9231f90ac40564020282ea8175c0f276081215f0825241274339233a90cb8066206af81ae2081c18404c3e311e821405d16088a29782b80091b4334033b80d000d3f06b38bf850990062c208aa252c4cba89fb118d091b44972f6e5090416c21236c044432e019a01abe40f0607b0c47863f235191a94865c0330035ac0d6440990c8d07b9443fbe6582e93037517540bae207d221fd70a503c90d488cbe06ab060284f5014f8118c845c125d06024ae006aa848da31f90cd00d1e0555212c0195c092e43232252c0d6c88c6465d822ec0d4489f21c560ca6193505894e4e06f1a068a19c919ce8cea432e032f80cc40d46032f01ae0290223d080870b87048da31f9819005d1605f0191933ba895f24290d464352235290cb80cbe0330032dc0ce00cd60a40be4ca057091b848da31f97c169481465ba19790cb80cbe068f0351819ce0d6e02e8b02b40c8c8b962429091b463f21719176c10010ba4840c025e025ec097c071c03bc8203c17560baf203b9026d0c04887f7bff40762035c097828401868623431f91dbebdfe604081919193640650765a3bdd609e0b760da68767c8108b0e8062b01da114bc0a7b144d0ef7582782dd8ead418681d9c8ef7582782dd8369a1d9f02e20771c39f01daa17f701b2153c8c7e45078143014340c464623a3b391d96861036b74036450b021fc5d6c8c4642c021670575c14253254246d0ba48c7e465ba32e90cbc865c065d832f81a540d4603560357c0d280ce706b7017450c42864e032322e580b92092e45c581849174e05e9187f057e8200217490ac40ac60afd24d04b013e45452b82a980aa00a5f052f0296c7cc805d142e10172080688bfb7cd10ef746078edf85d3231fd804a85e102f102f18192c073203a803bb80f803e67130f82e1851a4311a801a077e076501d900f0c0eff039e01c781dfc0f07078723be97cce078045bb0987c2b7e0b86062321e090f02afd202bb016a981dc1005174cbff74417025dc12fc097f073b03b6c1dbc0776077b03b590ef8be6702e2031bc0ee08b760e40813a97e0891520802848e5fee2209c1054044e0228012800e520e6a039b21c9118de3e67072ba2dd84c3e15bf05c3018890e5c8e5a460d015d80b541b514a410b2f8247231fd7f4e84a1029c814e814ec074507ad03d6c1edc07b847a3a3cd97cce05d245d323d7918de0b761fd7a18b84c3e15bf0adc22e18188c862243d8a19700f6085e602bb01aa80b5406024da8a17c40d780bca4378838390b1286c203609d9f97f6a31e91c3c86bc06bb8375c1c0e311a0a510401424722a797f1684160234011a408d408d6049f03a3c1d4e0eaa43a121d017cce074a45bb031bc72b40b6a4295214a50dfc89ba055581af06002d63e0ba4bebb42be0fe1117540bae0ae02fe182002100512368a9e42e9217107e8c0ef707c503d590f44a45457b9024b90ce48ce7432e032f84c3e15bd0a3f02e18170e0d26069f8359c0d3c0622575b2119138648f9e42d60179808b204510453013c00c58081a456b816c1109e08b6046b81e61152e04da02860fd303b3e082f4e7b22b680998105b1b750d7a435f235ec1afc0dcb03703ba28200a2a79174c8c7f5f97a2f1c189e06280315019240f5487a145bb0c12560608e1e42a0856fc0d782fed5f05235dc0998ebaa7e588f7f05bb301a922a2123918febf1742e08987c2b7a15bf05c3018895d6c846447cfa1f31183404590228815d80b540b47506d8b2f9f870fbd97e260b765fa5040042e9225e812f6080f5b790400454f217490a183f0444bd025ec17560baf17f20ece82002246d5ee4092e4339219702b7a15bf0a3f02e187d88aeb642322ee64e194246d7d9cb0e803b40bdc816ec0c6f0497272040ce484ec432e0987c13740622460d0100112368c7f43340f6e45d6c846442e202c78125c95bf0a3f070c93e3088a6065382069109e08b61f620f5cc215a0c9a5f668c3a17c94fb2c61281e42153c8c5b02a10eea1194c8dba46bd8e2b854f22af80a180791479522dd818de057616a98c7b9f328f99c1dbe07ba03e503e3c1f2c8f3a47a5a9151153c85d246378fa247d303ba84e7b028680f288f1751a70bfac23a2062242f302ed90be83e9d432e01710a66c19a05d6c8464445b013c96de41749174c86dc57fc21af00c5c0e07130f856e117948622432e017c40bcc06aa0c0504004200a2a790ba4a61f0ade856fc28fc15b845c3017100c44aeb64232219705ee405e60e192b90d45d488a60f8c217c410348ca70427822d8772e0794426d0143009d484cc5fe3261f188d245442ff3dff970a07b982e9235190d488d4a432e032f80cc00cb70339019c00d2c0d56066b01ac8188c862242f30f941175c3dfd0c0505d25f2622ebc7bfe180a0800891b57228bad908c8ae3a125d05ca24293de71f1a8f82d0800891b42e9225e812f6080f050b0c1ac0b88092e4339219701a8cb6f2080085d242ed0101408100a161835818891236be1d02e8abf58200a892e432e033997b708668065d856fc08c886a205cba27a9edec35195bfe76da14ce0efa5830056e111bc065c066f04869f03a9a357c0e86a646a7a1970197c0cde0673bb6d850b3da7854f21e1914d4c11609c0050a08acbb6b82c0a1601107c042e1035050a7bd10a165be70a16188d040042e921588158c2bfa1b4e9bec46bf01c14835c89d9ef4c303ddc048a30ea441b700d7c070508359daf848da74b5297a095f0922046482d401805db64357d0d6286b2432e032f80cc0067203380352876da17460c02227664d304ec588d09da86a32c1810cb80cb72b1106724673a1970197c0cde032f056202434a34589ecc3ed75b41af01c0e75226f288abf1b991d9c820c88ab82002246d0ba4840a044b81130176ca2ef118d050e0a290c7e4320032b860ac53363e1a246e0ce4865c0665019a008c88b861157091b43532353d0cb80cbe03340347819ce2eb64555225784974bf5983bc246d17140b8b10cfa2e58497416a5ecfc562190b412e03a2abb6b51118d1e8835a4278ecfc19701a54d03a174cbbca1e0a81eb90b503cc644d301370137404da03c9214207ae63d77075b225bc77c28f6f436e21b790d7806c0070381c4017948bcb1dd7a19701a3c1d15452f0f3243cd4767009703cd31eb78f6f8200a2e990e249b3a1c4f0a9e45d3231fd215a3cfd5ea20f56c13b486dc46dda1af01afc0e0706ef02f290ac08a9a05258326918b4bfe2153c8ba648520f54113363d1245e5229281c0e8560435e0ddb8200a2a79174c882f46bba1af00db00ddb070f013490ac08bde4aeb0401454f22aac7a68082f46bba40a10d7810a4036c0134917963baf432e0347879f87456091c8a9e45d32f479149c08f70251215107a4a899b05e52381d0d780e1a070f1b6885d3227690db8bcd857fc21af00bdc6cca18febd1204ed21b710d780dce06eb828780a52a5e0431c81949e8641005174c899b042502f29210e122a08028ba644ed21b711b7486de435e035ec0d800e07038401b40179485f04425848a8880bba9824722e99170c0f5f5e75a35dd205086bc04cd82f781b2e06ce070f031dd149c048a425488ea8200a31fd21a2082f44ed215b80db88dba435e035ec1b9c0dd703840287879b0052952f0218e40ca417c2091c8a4e0487823dc7994999e174cb0341dd421b710d780e07038902f2979923dbe12ac128a215a062e06378c77854f22e9918fe84ec436e236e91b7686de435e035ec1afc06c006bb836fc1b9c0dd7037a0381c0e24071606c301b581b8c06ea037801bd81c2e0e2b06ef037d80da007101e2d812e0142c3c9a47b7a42b478088c6b0637032691794b5dc7811079a450f0f1a01d6cb0fc47b7a1005091c8a9e463fa42b479001da242952bfe115560a9a02a60243c11f40c9a4251220bd0ca20957422b3c6e824722a79174c8c7f4635831b80c720c9a45e52f1b51556052602a601229094484aa065323098170c3d7e091c8a9e42b02293d0a88996a0b74087f052f074551a3c86904348a1970197c0660065b819c019acc1b6153c896b055f82abc156c1d9c075b228580b74087f07b7af1200f348a1e052f0293d3a2a88eb0a0e86909e1a2132818de048e45d3231fd18f68a5657fc212c80c5c0c5b025122f291934894e02d88196509f08c3a13bf0401424722e9918fe8c3f05cf031bc18f68528452b2bfe1145e04b203170146018b604a245e5232691856094f04a7023fc0b6206594417a1870109c8b1705ab82cbc56f4ef2c1d6c896f050b0eff00f348a5e0e8aa34790cb80cb702dc85205dc2c150813340a3645238560854f231fd5ff08c5b064d22a680ac085160a5130e81edf05e8188f040145d32269809b809ba026d020bd1794879245e58266c15b63baf432e034781abe1d15452f03dbd0f34862e02f823068188eafe8394f09da4e7b013b1775004c203c92269809b809ba03cd2142021480a5e0e8aa1e211a3c8d1f432e032ec775e8681060f04f68ece3bc08200a2e990da48da7435e035f80db806be03828c0e04ed42e9977568d77435f21b050d780d7e036101b701c3c0e270707013b113740bca47b7a2de888c417490d4c10b908420bb687b7a2de83e72c3f2174c89da427624e01133409ba213f09de140f0400454f214301434079243c4211915d6c88a6045b081a836e2bfe10d78d77214b6052c075b23dbd0f34888f05bd2989854f217490a180a1a03c921e210c300c1e176d0a5e046f07455090c941c0d21343c0ecf84e01606806dc4e40a1af018d60c6e1aee33c5882c81710170e3b711310a85282e9290180ba2a5fe299b2c62123704e0048da31f96a748b6f1da9212580a6c072603a203b5c1db407ac03d903d9c1ed6064206438d44568748a57029703dbd0f34b3be02dc07ae9aab84164091c8a9e463fa171075e68b7f02e0017040c980730074f01dd81efe07d403eb016e40ec0bb3d45358faf848daec281e7c852e1b360d9a8125c8b8603e6216e01f1e8faf5d8e03d3d151c22af181322e5872160c465153818580c320f9f42d5015d8168c86f8437ca1af01af606f10382223f854f211f818de0b6a437f237f91bfe86bc06bd81b080d9c0d7a06e783768250a0a1e19de22abc2464144075ea891b452d0dba86cd4092e454702e18455e040042e92782009cc89cb426b026ac452a85ea02630d678623c16e00b72d6f66d223945452b8154014be052e052d02e19d6bc295911fe20be174c8c3f023f031bc14acb3c2463da2fd80c5c182618de33bc46eba1bb10d780d7b070f01c10206631ee46b8eb4a67789b9c21b706bc06d58957848daead0125c867246732339d19d4865c065d832f80cc40cca0334019e81abe0ccf06a781ae0188c9786757905d24a9b8c7e82002bad908c888ab4201020e8117c89fe1395048e463fa12b0173e3a9a429d029d80e8a0f5b07b703d1d1d6e87b85ca32e52c0f62847e06378cef10aec06ec46ed235ec0d8406fc06ff9f828200a1239750684160234011a408d408d6049d81d401d4e081e0208812601d548e6f43a12d780122c85b8036727ce545101d2a7340b94b02dc0e55473880c464623a1858183405c205c38e8785d6c8464422c8116808a23a6f1d35a83103dd41005091c845010700e57854f22e9918feba555d2c2313c0c500f1e47db23cbd0f5487a159e10150008fc0a971046a7ced110e73866f803a0c1cd40f1f820022a791e2e87ca03e403d2d1f2c8f3a43ca21f19447c0c6f02a002a5c08fc1fa91d1a219701994067a0356022ad0c248418041d02f2c1394a09844d301af014ac8e161ae0257682002174918fc8cb70353035ac10348646420c030b8176c8bcb104c21af00d8c06e2070b013f16b80208d53c8a28b9ac3410010ba48c7e4334219a50cd4865c065d832f819d6067806b58356819ee06464309230b80bd4e776153cb9a8112223e990f44854002e9231f972aa079842bb011f873880c464623a19380b8439ed432e019a00cf406ac175b2e76d0c24845a065d22e9c0bd40cbb0ef189ca82002174918fc8cb70675819e00d4c0d6b0323230b8176c85ea1ceda19a9197c0cf704e5284f826cc10015d6c8464422c8116808a2081a420c0e738411a9f3b44438137888ec2a793b3884ba06d32d4ad6e1c8d7b0244013781b1421aa080085d2463f2357d0d6086b146b32197019760cbe0331019e01ad606b90665833dc19ae2eb6423222e1c08b408ab4323220e8139484d942fb02fbc657ccef80f3c87994637815d870e8047e1ae4b794854f21d841d8c0eba038d01d790eb487594763a3abd0a8039475a1e0e6410b54394b1d7d040042e9231f972e40c4746afa1ac10d628d66432e032ec197c0662033c035ac0d720ccb067b8335c5d6c8464422d011701156883a04e5213650bec0bef0657918f8200a1239153c8c1a06378d758094488af1caa81d61142e0a9702e10e56872b8082f456d013380b3284fc46f7a1b08372423fc09bc295a1bae86ec435e035ec1c3cd73608b82eb64334219700ce40cfa0683035ac13b66e1a36601b5a11742eb6433424250bc6c16e075dc16e07af4246d446636ea1b35024b9095836eb5c8302e180b7238760200210050ba4b02642a5016e016bc05ae075da395c0f94074a03e401ee81f2ca2d802322bad908b4045c06232311d08a208ba111f08a75183405ea03e322f2c09cc867a467b278210cb80cbb0288032dc0d10081a4515a10600a78209b435e035dc3ba682620d62b8b8465f0262d00fc30b8623415f071f0a316116c011915d6c8c464623a114408b208ba030b030680b8483126e4c38b9118b010010802891b454f2174918fca2d802322bad908b4045c06232311d08a2045904ad02578117436ed460d03aa81f4c8798439b0e1d816bc05ae02bb0285c604ca29d515381950179605ea0273219e919ec9e08432e032ec0a200cb7034201a280d10081a428a228ad0830050e429e0826d0a4486bc04d3035dc0d88082f447d886a918b38ad82e92357d0d62a13c432e032f8185c06b9067b832bd17de272e0800891b454f21749174c8c7f5c3ea18a00c520e6a075382ee845b00464575b2116808b80c464623a114412bc08ba0797a30680fa4b711450b8e1d816bc05ae02bb08a750bd404e6433d233d93c10865c065d81440196e0688040d228ad0830053c1b8621af104dcdf007050b84c1c3aa8b606e20a2a75be58c7e82dcb872854f229acec7c10010802891b454f2174945b00464575b23119188e845104af0116808b80c1a05c382d780b5c229d515382f2c0bd437c643ac21399142e067a467b278210cb80cbb0288032dc0d10081a4515a10600a7882820802891b424722a790ba484680234811a811ac093b040f01044093022d8175b23119188e895e022e039f96e1e8b8705af016b8142e0a6b114ea17a809cc8cf64f04232ec0d100a2b429e08ef92b9c2a79703eaeb6422e016e41cfcb70f450b829adbd8cdf490aec0a9e42dc8e0516e20aeb645358de8d08b80a170e430a9e5c08a1571bec41001123685d245d3231f96f8436ec42d508b6008c8aeb646232311d08a2045904ad0257808b40616060d02e1c16bc05ae181328a750ca80bcb02f5013990cf48cf64f042197019760510065b81a100d140688040d228ad0a288418029e0143941368522435e026980df00e070384882611694903305e5216c85fd42a790abc0a171bca01d6108b8bada153cb7cc450b8bad91174045c1e5537c26f8d064003270327c660a10b0188f371245c38737037c2bada153c8a6b6f470ba6463fa1828182c0c17030601cc80ea005dc064703e692e7caeb642d5022e83e84de8d1d2e9cc6575b21b390da088ba035e01b001d348e0706f3015d80b5488fe0802848e5bb50de050aec3794444f011401cb4a2d802d5031190c2c05a45118142485d327d4c20661b4d137fa1b390da086d14e99a1af00d8006c20389037980e2210ad02c4231ed0bdc7152091c8a9e45d32dd1c6e0a9f53081986d344dfe86ce4368a1af00d8406d2038901c44094490ad063da2a18115e0636116824a38200a1239153c8ba6461f82e78157e0ab6025d0dd146e8e04a243692369d0da8b732435e035f80d80057902bc01b880de20deb037d01c000d7c070506f5020bd17949033058b82b6c449a452a0e5c88ba5d6d04014247215d86e6404a2422702278113e0450072d28b600b540c464623a1858183405a444fb2887437c42e990da48da7435e035f80de20e1e0382840cc0b10863e42f71cb1824722a7918fe8539029d029dc45b00464575b23119188e8451022c811700c2c0c1a07932285c13eca61d0a0d05b91d7d05b91d8d05b90e3505b91cdf0401480f848e8200a35dc0dfc082f447d8b6b8246211c4ee9c3e5d0b9433be0fa982e1c206630264f69015280c320c4646afa1ac50cb80cbe065b833ac1a4e0d2f069b833dc399c1cdf05751ac082dc8ec782dc875e9b6eb6de863f2d670238484e6432e013101abe22b406232311d206006106d6705b91d5f0a9e5b5f03c581e3c0f1b1b35040211c7e0789073d816e01e2eb6bf4557815783b388da6436a235ec0d8022d8175b2372c0dc20c46422c8117013bc061602830f0f9b4eb6b1863f2d670238484e6432e013101abe22b40623240c0455e219f432b201e85d3231fd1e3e9d8f0fa9840cc369a26ff436721b453a66a2af035e01b08604c871203888329c215a270018f70a9e4535829980a620f1f5ace0d9b009cc89cb43cca1310130e442e08028ba64417025f812fe04c00260838e81cec0edb077783bd86d02b660454f229ac3be4246d6cc407694297088cc6cd807665b35024b96cec86bc6bf10dca054f28b605d6c8c46422c811700c2c0ecf450b850584c30d670273419c919d4865c03310357c0d700c465ab18c4782880d97c0b721d5a0902365c02dc07709b1ea11f808f80ed6452d088cc091c8a9e463fa1df16c8804a24369236a90d7806c2037481c50455e302646538326918b60542146d0a9e42a0811c80a348dd646bf0371dafbc1df1153cb629455782ad80abc1d9c4369236990d780d7b11ae01b880dd8076659de013e11dac8451052d224e854f2d8910a8204720eed051a9b042246d091c8c7f4318831bc18d40ed6452d088cc6bf086bc036901c4809448c9a42560326c125cb02646732339d151e0cbb065f019b81a2c068644f70a9e5af803b5914b422331afc21af01bee06fe1ac422d6816d68c5b02a1073bc6bc2bfb60dc4235c116c011910ecc8c474228830689434c1410a5486bc0376237690d9c0e1e06bd81b08091886fc0713037fc16b435ca50d50b0709190a9e455782ad846f895ce174c8c7f470381c4817948c5e193506d246d3a36a90d780d7e0361038780e0a07146b9707040713040cd43542c1c5b5c2a79155e1d9c46d32369d1af60d7e037601ba0f2bc2a79174c8c3f6b2b048e454f231fd16fe05c0039803a780eec0f7f03ea01f581f5e8760479f23d3d1f1e8c6f023f02da90dfc8dfe435e035ec0d9c0e1e06bd01c10250a26b5481982afd3b0420693c5a357e0cf48cf7432e032f80d4c0d6b03589174855fb58e824722a7918fe854c054d1dc983748a378ece29f911b4c860946bd82fd8e4fc123966c431fe174cb3bc4376237691af606c2037e01c101bfe044a45ad02f2915ee2dae08028a9e4e778cf080918a2211ab3a1af01c3c063c42ac02af8215aa5760713a29591afc04303c59040146bb8c141086020be0ba48c7e433d08ad009cc85ea1aac219000cac0cab10aba29d8d4e0c7e82002174912ee04bc04bd012f80e38073a03b601db81dd40eee03bc8272919ec8cbb034403bdd6a8605b91d570a9e4535816e01dbeb3be03b4214b816bc05ae0a29040042e92d4c50978097a076b81dd01394b3ba68b1351f1a922120420b20f6f02e233f283692369d0d780d7e036701af8250a245e20b235111a902297c763cce999f7c2a790b883518452b829ac20b2351167df34621a7ea16f020b2351119f7a297d30bc31f90c840c87075b2297da1d41005091c8a9e438221c151c1c8d7b06bf01b081b5c0da7036081289105e854c3e8734c55a7b22dec1dd60f6607bf03ea9a2e4d3c10a6c0eda03d601ec81ed6d13e67de852e052d0d3a51efe34b716338f8f8200a2e99187e34cf4417025fc09820edb077783bd80bbc05e003b4a3b59696e0c6f023f014a91bae86ec435e035ec1c2c0e1e0713018254354d32868be8f5b1a5b8b19c7af42e99178e34b703e52901922a44164697434bc1a5f0d17d1ed634b81d8d0eda1a5c0756829b0d2e075bc1ec80ec08a5f67df048e454f231fd090234a245bd82dfc0b80073003bb01ec80fa807d619f7a29681e9e8c6f023f02da90dfcb46b1bfd349f47b583ea99f941005174cb47d44bf813041c740eda076d83bac1dde33ef4297029680ed28ed64637811f80a548dd74376237690d780d7b036101b381c3c0da6037e038981bfe1d9c143521231160e7e0a091c8a9e463fad1710a6c053a053b039381ecc07b419f7a29681e8e8c6f023f0cef11bae86ec435e035ec0d9c0e1e06bd01c10250a10330dab848c83a201d384bb8cfbe68b887ac07bf33f499ff2120420b2344f67e50c7e433d233dd0cb80cbe035201ac40ba2ae8a188f091b463f229bc0e4c0f67024901908190ed0b66878128514c4a40cd1c0e8705435e035f80d9c0da70ece30fc8360a7631452c17493a2a8d1e434821a450cb80cbe033001a9840520cf7035908ac45db417496816852e03cd2cef80f5ca40602e8ad0611abe86b1432e032f80d4206a6034b02e5d0b02858042b9015a45db43119681c8d2a434b21970197c06a1033502e5d1674bada3d04303f20c906a00b611d154a10834790d2285d1432e01980170c06a10359080e5172e8c2f188d105919fa23ad914be1d15468f21a410cb80cbe065bb21699f7a297c170e0b8619f4a4548a108174518fca4d018132ce80a66c10010ba48c7e46a32351d0d488d4a4a10a46cc0cb80cbb065f019800a5c0a5a1147a19e01a760d6b066d01a8019ee06b205d3816b00c8c8c464623a18680bd005ea02f4827290b6084d942010470870381c48206642ea153c8abf0ece26dc431e4763c451aa62618de047e0a53067a467ba1970197c0d6b035201ac45fba311a0ba486a446a5232f80cc00696035925ca82e928c94176c8c46486e06a6863f250840ba285c612c02c0990cb80cab20cb05d2463f217600bb2062406250312c0c4c0c4e0322019140e680751075301de80f6c0f8607d581f600ba805d6032083218633284e0195dacbec66ea8b6f03ed2cdf166f605bc18fd876299bd2297d9bb4cddc0b78335e0ec5322f02de076299a00cdc514ae335f3a6d091b43ed2cd1914be076242e2024b90ce48ce6432e032ec1a8c06a2197f0bf942e8c1b480e24292c39fb05c402002246d125c86724673ac6dc0cb80cbe0fbf233780cf4068c068f0357c0cbc103002732272d15549d78053fa20690a22085b120d1f1943392339d0cb80cbe032f32fd848da2478660c07da59840cc6114be052e052d01d890f4087a94637811f86644091b593f017450b90095f02e50bad90fa286684fd48cb000cb82791448b27f003e4c76711b4c8da7593f035ec1afc05d146ff037e80b9073ee645e07625935232f80cbc326903e4a40cd0e0a8e0e46bf01b081b4e06c10ece04a14fcfc295c645e74da6602c672153e219a062328848623c1f69153c8a6b18cd32f48334019e9169421ac65e68b6f03ed216e40ec49d361146a1b3995e2cbbd6478087e0ec507da448da21f80ec494bd465ba32e90cbcb2d3432e032ec197c05500271019a01a8c0d5f0683835780cfc05d146232311d12be05ca061ba27fd6190276e12368cb7465d2197019760d46068b017450b9005ca025701f453ea807a94637811f8658004400f931fa90919103342bb01c11369c16da627452f663d43276452b8297c0a5c0a5a03ed21d890f4087a95957221ac6478c6ca653a091b5952a35191a949e50032e0198028908a3e0ba285c4081d219c919cc865c065d87874f0f4246d0b7831b2545287ce4250a07c9593f017450b90095f02e50bad908fc0c6f0334219a919ae865c065f019880d2c0d6602c0231190ae20616175827f0018b62659122d0d4646a52506c0cb806601147a32dc0d5cc96a6464076259200c9390fb49d3602de0c9940f92b26a465f01979934cc41c48dc33dc0d2c04e6592089cb9928a1970196e068a03570c95c0ba28d4a4a0d81980451e8cd6035907808f1d4246d0b9005ca0257080503ea878f20cd00d5f118a1fbb83ed274d80b78323f432e0343c1a8c06ac06af81745188eb1ad4f0ea014913d04008435b23e89cc091b991e074d991dc16f03ed41f69531207a051118343c0d580d5f0ff004264623c246d6416891e611d0400448dac168641c865c065b81ab8642c8cbe068d81a400d4806b1055521745188c85ca0257030dd090a86714330019f009cc9e32139704004338033dc090c848542732272d083c778612368cde06a313c4843f0c7ec2074867258db8197019bc067a0346034781abe1f7e424321399155490303bc5040058f8a32f80cbc0670067b81219090a89cb42361de1848da1a400d620c464623a129844242aaa08008a9e45b78c70514ae07da4e9b2299c0a6407a043d4ac7400b88103a43392339919ce865c065d832f80cf40d16032f07694398e898a10350a8e04770768d0d148d16432e032ec19bc067a068f032e8155495880e63a14444834c67463388a9e463fa1f6963520ba6463fa16e04e1a1f260ce4865c033d01399435a272e14be052e03ed21d8953121e820ec4a98903d027f8084cc2afc3b3886d246d521af00d840e1e038a018f918f68c6a0d9e1cb198cd816e43b141f693b1e86ce153c8785587d01d890a68318c4e7a21b050d840e0e03ed275200b786d3662e28b6f18c2ac430630c1f6a3ea641ae3ea67522153c8ba6463fac5c80fb485b803e4a7d4c627a9b4d137fa2af80d9c86d14e99a1af00d8407120388a702946887da98828c459621c091b454f21f690b78298903d02c50d0a180a1a079721e3914f4315542a407b480f52852c0555234790d24865c033101a281a9613c33ea91f3e188c0c4e861f607c94f6906d344dfe87a94368214b00a8c06c00513228fd0dbc04c204d309d7989b0c4e861f6313d0f9306ce484db1298fa986d3462529bfe1236865e465f0339c90a47d4c3da41b4d03d4a14b0625226ff024621f2511d630fb4faa2743065d42e990d9c86d04368a74cd0d7806c0036101c480dbc071108568276909d8a3e618f7040148640ba6848da86bc68b4c4380fb485bc14c487e7d0f40852c0f6907a983ed216f1468c76711b4e8d7e0382875203ed419a80d487c2e0fb49d484382a35f81b4e1d9c02de1f53820022158575c8580200c8ccc2004c24114ae0550052d829780fb487a943d0216e4618e886b18730246d0b88092e4673a32f80cbc520616ec28a55225091b454f231bc10fe1481421b01f25196e8cba460782dd80cb80cbb1452872040cd00d4606af819e41a0e29124e7b01745188e84d8050d03cb912be09ff43c7213c84634c26d18de30c058610c2a03e4c303c16eca57e153cb0a803e4a303c16ec28a50e408c0d452249cf6055f028681e5ca76043c723879469c1030035e031191f368c361519216a83e8c2e18614805d14a0da28f848da12b812be2eb64335232f80ce0069612ba0907848dac2490b88092e4339219703c3a7c6218de0b7639ef05d14f9e8d4682e2016e41236b0774a40a21d8196e865e432e032f819940668068f035181abe0ce702e8a311d2074895f025802319155489ea058f08ab848dac1ac125c86724673a1970197c0668066f0197808c8af905d6d091b58318174543388d4a44ad0198019acbada123684ae04afaf7086a321a910cb80cbe065b819c92bf4246d0960095b433910b30801115b15552fd8188d073c46078eaa839b2303c38f4c0c824742a791dee8a6a0ec9099704cb10c685c3077185d3231fd189e062818f50ba6463fa313c0c5007d242bb2eb088542fd886a3216b10cb834ee5464913b0b130a5f1e1d04ec44dd01370d9a4725054f438794c9c1c420da40dd73bf5048e454f22e9918fe8c4f0314018a81cd40ea7180687aa863f219191ad68d6e432e032f81abe0d4f08ac88ad0188ea218433f040145d322b2c159c07c107a5231bc16ce86fe570c0dfe87c7a3ebd181e3c1e18f48e1e435e01b481bae04a242a61b6c934d862285d321788178c07325fd30ba64317241e8200a2e9912fc097f076b273e44ebc1a582c0c1b710dbc86bc036001c480e2010ad18ef082f4224a35dd0d781b1a146c9cf118f5061011a7062283a828d282e9218890be4311e3c3a2e5e0a008d06432e01aa81abe0602188d1c2808010c7e42e8a1718a2843c6938e03cae18fc8cab172f091b4ba52252c22d019c2369a1d9f02d4838ec5c90befe0800891b48aca1a990cb8066802d48bad908c8844c04a5afbf87372297d0b8cbe8c73bc10011236afa246a321a911a94865c065f01980196e06720353019c019ac092e48ac816a45d6c846444ad01168103488a7020e0be8c50b60eae42dc89078da69d9f848dabdb05eeeaf740497219c919d4865c0331019a01abe06b802d48119108a21b4d5f190a5b052f0799820021215090c8857499d1d9f02e1010050b720b860adf88f400f0287824311270c90b540576060d022984448884f0417a2118161c949c0b331b4d0ecf84a14757416a43be4891b44afaf6d975b21215283819aa2b7abada123684e0030002ff822b286a646a72353d0d5086a9432e032ec197c06600331033280cd00d1e06af81a501abc0ce7033f01a641a1c0d3e0330824b90b8405a90da684a140802891b454f22e9918fe9c4d08e888c385d6c84644e192116412bc095f022e011441156861602e8a30dd08300ca70417a217c086005b915ef23af90eb08eaf4288014b8142e0aaa575c814f176742a7909702ead42700180017fc06011129a1f241cac07ae03dc81f200ee00f8e07af03b7c0e9211594353235391a9e86a84354a197019760cbe03300198819940668066f01a301a3c0d5f034a0339c0cfc069906b7034381a7c0661175a83aed14d62ef5429703ce90b52230e576f0c7e42e20b3210b842eee0555215288c7c31f90a780c9f03232329c0b52040145d3231fd369a1c4d08e888c385d6c846443e323c5d14fe9c32422c8117008a208ab4288018580f28a23e020c020bd10be0430175c8bb115d8e86bc070d090a10ca00bdb0c610c7f438906cf104c431fd0c7c8e1e470fa1af01af60712104c238ac19348c27194d0a9e42ac08b80856c16a4463c297c5d6288da02dc84868a162cc8863d216d938b2387a5a6085a9171b81f241cac07ae03dc81f200ee00f8e07af03b7c0e92078042dc82a790ba4ae6242f9017d01f2c8a6a02e2031f95d128668466b2335d0cb806600331035281acc05d1431121938a66c231d08c8ae8446a3278b57284246d153c8c7e42e8a257c206c86724673233a90cb80cbb0331034781abe0d07035c018890c9c0b1e0323270c9195c04f204f506d3415548500052d81e511e96850c054b8136818deb886123685d2463f2987c2b2a2e480ade8231d08c8ae5002e8a56fc12be1036517527c610bcc0cab0c450400448da35190d48865c065f019c80ce0b8ee1236891e09cd8246d129611921236866806a30231d08c885d144af8252c81b440d912b4045a1267090782002246d17fe05fe02dd0b8b50812040a044b8399968ac10011236ad94082c8b889102c0817046581198120ea65b3ba32e145be704014e40813a90844082f442f829591bae86ec435e035ec1c3c0e2621770400448da17490ac40ac602ed03d5c080a0408057f234a90d2c865c065f019a80d4808c742322174512be094b200b091b46a321a911a94865c065f0198019b60670066b01191128e773e0800891b42e92b6a50978097a04bd83b5c0808080f16de235191a8e86a446a52197019760cbe03300336c0ce4068a069381ad01ad606b9066581a040ce00696066b0231d08c8adcf448f02368ee7c246d18fc892e4ee38257c12bc08ba04ad0319c43388aeb02a902bf90ad008ab5325013d90c8c8620195f091b463f217450b8815b84adf819700cd008c744af824b919cc9f18465d832ac195c0ccf06838140045f4246d18fcacd942490321c3ba29a404353235390d52865c065d819880cd00d460351019840ba28b8605cba7a016bb42a790ba48c7e42ec017640c88064503a881de80f6c07d80320832180f0a87da453506d34170c05c4048dab5d50cb8066806a30231d0ba2895f081d27c613d480b3a386504004200a246d196e06720357040e95a9005d142e40257c095c08c74335232f80ce00696122b2241d14bc0a5b05af811b80f4087a9457f2206918de0571042787204105e84cc16a926d4870f42a79174c8c7a540da316c0c5c0abe0dff82f29137413aa1a8e8d4a4a0d832ec0cc00d5a066b01ac80c2408c7431126c5008b830de1a54a57d0d2d1dd146a7a9a35197c0ce706b70246d18fc85c428e72d2603c021e141df60f06071d839dc0ec80efe02d42cd9854f2b4750ef407b603ec01d890a681cf44da687da82002246d0b522d14420481028112e0e5651781dd1968683ad81d7e0eab03ae039b859b23aee153c85341682a1ce41d0e0e9f0e7a26d343aa4b3fd12ee076c0777073d1369a3bde20b22ce8429b03b681eae0f6703d7273d13ba286be47b7a1a991afc28a50860a19701c4e079a468f042b43a2a852c0e828f469672a3b7859b21dc239e88d77435e0387859ba07c807af06d347cb4b3651eb407c00dab07c4848da69013ba286a646a7a1970197c066806a30339c08c8accb44af816e02e8c491048dc18890c80184a0c000bfe030081f241cac0edf03a4a2ea85d3231fd178e05e403120313c0c500629073381d481d4e077907b581f081f542c661640a16a4142c04b8048dab24c0f9486010ee8a1e191f6c86a646a7a1aa518f4865c065f019881c3c8668066f0339c0cc206bc06bb873d01d8c85ba1346ab240d204b0c01d8cac8e58f304645302224388aca1a991a9e86a9432e032f80cc4066806738198423a2230e02dca631825c016a458dc0ec6450b0b1c558ea8a5f07db21e1918f4ac2d3b3f2c7356361d9f83c3216e5223c1f290b740b874c390a1616182c6886bba1af01c3c0c7a1f6d07ca51ae2414854f2295c15762c5f1f6d04854ba5012b849742a7914d60532063b229a81d8c87aa470f21e1912de06bc02850366c0dfc05a90a108b1202b522c4a03e5216e9116cb1102b7e1f4a0c0207ca4e2681f490802857605b3a2dad1734085f09010ba6463faaa6d10d62c2c160a22f1c0bc80c4f0314039a81d4e0ec643e523ed918f49285482e0e1e8247231fd16fe05c1072f01cc01d360e9e03bb03dfc0f988f8f43b024600250a8d7a46bd874b5389a06f9022c83e7d0b540576168f0a9e55ef039ac0ef80ec743aa03e281d54073603dc03e791f2c87a248c00221c250aa9ff117a28b941aee8d7a435f235fd08a20fa64e96a47440d780d7b06bf01b000aec0459078fa1b381b5606f1037c837f81b4e0dfb02a002c39577a9d9c05ad0164457c205b4448b22e68f9dc123908f8090e22c72bd503aca3ce91c8c0f3603b481e700e800f3f3b1f040142472aeed112c089e0228024fc0e300732072ba396923001c4d08e881cb90b54057615dea1be10df286bc06bd838781c4ca1aa0b48861638650ba6463faaedd0bc4a7f208028ba655d422b2815960728074703d6c0f748f7748c0071341ef485aa14380b0e8200aab6856ec0719073703aed1cde0eb703af24600544e1c4d075f215d8571a86bc03890a1a90e2086c006c783798161c884602b60112110be826208028a9e45d321b180de20e1e05872a1a95036884602b6038991c4e8cb60224235ec1afc1bff042f837f81bf40bca45ad208e824722a7918feab4c429c829dc1c960e8703a281ec11ebc91800942a35dd1af486c1435e035ec0d841d2d4e268119123a206e20378838780df20e0e022c81ec508a2078953b0216a80aec0abe0587227d9183405920311218582d241005091c8a9e463faa294565488ca0234011a408d408d6071781d2923001c4d08e889cc81d348e7b448b215d80a800abf140da38791c3e86bc06bd81bf80e2406ea02da228dd0b989cce250a07490200a2a79174c9d8f0da6876541f1691800e26847440f8c8f17558521af00dd20ddf07078387850d4a81b47132389d196c0d7b06bf06ffc1bfc06e806fd02d6957e41005174c8dce06fb81bf81c0e071205ad0a1a91c3e8d7b037501bc00e102af6457b015e8105e8bca42b72ae88200a2a79174c854015728aba01794863605b5a23ec08fc090e0417a287d129418b8133c06140be1040145d322118105e8adf442f82f7c0bdc0b6b451b231bc50fc1005153c8ba644bf0130009820e37039c839d81db6077243b822c5823000a1b07dda16b0389a046448e882b9c1dce845104ed81d990b54057607dd215000fc08fbe47e721fa11fac8fdb555221af01bee071205ad0a1a90fc28e1f438821fd81af606c003fa037181bcc07f104fba2c390b243efe153c86e204fba13e118340a17031123b3d170e4622091caa7b471d039d81db60776077783bd80eac877c43b4aaa1d0d7806ce070f0a1a90e2886c206d50767153f412390da407120ece042b44e6e8711436101b440918891a423e111e85d3231fd54ca8bc70627818a00c92064a073503a9c1d8c87a147db231e91c3c8711435e01b081aee06d2036887671377ca8944e502a54552c8a97454ae0ec7439b2a1a863fa325c0e62073253f50730150d0760952921c60530e39ba0eb28e465435048e5520a2258127e0e57472d24600548c86bc1519216a8389a1cba0de21c4d0397216a80aec16260802aa1a038c83aed1d6e075e48c006d34544e2a32435e01bc40b148589456d159485d32381c0e2410ad13b021c410d800de602c5216250ad8714e0b541c4d1d7d040145d322b2815960f5b03dd23dfc0f820f8a43ce2a1c02c449ca053fc29f8073581d501f5e07b807cf23e590f44918014ff8a8193b38a2e5036923e990d7805760378858993c8a1b410d800de602c4a8b940aec3e9a0b548b9a18fe8c96064b81cc41d3e23061f350ba6463faa7881cfe0722079d23cf81e6c0f3b48c006d3453d426ff4fa9a70a8ece21b4939629c4d035e015b00f3c86f1443d048e463faa74516fe05c1072f03a6c0f988f8f48c0074b5389a045907cfa16a80aec1414168f048e463faa61c53128e4b024e019200f608f5e48c00a658174ca9b3435e035dc1bee06fe03810381c4d6a8b5a036821b001bcc299c05e5215b00b149c4d02d507b185d321b380de20e1e024629ad51af48d7f4360a35ec0d8006c206ff038181bf60e0e05ad0a6701794856c03170162116cc31ea173c063602bc02d9d0b1285aa0b9d0a9e455f871340f6285aa02bb016250de28de6435e01b001c0e07104ec10a9e54600ba6854f23a1c516a8abf4fc90a9e54b8a23280e300739074383a381d360e9f03a901d511cee8e6e43a4a39fd3a400a6a05bd28f0854f2a40c1d8e8756076301d841d740760075da3ab91cde0eb7038d01d790eb28a6a13030a579514a767e0802848e454f22e9918fe9b4d148922af80ab4050c140da38791c3e8710435e035ec0d800d9b0369037381bee06fe070381c300e240d86037501c200dbc0de605ad0a48813aea92b05e5215b00c5c058a42c4228d90be08434050fa149016540c260417a31bc16d493830e510c9a824722e990c6c09bb02fe026e816ce8b6b44b304808200a2e9918fe8c3f04e7013301334082f45e522bdc0c6c058945b3a74450b540658187d0401454f22e99520e281b4856a32d80e249bff035e01b71352c1005174c8e1e535c8710854f2a3fd14d605341e1d28ef444b038bc1c6e0e4b0394039780e620e67072b239ad1c76872253228223c51a2a2d608028ba65451a25f812fe0edb03bb03bbc1dec0eca43b821df10ed2a63b04478275d0db8a86e0dbd0401424722a79089c089f038f239191c7e8a1a026501500e4c412e140442a79174c8abf02af076710da48da7435e035f80db80e1e03828276909d88c7b51f3063e85ef0bca945aa2afc3b3886d246d3a36a90d780d7e0361038780e0a9b5e4dfc10ad136f09bcc174c86ce070f09bbd0c7c8da746d5218b818b60d7e036101c14f1dc1af922069b7a50a4289e544d21ee9111e3bfe174ca89b45e3a89a944b812e1434c9c4d12d6a1a60802848e45d322b281596072a03a403d6c0f748f7f03e083e29104c0bbf077fa1e714c9205884378a37991bce86bc036001b080da40db6038901b400e200dbe0ece042b40918891a431f211c80a3204a2447b914e8378a37990d7806c0038901c40215a9cde50a2a854142e8a17c50c2285b07872223c7cb43e3d111e3c1e1cae888f0e3d073c4447874a94040a15c0f00877e3b1f088f0e7a23d78da6c1e19111e1f2a4c0c988e153c8ba6463fa9f3d157e055e025c812e850808c4f0324819281cd40ea707db218f936e2767208028ba6539409f7d506c873003ea03c1d1e7ca6c94ff1048e45d32a065127e0732072ba39690e3c8e46540da38790e2086bc0360037dc0dfc0702070381b781bcc0b5a04ed213b113340bca53a7026e8392418f9483a9d82501027fd079d23cd81df49d9c4da681b4939629eaa035e0365c0d9c06dc048ba2769133623aa174c8c7f430503058182e060c064b81770191c0f9a538c87848200a2e994d9227e443bf29fc50d780d77070389d810e2086c04d6d0401436e0387813b4863e53b0213300a320e0e448ba1b0811f606c1105f1d9c4e58a1b490c5c06bc3933040145d323c390fb2073607d781ee00f449d9c43692369d0d780d7e036e01af80e0a9a96080285d245d329e341e1c87d907db03aa80e6c0faf03dc03e791f2c87a24fa989e450d9c8d9e436821af01af606c006bb81b281b0c06de06f3076bc0f30a79e05e522f2c0ad8099a0e53a16290b1089d742f9016a808680fa64417a22ec11cc084e4d4da11440cb85e1e0802848e42bc016210b128ada02d5020bd288088fb04dd8447512ce118a0918891a423e023ecf9dc2e9918fea77e4627818a01cd40ea703d0a31e91c3c8711435e01b081aee06d14d6b0401424722a794e50272e449f812800e640410049b8395d1cb4871e472327b480e48a732048d29d7d0d7806dc070f09d9137fe8cb6062d863e854f22e994ec08abe4d5526c2174d0ba646db037dc0dfc0702070381c4816b410ad139ba1c410d8006de06f309d39176e099a229d05d245d3231fd173c0bca42f8818d80af01ca742c4a2d9d0bcc05aa0397217390cb01d1144d3026dc0e4288bb061b043b4e4ec31fd18f6863e46350316c64d41b394d9286bc038910ad939281e010efc0f0703c209a8c77d41239093c093e4d030ba6463fa9c4d0c140c16060b81830192c0c9702ee032381f3487c84b9f216a80fa09a92422c9b2585d3231fd4dac26d5079d23cd83ea61b4d137fa1b390da29d33435e01b080e2407110856831ed18d40636367b1f21080307124713a1c510d780d7e036101b380d7c0daa4ddf26de1374a1af00da40e07135001005091c848c448d2239808e45216080286ce036e038780918891a431f223980a32082f443309d785d3235dd0d8286bc0361038781c1c25c60c7d0f3e454f22e994d7e8abe136489ad51aee86c1435e01b081c3c0e0e4d850ba6436721b450d7806c2070381c4418f6863e431b1eab8200a2e994d6826b5436721b410d7806c0070381b79352c7758200c2e991aee86c1435e01b080d9c06dc070f03838123489da44cd014641794863618f509da486404ec8fa986d344d3c86d1436125c882462246908e47aaa0ba48c7e4308030780c8c9ca745f3899b10d748d76465d819800d300d3a358106a646a7a1970197c0d4606739b7586a32197019f40d6b035c898f427741d400e808eaa4e6321b390da286bc03610381d2e44246d0ba48c7e453d099a8176c85f20311218400c8ca66c42a5121482e9217c8d49c17490bcc0bcf09ed0401436e236e90d780d7b06bb876891b0c04dc0427082f829f011504f5c6dac353423dc25142a7918fe8abf0557876711b4c8daa46bd81b081c5c0714393d06bc0360035dc0dbc4e020c20661e1f148b7a1d750eae45bd0f0e838ca2de8735c1749176c861202f90622873722de83aa417494c7231fa0eac8b7a0ef911910311218400bcc064645db21524d49c98a848dc1a991a9e865c065f0351838648d6e47a1095a04ad8784c463c31f90c800c1f0dbc0c4787cb22ddc763c1710170c97da1abe95bb0d65221d1b9505d2463f290180ba2a60f2b7105d2463f22e1c0b882606520301745299a865c06950357c0b0285804623215a417d60cab433f05bc05bb0ebb82002246d08a40947040d2215c483c19701a540d5f02c021605188c8beb02b4a32582002246d46b8245446a32351d0d488d4a432e032ec197c066003390332c0ce00cd6049721191118e895a0455a1070483c31fd1bae0712088985298200a1239105604160234011a408d408d6049d81278127c075007538207808220498049b0970d22a416050bd2311e174c9d33462d818b8f1dc14b12a1c17491a8c86a446a5250480cb80cbe0330039ed0cf006a606b5833dc0d2c0cd603590311d188ca5ae460d88cdc5db42a790ba48c7e432321868185c0e7e5192a285c0bd405e902c081d291d54a59742de039bd14bc0a5f03a021cf10a800c0f4ae7040052c3839bd118ea58d460781cf113948a5a021604d9854f295cd4a120540039e214b83a042a7914bc0a5f03a021cf10a800c0f49eb0d6b44d30beb0b01067048ad065c065f01a90adc431f91ad61b6242a486468dc90a9e85258c7785af8581854f22e99173c235c073da93354a988eaa52a7039bd14b60a5e052f81d090e80873c450d013280a3486e9437521af01af60e070389036bc1b7406ee070f842b412ec04ea42b0226e814960bca43170c7785bd090503a542a7949ea0e6f52a0a157814340916439e229681d549f390e850400454f217494a082414122a21d291a8c8d474352235290cb80cbb065f019801d5486780677833dc19ac06b20463a1191188e8c464228830684a12073c4297029680e849f39048b22abc4a2a86bc0371013f1098409ca42fb010b013fc136608008ba646eb8381c0a528a4f463702698179489ca45e5820e8264c223c398ca3324f9c8132919cc94080b701d2a1d548a9e524981cf114b407424f9c831bc122c8abf0557831ed3ab814a6153c8b9e02408296c14bc0a5f03a121d010e788eaa4265028680a3486e9437521af01af6071206d7836e80ddc0e1f0856825d809d48c7b4525856082e9231f9463e0b8a0623a31190c1c0b1e023228adc334431f90c808a1e0838206a4828074a525f22dbc48a88d46435221970197c0cb70339019c048ac0e6f45bd0eaa854f291e90b720eaa4737a924c0e78a316111988b6008c88c47462321144183424a8450b839f90c30061a11578886114ac2a7949460916455f82abd22142e990d9c8d9e4368a74cd0d780d7b03610381c0e240dc60388842b409f88c7b45ef1c54854f22e991434088f0e6328cc90d9c86d14e99a2f780d7806c20e5b8381c0e240711027622f29215a0bf718f70e9a42d501b410aec06c03d590a9e45d32911c0e788a1a122a235190d488d4a432e032f80cc00cb70339019c019ac06b202322311d1d548451060d091581cde888f0e6328cc90d9c8d9e4e99a2f780d780d7b0e60836fc1b8c7f861236942c2895091b463f21745170e05c40a66a19700cd00d5f0f0e8231d188c895f482d2241111988b60118ea41c188d0ba651fea21ac46b80e7b520a01d29111e073c518b088cc45b004644623a311908a20c1a121421af00dfc0e0705c388a7517960bca42bc208e85d321b600dc40e1e027e231ed0c7c8bde031b0134517948c5b37ff091b463f217450b88095f059d032ac3e3024ba0b70240602e8a2e18170e05c40a66a1970199406680695011910b02856a11570d464352235290cb80cbe033001a980d2c06b220cd0ba64e6321b391b3c86d04368a7ce43a6686bc06bd81b000d840dbf06e50381c1b8c06de06f301c4418f6a3e55199213b117bc72ca174c873c51e721100297a874a465ba19790cc2865c065f019881abe0d6e035485e181d348576031b016210bdc2f2a18fc94510ba30ba651ae088cc1cf6a2d80463a1191188e8c46422c811441834061604fb2277d460e283a10d6235c073da8e79111e04e80ea421d291c0e85b8035e01b8847548d5f4359219700cc00b8702e203528ad54311d188c8c1a027e2114408c88668433521970197c06a6034b1064839e28904462c2233074ba8b6008c88c47422883068471a86bc0703840cc0e9485b8113a85d1863fa2e780d8c06d8037101ba41bd607000225213f10c0a058502c3013450b328a3743288b8f875528d180e78852e052d01d010e84a3680e6328da8089490334703a1c110d780d7b037481bb11b141b1946cc363a0d9c8d9e435e035ec1bae06ea0294a18e051bc21ac08801cc64f04874a82002246d23a2234e08ba235ad1adc86b8432e032f80cc40668032f033a88e34100112368d5f46b3219700cc40cb7033911dd8ea42381d0e0886bc06bd81b380dd206ec0e632273c09d00a4f028d01d090a581d0218fc8c474623230b8d4e410f0d19473192054276a0ba48c7e4623a311936e60c1f1192a30b817d60646500a9de582e9231f9176ca19f4353232acdb4c100112368d5f46b3219700cc40cb703390335d188488cc45b00464458f0c4783070307c8b7411914612231e0800891b4e0f874b508c89d960455114685fba21b85d3231fd178c060a060b0305c0c18075007b381f001f4e05dc064701f212e7c85aa025c071343e841f1038e286a64e0f919e823221a990cb819a2125c8c9f02580aaa82e921ee4206c956b176d0fa647d701f101ede713619348c2a13ed0a0e48428e26863f219190c248d6b432e06ac85cd04a286afa1ac50cb80cbe065b833dc09cca1821397061417950a9e455b015783b38a24209f90c7f438901c58e4f41005153c8ab602af076710da48da7435e035f80dc406be457705461555082f445704fc82bb016a8587c19700d4c0d6b22dd05d2433d0357c139685f6188d0c7e432001908357e0c4746afa19701ad66a860ba48c7e4623a3119453a8ba7110c2321c0cac061942650c7e4efc88a550c249d15061701ab1402a191a0ba48bb6509e01a99188e865c44630d474efb8d4a8819a1c153ea68d7e06d39d9c884d9033848da31f90c9c0c9f0623a1ac9371686600348835283f702aaa42b0246e143677fa0b028580442f020fc40d478ac2004246d18fca261432e035ac44d2864003270327c2e8a8c47425810b0848da31f90c8c94cd4655832b8094c10b0188d05d2512f0c7e83270c47833d01ab01abe0c474623219380c248cab02f5019192b7c734e0c023e5a153c854005330133828d488cc2324267c153c8b9e0457018500adc04fc42cc22a1cde8429687ab4257c49748874369435194446508620661626153c8794450b8f17863f21a991a9c865c065d870c91abc0cab186f0668484a1235835606128819a1be51af61c120ba28b8702e2053350cb8067a083da272d135641ce0b8840460cb80cb7297b040142462108448b416a82c541af0371416a8b9f436d81b9409be141d05d242f50306c09cca029432e067a82002174918fc864e1104212f00ef004e643232805433d487f01396867a467ba1970197c067203350246d2428891b44af08c782002246d0ba48c7e42fb013f843b204e6433d233d90cb80cbb0339019e019f40d2f069b81ab81ad6068106ad030dd0c8c85d410ee840e9151c04b004af0136510bc86d612368b8b04a587fbc3094246d0ba485ea10e0887302428840043392339d0cb80cbe0356019790e1c1001151c04d9433c219e50cb80cbb0356032e81034898721330400448da2178085821b24258067790cb80d2f069b81ab8186e859e458d0b1682dc07c9848da74f50d1c8cbb067312148200219c919cc8ce7432e032ec197c0cde033701a380cbc1d3d040d210790bd41749230831fa197c353e090a9dd00ba3040042e92357d0d628d66432e032f80cc40cb70667019c80cf00d2f069b835ac19ee0cd702732272d20b204bc10bc085f043026a8642fe10020800875102322231d107478c618fc8e66231f0906428f047a863f232b80cac054a02a482a3d0b6416e438cc1001123688cb023302418737410011236a166026ca1018101c48520800891b42e9217e0135c215942bb048c4871023e8417c2e18162c0b3b045f08c7844b846482580b9782002246d0ba484bc05db21a991a9c8d4f4354a2e2c0cb80cbb065f019880cf4068c068f019d819ce066104e5a2aa9125c9d78040d210b010b612c6080085d246afa1ac50cb80cbe0353033dc176c84bc09cd091b42e9281cc41068bab05e58508442348d5f435821ac50d64865c065d832f80cc011c2068d033dc0d2204e645552262c094c29fe08008401448da12390ba48c7e4623a3119183405ea060f017a00bd20616032a032ac0c3404e642e8a19e919ec8cf742e10197019760cbe065b819c80d08068a066301a200cd406900555214f0094c092e4f04216e016bc0510028a21439410a081a420c0108108a208c7422c82568364e89a610562831041b48450072d21cb90b540b2f42bb20bb8a110deb854f24a151aee86be435e035f80dc40da710650833541728f2f50568f1e854f23c7d415a1e62174c8c7f430603258192e12431e37040145d322b281596056607bba3de90b3085aa06f5a50882d242e99250a8d7a4360a35ec0d84070a070702f2920660578031b0bfa850ba09b8200a2a791cae07ba03e501f201f1e0f96478ba1e510f8c8a17104da1af01aee2098442f882f836c01b8809a213f208028ba646bb837dc0dfc0e070417a2d6817948af6031b0b6b8247224590d9c8d9e435e035ec0da406d622c709ab023c0522820021749403c84bc0273233d919ee8cbb065f035680cd40690035882aa9188ea0500c250400448da1749080a0baa102e21ac10d6286b246b3232ec197c066003310332c19ee0691066b813991554846444a502798455c311d409e04e6467b233dd19760cbe06ad019a80d2006124555227a82324246d40840aaa42530279c0c248d5a46ada32ec0cc406690333022ac23241a453bf28660027a1e3d863f21a400d620aaa464f0c4782e9231f940382032476b81dd01756805e0ba49059100f280a50cb8067a06af813990bd4311e0ba48c7e4353035ac0c8c9d154edaa1a410bd40cbe067b84e682e924254fbf4174918fc8f5707bd82ea80c8c9f7e432e0d6b82e9231f90bb005d9031203128189606260627019140e6807b607c303eac0fb005d402eb01904190c07d14ff281710207486724673219701976067a0346034781abe1fe802732272d188c8aaa4f151f7e8273227ad19ee84ee465f027e80d62311a1abc0cf603581e3083ed2763c0f9285b83fbd09df13ed0986053d0a2685c307eed0cb80a9e45d3215f03f0207a9423f031bc3f521fc0048b22afc155e1d9c4369236991b4e86bc06bd835f81c3c06ec0382818f118f68a5645eb82fd85e54100511ae04210fdaa213cfdbc246d1a8c1f7e425805d1865b8349cfd841005105e8d77435e01b182254100115d6081a42c0215a81a569da70b610ba6436727ce539de86bc05eb837dc0dfc0e070fc18bca848da2e99170c0f9b4fa0a2fec3ea610330ea401f250f0a85b80faea24783eec07d14fc081ea508fc0c6f0246273bd0d9c8bd7035e02f291bee06fe02bd02d685b5c2a383e12865c033d034780d580d5f027322aa9188e89e70c2505ca02e8a35191a8e86a446a52352d0cb80cbb065f019800cc40cb7033c034bc1a6e0d1a06ad033dc0d640692058b07b40188e9df10c251f1a42e2040e90ce4865c0695035181abe1e820ba30a8e0a41040142472381d0e0a8e0e435e035f80d8406ce06d381b041234848c423e023ec3e3a128a11ec08bf12d51efa0f9687d1861b8c468687a19700ce47c66080290fb091d0ba6436721b450d7806c2070381c480e2210ad063da446018dc2f2a08029b4d0f6901ea53e3807c942d5015d80b128de6436001b401234848c447d87aa908e220be0b701f110f8c0171081d419c919cc865c065d835180d440b970ba3091b454707c250cb8066806a30174512be231e0800891b465b81a281a4e05204257011e00ba2881a457581a910ad40cbe034b0afe82002246d3d3c891e02e507b0c0f9285b802e8a35191a8e86a446a5a197019760cbe0331032dc0cf0068a0697834dc1a340cf7034b01a48162c1ed00f6901ea50a408a3f44ad011e0167e881a461b015a8135e86010b03047e0637911282002246d0a900a8e04af03cb90f52859e4eba02b980f0a881a43009d7e82be07af43d7e8a8e3bb10aaa48ad9eb9854f87ae50cb806683a170400448da1a281a4e0d2f069b82c5821d607a9451fa148110b6095a377b0de60b13062e179504014247211f011f604a24f27082f83392339d0cb80cbe033401978f40417102074867246732339d0ce8865c065d832f80cc006680687834781a8c06aa03560357c0cdc0d16034701a500d38065e034d02c58369a1e7c0f40078e862322cd82c04100108c888c7445b91fa827801848188e8622461b079c5153e1e6d03e4a18093bfc776215548a964f3581f250b701d1a0ba3057c0e8d01005153c85d145af0289c0f4085400f2b020bd109e0579047d811e415d4052142cf2269808b24476143c14a6174c88e60e96224690c5c0c5b3b0d0d464ef00d4a8369236a9396286bc036102b6ce93c2a79091886ce46cfa1af01afc07120ee623778215a0a870ac10cd608c91d1c0f531d9917950400423227658118e8b1e040d222d8186e188a09a877ee0858206a13968c46427f0c37832e0cb7835f082f821d1ccf82002339919ce8cbb065f035780cbc0c37426a02069171675e20d422e5e0d442e5e0cd00d5f0463a2ce86234369d1afc06be0382873d03a906fb208008d4646a5219700cc00ceb066b012c5118c84292a99108720670cf6467ba32ec197c0d1a03481d5b8200252f43a5a9d96229f0a3f4290226ac23cc75e040d476cc2514347d0d228cbb0330035680d640612188f05b90ba306a446a52352d197c06600331033dc0d64069202732311d13ce2aaa1a54058e0afd067909b3051114ff085b1035065c0330019c819ac103a445504648375250b448b443ac3d4c197033942469091888e6047d882f86b50c668e1285d2889f86708483a121914b611ea18fe87120e4a9cfd82512723c64d4296cee0431f91a6e0d6b0323218640b922cfe0800891b42e9225e8097c0ed703ba024b9151c08ee147d065c200b1d1548ac90c4854f231bc0a9808fe14ad0401454f22e990a1809da4276226dc136c6cd219761a82103489ab047785218477052086e70375c143c14a20802888e0222082f8247251c854f46e2463f431fd0e220714386b08a708c9089607178763c72b423280e3007494942a1b05369a86c2070710338eb38c7e869b835ac39a82cee0d9c86d14dff81af00d840bca438901c44e3a4734d13969d78055522a380a901366130e098a14ff052c053d0aaa854f211f818de0a97026d029591bae86ec435e035ec0db807040ea41cf686a3235290cb8066006b581ac8e8dc73d10d829b4d436103838ea446e2870f429fc55542e9918fe9d470ea4075390d78071208568326918d41c810dfc1bc185d321b701c3c09da463d2265ce2a440b05d3431fd1c0e8705435e035f81c3c0e270856874ec64d46d34e7a426ac09a82a5a18d418f220ba6d6a153c8a6b1def0a6b0f890a9e43b1229ac3ed41b390da286bc036101c480e2242ea297a231e11cc04ce028e22469285a1baa0de20e1e038a01621215a0b6618f71d1708010e6e44478e7786f3a1b086df4741054f4735031142ce8463c11f8e7d42918298410a010ac2cfa12368c7e4537029bc55542e991c0e070905e5215e05fd432ec68b422e8463c30fc173c06f1037d02d582c4c31b8880c11f818de1cfd435e01b381c3c1b5721b70df7037f02d685b5443a848bc31bce40c31bc39020a9e42861cb88200a1114110c20be1c3e8d7b0dd506ce4368a1af00d8407120388842b431e431f90ce48cea432e019881abe06b839ab04de047d1b9e8200211783726168218fc86a646a7a1970197c0d5f06b7031190c32191a080084e64272210a8087c206a080084e644e5a26b809ac081a44c507998ac404e68200a123908d00469048b8e6f85d321b390da086bc03600381c0dbc0bca44db84ec826d04ec85d321b71390286bc031b1b3285fb8bca85d321b491b4e8daa435e035f80d840e1e038281c50e3ac1749176c860243532197035542e6c25142a7914d46d5a0dd8295a0cb2326a0a8c281a0d780df7037f1ba4870f063e84ed2509827c4316818d4326a1c0e9bff435e032d81c3c31ee0e2886c21b550401454f22e9912fc097f076d81dd81dde0ef603be2275914d406dc4dde06de854f22e99157e0aaf063da38790d780dca0703841f8503c2f29215a6f3e0b1804b838a511591e1d04014e2f870b10c28056c04cb8276920500dba46df235ec0d8406f606f3816610b1088ae2b2909b7031b015e009d88b67436e21af037f41850132e09da4a1304f9831b0bca82bc0bca8e210708d1174091b49cc9c3288aca707c0d4c8d4f4354a1970197c066203340339c0cc270760c32091b463f22e1c0c8c8d6b435c219700cc41bc34675022e890a4694c46343269215a063418f705d2463f21ab01abe062242f31c2085d322f2936ce9bd21c0f0b3f459da216857542ffc0bfc2eda3786865c0ddc1a608327061288aca4414a5ec6f64463c1005153c8ba645e526d9d1c0e8705435e035f80db806e20378838681c3c06e007138276909d889df0856813280868063e42c421625164e0594031822a1c4fb431fd1c0e8705435e035f81c3c0e2737df0401463da43040e2086c0036f0276909d88996218b10ad064d231a863dc2e990da48da74dbfa1af01afc06dc03828276909d8899720d904b8045d06f611abe865c065b819c8297a188f08c9178646b7232f80cbc190f0a5e8464835e026d8849c2a185c7c18d863dc30d8188c8d5f432e033e81a0c0d270697834dc13b60b1637550cca03341bc08dcd8bca820026ec048dc153864d42ba82cf41af00d800712038810bb82002246d0d608d66465d8198819960cd70463a23190832094b11570d5f432e18ec820026e8c2e9417450b9205ca37170c3637190b5a0b690c360280a2cf90bf0085e15d5048c452b26e283674265c4ed431f91a5e0d3706b582c580c8c8619167f042e09630dd7437621af01af60ddb071310b18ca20c468d4a0d5f835e0dd782e48646830d015242814246d18fc8b8702e201919125c861a34c3040143692369d0d780d7e036e01af8d9dc31f93430357e1ad6191a23001746195617460c1c6dc20cb8533636621b4a17fe311e0aa811804db50c46847f0529832e0cde886e0672886505d183180c7785d324290179489da48490e07863f233e81a0c0d6b04ed819190c3414020c34191a13b484ec44db90a4855f8c7b835f21b051afc06c2368d06bc06fb81bf816b42d9e1af637fa1aee86be4360a1af01afc06c2070f0389c1c1c0ba6463fa4305215a06360635018f917948c5a193511a3105f06bc06bf01b700d7c070504ed220bd13362f2a1c0e2f2a0d78387a1af6387e153c850c050d0f0f82e9234dc0d4c194316770dca0a0b0552054f852282e923e69354c1ab50d87a17f817fe0bb643532353d0d52865c065f019880cd00ce7033081001116e188f040d210f023241001153c87c84b9f25d00116e08bb045d01e590a181af443532353d0d52865c065f019880cd00ce703308623c103484644435821d8315885340ec304004200a246d153c85d243eca29a8354a1921432e019a00d000d5f0d50018890bcc0bb645f386b351adc8d6f435c232f80cc00662032f033f819d4081a4277024b9311e04180232220bd106c1abe078da14f84f5c246d18fc9abf0323217240b88092e4673219d119760660034e01a68162c2cee0c9c31fa153c8d7746bd21af01af606e206e5827d91556141a0ba48d4646a5219700cc00d2f069b81a980d640b16031121798176c8be70c720b3b830c9aa48222182a848da22e83248118f18fd04510c37a21ac232422e849741938323417491a5e0d37035302c58176c8be7167d065c2e8b0be6195f1a4003e426a00118c8668466b2335d0cb806600331034dc0d4c0d6b06a50359834481a5934c108af0945091b454f231f9343e1a530d2c869700c449a60432e019a0118e886b0d18a67290a180a1a06a72353d0f2c8f1b465d832f80c20045402790341c19ce0d6e0323224b90a94140a1a5e0d37035302c58ca24357d0cb806a633950a9e461b01e590a181a314447973f8200235191a94865c0330032dc1a5e0d370353033580d640b160463a651108320619040d2215831c6167a080085d242ff02ffc176c86a64354a19700cc40668033082319118e84190437881a82be0675c1f349a1f0463219a119ae865c0331034dc0d4c0d6b06b3068840c448b1a32890c7e430c9a01863f2229c115419f00d0021864342c865c06b59a018200231f9198e06680463a110910ac1a0805c502c6c0c8c859e435b232ec34e4246d18fc85ca0497233a90cc406b805c50646848da31f933e485c902e5024b90ce48cea432e019881abe06b803112307c32342c781636679e18fc99dd0cf22172817140b1e058d819190c320622459fa5bf46afc246d125c901b4339210d80cb80668118f0d6b46b721970197c0668032f19cb854f21630339486a64354a62b10cb80662029a019a00cc207614a4088c782002246d0ba48c7e4ca8a65850cb80cc70665019a00d000d5f0463a106433028c360617818640c400bb645e7866ad0d388cbb067d81ad809dc064644a58327c09ec22ae0800891b4cc30110910ac04290ccb0167912960b164455a664d0d308d36465d819880cec0cff0258a13b8153e13da123685ca04a58246d18fc892e4455a19d119d486600331033f80d7004ee0323229f827b431f92902865e465f035b88c7c17490c4485e605db22f9c17cc091b463f265a50d388d3a465d8198019cc06b606bb065ac0c9c094b0323224b90a9432be123685ca2489091b459f21681162c85ca034d219800ce84912080085d24693834bc1a6e0d6b058b06548167c994445f382ba910ac0d664a7188c78ca28c7e863f223190cd08cd7432e019881a5e0d3706b583598162c1944430c918f8bdc05d285f38bb6820025e34325e884f0c9c02319118e8419040d26060c76411641176182a43cb226d80a0a8dca435e037acc56c246d322c08c6445b822ec117407964c90a19701abe1786435c2198819d4485208008401448da1239153c8cb7033902069125c841804a318788c84a22e8321e8d5f432e032dc0ce4623e12369786435c2198812960cea125d04004200a1749118e84190c71020bd31d8865c06af831192f0c8c474617835b9176c8cbe060f019781e36948104cb01d8509f494b106e3235ec1b7418ad13b50400465b834bc1a6e081a458b021580b3c85c902e5174582002246d091c8a9e46bba1af90d780d7e036701b701bd60da70c568276909d884c20c61a1970196e06720697834dc2902081a458b01d8510ac059e42e5024b9128c5df6123685d246650343c1abe0c464623a30d8185e079645db21368183c05e803d423c6d115684ca04a3825281e7e852c1457058422850400448da31f90d4c8d4e46a7a1aa50cb80cbb065f019880cd00d5f034e0339c0d320d6e033082c583116988f0463a106410348856059f216790c3205ca2e830400448da22dc11744ab20802891b424722a7922ae846444632106010ee08bb045d01e110f2c892e44a3061c0188c8bfb0c15020bd1af486be46bd835f81b960da7084d17488c258c7e8200a246d153c8c7e4228816502fb417b444278206c309486a646a7a1aa50cb80cbe0331019a01abe0ce706b70198408c888c64a5e85204117608ba03c221d850f2c892e429a060d517f60c46430c916c854f2174930468bfb08ac81e110fb28a6a0c15023190cd0865c0693834bc1a6e0b160c1a81e59186c0b3e45f38aea8200a26d809d886dc46df21af00d840dca06f3814150864162208b208bb03cb226d80a0a84ec48490dca8bc681191118c8459045d822e80f2c981303b0a5205196e865e432e032f81abe0d6e2f0d0a9e4c01215580ab20534053305d210f088dca443b81af0203686c8036c01b88128c173408b1091b424725fdd1abe865c065b819c8297a092e43c222518bf4412390ba48c464bc32311d185e0d6e45db232f8183c065e078da52f4115e078444db042350a0a86bc06e5a1b990db80d7b06bf013b11b4c0d8b05830427025142a792fa817c90bc6811912c6c231a153c86a64354a19700cc40668033081191118c94bd045d9659854f2174922b20784428601e5911760c360463219a119ae865c0331034bc1a6e0d66058b02cf90c448be702f30bb68200a5ddc2f2c841804570109022ae0f1b4adf81d852f3e8bfb08ac81e1113b486dc436f21af00d8006d203681780820025dc42f1a0464446325a250850065c066384428200a20bd1aee86be435e035f80d9c0da70bc0173f83342335d0cb8066206b583598bc3419a04634174918fc8c464623a30bc0c3254d6091c8a9e4bbd8128909724326091c8a9e425d012a048d42a790aac05590bb2851483b0c4fdc46341060115c1157078da47a1297a9689432f21970197c0d5f06b71174854f25d79083008ae08ab83c6d28e05ce208028a9e4417a35dd1af486bc06bd81b600dc40dcb0ba4023190cd0865c065b81a9829021738054f25cdc80b4246d0948121a08b208bb02830796848da31f90ce40d6b08b6092e85bb856fc3b0c4aa82b0e84510b99a514c2b821d8623d051ba0fb28a6a053384d1826884f98ae081d85097004004200a1239153c8b770b6583c6d115c08af0b7e22abc156c055e025c812890da48da646d3a1af01af60d7e06cb81b380dc406f106e581be40d7c10164417a1308109e08fb048ba235c0af20b0f4567823a9099407844970023190cd08669432e032ec196e0cc60a5e8108040d4197069bc12392d9216d54427823ec091886ce435e01b480df004a24256015e412368c7e42c4a2fec0b880b870497219c919cc8ce746752197019760cbe0331019a01abe0ccf032f01ae008c888c64623255a80c8c8619117d04014247220bd1aee86be435e035f80d9c0da7086e848c827805afcb0bc1005091c86f146f321af00d800d77036901b4020fa20be091c8a9e4b5b05a0d129c04b9022c2128920fe1b220802848e454f2106015b40847022b05a9d097215cb425122fec0da486bc037896a18ae92246917f606d0436003798161e969403c2252f5196e865e4330a1970197c066206af835b80d5245d2080084e002bb01f4122ae1689432e0331c0cd00442421408c68200232dc1ad6081a48ba210a0a72c10052cca86bc06bb81b481b9406f80417a213c2cda166045fd859bc2c9c08c643342335d0cb80662035311938aa5859983c2412390de48de646bd81b000d9206d02cc50c0f0fb3048e436401b3808b084a829a9040146bb81b481b9406f80417a213cb2bc1e590a181e122c7c164e046324fdc0f0887d945bd01625287057be091c8a9e422c846a80fa088ba045d81e590a0c8505454d826d80944878444a3021dc80dc2a792c64865c03340231908b211aa03e8222ec0f2c850c0aa58784848da2a79196e06720697834dc297a0b1603c2214300f2c956446cf235ec0d92045844a301f65125c8b7a022e01625170e05710577853340b3c1f4212368a9e463f2119123a211e803342335d0f08865c0331019c81ad606b906b3045d117f607d945bd0572c2ba415e502c4a57bd0da29438436102af80a180711063da1e590b880b870318824b9299a064642a401868657c1005091c848c448d2219c0950082f422c235dd0d781b22080286f14379237991bce86bc06bd81b000d840d7703690386c0da0071006df020bd26a4048c443304ec8200a2b68108e058a448d237990d801b42091c8a9e44a7012e4094486d2435e01b200de211a608b1096f2b6d065c2b7105b92b2711810cbd0668466b219700cc00d4a02dc81710ad5c246d290805b90232219a119ac939b432e01980123c0d4a05c3853342e8c174918fc8a5f08e1219700cf40d1e06af8139913968c474623217a80bec061004f382ed915548d4f432b145582dc947e82bc882f848da31f90b8805d145c3817280b92092e4323233a90cc41ae221b21002153c84b80a27a51b02a66855e0abf852103b0c2a792a9607844286028680f2c8f1b4200a46ad1bd686f6435e035ec1aee06d206cf01bc82ac8865c06af956088048d4f82002213c1034841904632116496ec1005196e06720aac0468917f607d945bd012310b12858a443391a7848da35990cc40cd7090a21001080294d8022e020bd118c884f020c881a8a5ea2a790ba48c7e465ba19790cc2865c065f019881abe0d6e03548456422e80c47462323c6d142e0796430c01868176c8c1b0c8d048e454f252100ec294c80a8001e1110dc08770a5ea32dd0cbc8cbf4330a1970197c06600331019e81a1e0d1e06af835b81a1c06a908d5a45641bd68def48ba01af00d840f1b436901b90250c914104fb213080944853c02a0012b01e7e901b446f814b8155485124272228e828741001123684e008d5a37ad0dec94b1035e035ec1e3686d206cf052d1083014d80a7121970196e06720353035ac1034892e4a51810a008a811744463235990cc4335e0800891b4663819a01abe04424a69810a0125c8454118d048e42560128908e20b7712350ce74675232f80cc40d4f035c14ba848da31f90ce40d6b08f6092e824722a79173c04b9025d012890da486bc06f581c00171e2cbe0800886e043b881a8a51845d01e3694b1059722b680fb28c0f05bd149a86f5a1bd91bdc8def435e035ec1afc06c206bb81b481b3c0d9a037204c0494342fec0fb28b7a0a4d22b68165c858a437b235ec379410052870048c448d25230165e8deb437b21af01af60d770379020bd10ce16260802848e4a27212a80d780d770369041f0417c16e428fc52060d7837ae08008876021b081a848da31f9196e865e432e032f81a8c0ce706b7017100ba291ed125d04b9025d04a2854f221f80f088a6a0fb30400454f2514c0ec285b90a30235190cb80cb703eca29a821b21e1208008c7e42e201745170e0876021b020692036865e45cb032f81adc191a153c8a6b0fb30b87065586468a0591ab824722a79173c06ce2889092e446d0486833903358125c845408c9070005c7a12e80954246a08028d7706fb81bf8105e8b5a047d815e42da410050d9c86d0435e01b001aee06de06f3020bd09d884340b130d7b1b3d040042dc81219090a846e023b081a86e3235ec6dd41625282616920d781be21a8c865c03530456491e41215197c19c208008d4646a5219700cc00cb7066b11fd82c4a44ec37c435191a94865c033001a981ad606b222e90deb437b237b91bde86bc06bd835f80d840d770369037280df00d9e06dd01bc81c3e0d8706cd01c380dc84fc20cd08cd7432e019880d4c0d6b06b311ac848da4cbc1e3691d108f401e11278413e009cd0231d08c88459045301150203688b726c713dd0463a11649b241005153c866843352335919ae865c065f019800cc40d6b0338035281acc117445fd81f6514d413c603b0a4d4816f4136d09d9091b42dc81215095c1746153c8a5702a80154826f60761452d829780fb287a8479fa303c2700850c03cb24e8508b808c74334219a50cd48cd7432e032ec197c0662065b834181ad6068106ab03598272e45d2273608c74232222d8114c04542037091b4334219700ce44852080084014247217490958045c025124e0c105e884f026e0206913ae88a60261027bd183c06200301217d050342b68099808e7109d040144ed213b1099804dc105f040149a904da90cd08cd7432e019881ad60d6608ba22fec09d887d945bd016250b148434234f08c7423221164114c045409b1222e823501f420802891b44972406d0ce48cea4427822d80cb806620417a1e591abe06b808c722fec8ba42a790abc0abe028601e59266813460463a1191116c045c0453101b848da12390cd08cd7432e019880ce40d6604972468909580bfb025121f6516f4091a431f211c831841239128c04a243eca2de8864c1005153c9286426104bd80ec2930103c224c6514ae052e052d03cfd0f5087d942670150016f4082f44fb223e80abc123212368a9e495e8456409cc9235033d233dd118e8464432e032f808b21243033901a40125c894a022902aa92338054503cb2285c28341005091c8a9e450d01328132c053404fb24504105e8ab621310401424722a7925880784450d01328132c09f648a083cfd105e853c05558128914bc084f025604b6d0cb806680463a11640a0c0796445d846a83e84100112368cb7033901a101034892e42360114808c8866943352335919760cbe033001a200ce0069102892241915548a3b0a1d0a5f095e8456409cc867a432e019c892941001123686a646a7a1aa50cb80cbe0331019a00cf40ce703308231d08c889c74921810b0125c845210350401454f221ac09701210078da4a090cb806680463a119108b2045108f5a37ad1bdc8def435e035f80d840d77037c01b680dc812864211020bd088804310268a16900a8007d044fb222ec142e1e5a234a2a7a080284460443882f8200a246d091c8672067d034180d4c09db091401e1122b2125203b0a1118110e082f46bba35e90d7c86bc06bd835f80dc40deb0380036580df20da7090b8246d091c8a9e45cf02cb9165e921342c10285c171e879644978251808c2092e42d2011700a90105e0fa1091b452f848d4118e84644228846ad1bd68def435e01b080da406e409218252c49741239153c84ac022e012890f2c8a17228305d2435223529197c0660067b81ac8917417490cd48cd7465f0198819ee0d6604e5a1399188e8c4642fb017a85db410051236848e454f21110111c0a1a0417a35dd0d7c86bc06bf01b881bd6070006d38484d115e04a242560171049742e78165e9141171f040142780474423d00784444781110111c07614417a35dd0d7806c806f5847ad0cb8067206b5847e48d5c231d08c8845a0453081a848da31f908a2045842322251819ac892e4330035280b7205d145c382e58323419a008c8845123570400448da456423b8865c065b819c81ad6117446b32198819ae471a0ba48668033d0357c08c88c4746232307809e80bb642fb09ca82002246d0d4c8d4f4354a1970197c066203340339c0cc208c742322229808a8451a080085d2465b81a981ad611744358a32f819ee04e644e5a261c0988081a44d70bb686a3235290cb806600353035ac0d64115922e905c2165f0aef0b490a7e0c8d05760b490ada105f0ada0b1509f742ad04fa84cb09da8623a3119183c06102311065c033404648200219e919ee865c065f032dc0cd4081a445b08c786b5835988ba431f90c340b870c8d04ec44ed21368099807a842960f3f82e9231f90c30061a05db219191a9e8cbe1add091b425b025b8497419c919ce8cea432e032f80cc40d5f06a781ae00ba48c7e4623a3119183c061005db230b83234171832342ed9185e2e5e08801192197c066a08c90a7a04c3045885554255c251434790d20865c065f01a9819ee115909c9065c1a3d08ab118d05d245ff10ee820021a990d52865c0331019a00cc208c6445b881a854f2276913ae850c137f0b560b1508c64232210a040d424b908b4206a153c854112af05c20b31113e153d06601a950cbe0d490a8613ed0d4a0ba3058a435e06f18200a1239174c8c7f4627818a00c540fb643d0a1ea9225a048c487e091a8200a2a790d9c8d9e4368a1af01af606c206bb81ba80e22082f431e22398156e28de08e4128a0918886a436721af0362426a8842431fd215a063e463da316818d6326a091886ce4368a1af00d840712038890bb82002174909ac09ab05db220690d5286620cc30d7e071390ad85d321b0521f206c207070bca847b811c811cc407e18fe8d77435f243050d780d7e0635838781c4e0c9a462d063e83000bb68683243703114436d0d9c86d1435e01b080e2407110856831bc63dc12390918891a447b811c4251411f0251419706afc11f816ee12320870087a10350ba6461f82f290c108e07435e0e168200a266c1334082f43cd213700a583d1a0cb8351a08f81232133404cc05e5226ec417c1a45188e86600d650d77435f21af01afc0e1e0713842b463dc42b431f417491a0c06a605db217c80be814020872087b103510ad0ac106b2455521980348c2a7918fe8cb6032d0c9a880e0705885306a286af8c47865d8d4e86bf07058200a2e99132c09970417a2f290d8286c21c1d08f610d506bc1c0f0a9b09450b860c2504a2447b023a824542ed90cb81a9a0db813b20d781b7209ec8c474340a32ec35841239153c86d206e5012891536281e1c0e86bc0d9d0d7b1b9706180623214011abe865c1a0d06bc0da509b71795048c447b04a2869501ab01abe05814832015a00ad206120c430400435321aa50cb80662069501984834426ec5e542e99181c06041795105f10350b160b3d1064188d0d5f188d05d242c0a16010ad20beb176d056a0b030c360a0509b609d906bc1aef0d7b06c3084e848da16f863f41749188c8c474829217a481ec16e02c0c17490a140c464623a410d174e05e902f5040b909cc89ca452d02bad186c13660ba48bb642fb027291396852e09930bb645f5816e02c04246d18fc86440322892e848da3e380f5c24ba174c860506030bca85a781844623c16a00c022bfe0c0c0c07179506d0436006de85d3235dd0d8286bc036101b701c1c09da43030bca8417a12890d7c8d7e1b4f0400448da3d9c0f800fa720190ba6463fa18280c1804f91e370400448da3bec1dfc0f06040d224b90cbc8cbe19cf091b43c401e304974100112368cb70339020691ef624ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21446 25541 == neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21446 25541 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 39, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 3 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 8 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩, ⟨(sz.scStep1C 9 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 10 (by decide)), ⟨(sz.scIncC 10 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scCapC 13 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 85, 86, 93, 97, 106, 113, 120, 128, 144, 212, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107
