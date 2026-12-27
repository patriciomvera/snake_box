import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 18143619768329))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 101716168335497) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906183))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625501773))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 112713566560397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896928613806145684) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084202577)))) (.fork (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 17114816755) (.fork (leaf 16846315755) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4276583) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38656098346))) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39327498320) (leaf 39461732434)) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 46176444995) (.fork (leaf 46847615557) (leaf 46981849669)))))) (.fork (.fork (.fork (.fork (leaf 5800635) (leaf 5817021)) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb13084b8078783c580f20079243ca53f9824923ffcb11c88c6024b03a1c1d7e0770477303baeaf5c12490cb08fff2c1ca28fc0a400522052301d281d2e076603c483d581eae07b207b321ed01ed40f6e07b7960f41eb68f73467b813e0b07c860c030703068183e17d4428f01b050d8486c4467d019f81a0c0d170695034dc1a8c0d2e034f01a0812de4a3444fb82da816e40b7705bf01ec11dec91e82c261614c1e8e8596b09d0400446d08d2d13fc88f6449b51b929e8c651828c83d1d8ca2c5e222ba036dc1bbe0dfb0703108a1137e0c5f202d9078479b514de51a415b01ee68b7b028f4454ab2ca2da8b06a8746ac77040147ff95fd9082208260445024d8126e074e03ab21d601d640eb6075b938819c1a07506adc81838183417d4475d21b050d848d86436222df816e40cfa033f033fc1a0c0e8a4753a345c0d240d5a06b901b381b540d0b034a034b80d7806c003680347c1b4c068223f1a47b89592176208f4029c814ec0519294822c7c0b22075244fb825bdea2410051ffe57da420a01198119c08cf0499812681d0c076903b8a3b9c0ee807760777137001dae877845bf02dc80ebc876e6028a1830a94097d4453d47e3abeba3ed809f1529e1ffe57d243e0a1f100f8d57ae1ffe56972be6a31c8abd63efa1ffe56d707dd83efc1d560f6703e003ffc1356572807cb35f0013ef5efa1ffe051e0fc10fff03f023ffc0b740c2b05bf83ead0f00888727ba95ca913de50c167aa83ffcae9657a3428c83d3da3724e9b260f91945a4a00db7054d2372a267d5e5123dc868e468f21a4519f4067e0683034dc0d3c06d4201ea36dc1b940ddf99c341a72bac9134c0cb0d77c452f823dc9ee44ece2769338b4247884924314819200ce48b9f0497a34791a3e867e067f835380d428ec20cb08fff2328b15d088d48db7054d2331c1b940e76052f029a8a4a04478032e212711e9e87d04314824e811b40621052590d555154cb2e035421aa518dc8cfa033f02c7c40f28d3b034e171987ff81b459dde0cfa068b919458ae822e546db839d889a60a9a69281471c7a7c10011ffe053a029e014f80a8049384bb1218c80da286d246d333bbc19f4067e067f835180d3c0cfe0350919458ae851c10d04836dc102cc2f7073b020b889a609fe054d349407a7c3ffc89963cfe1ffe21e3428f027dc924e0f3f44f7943050c18060e0bea21b050d848d864362233e80cfc0cff06830345c0d240d3703590365c1b54069e068f81ac01b4c06820bb11339009248658465923ffcadc288660221067190f0086d846db247b88f2e0db206db83d3d1c34073606ef839d8531e5250054d2292814ae0a5606632127119b60c9b04a5819711956892f4310031ec21ac0ccf449dc38aab6d05a091b6406d803771126999c4372a1ffe0b1f2496aa14aafa95b510eb557aeada48f72abd7569f2b51215b0ad328cf705b915b101e0e07812a27356e413dc09ef219549fc82ef219611356051e2b5ba30bc0c30061903f0817800bc2533f44f7d37bab5615ab8a5c2ce9244f7027bc2fa8c92723f18f3e83ec31f8e57242ef919648a7a2a273430518ee063c063d01f612fef10b609f0544e67be0f9b85bf016f8ad320f9707cd813e28f643f289511513a177c8cb247ff830b8186c0eaf07c301f880fbc896f101a81e0909f050c16b2d356e40c1c0c1a0bea23f1daa4c06c14361236190d888b7204fb833e80cfc0cff068303eb91a2e069206ad035c80d9c0daa0685834580d280d2e035e01b000da00d1f06d301a088fc6cac90bb1047a014e40a76028c94a41163e0c6602c814a0834021e8699561f3219648fff2aeb959250cc20662075901dd01f0c07e203ef356e80f04896e21950110a1f943ffcac788edf03c883df81f668fb72a53b56e813dc0eff44b7828ee654558e51e2e0f2fab07040147ff958a108280932049981da40ee287760777156e8ac560ed7679fcc8c83bc30ca819ef51461ffe560e07df03efc0eac0f6703e001f04ab740780425b0878d147c044204fb92760ac208a8a054792778897e84914248236dd017c84ac414118660802896f2affa209808900449075b03adcac008906075d227dc86540cf79be155c51d1509ab04fb957dd15360f5a07c383e2c0f8d37b6ab7655f447c555eb8659357b1148e052407b581ee01ee44bbca1810a36abd504f8a89d0bbe46593577918e40c77031e01f8498da8cf727da11050ab8a3c1ea89c89ef2aec956d9904326be95108cf7935f040047ff8203c11140e8603a303a581d3607540755a3abc0eb4544e44f7027bc0e90d5bb248b0e9f87ff956e90e9c0769078b83df80f808f8607c5013e29c5415b2675c28daadbc27c8183f430609f156ce1f36096f2410c91982ef219611ffe55832ad29569d185c0c2f030c018640eb00ee7aad150c1430655a487db54a78200a3ffcab308414023302338119e0932049981dc50ee80eeea9a90fff2ac9a1f791f8e8cf7ab050cb247ff95619ab048a97067b819e819e40fbf03ab03d9c0f824bfa198d0fff03f023aea86043caa519c10051ffe5535458f955c90828046604670233c12640933024d01dc51dce0774077754d682ef219611ffe55412a5395589185e0618030c81d601ed60f8703f0817800bc2537b1f770fff2860a1830aab6893603ab23ade63e43ffcaa920fbf07b381f04a95497d442b881b051b0c86c4467d033fc1a0c0d17068f81a0823dd52f6177c8cb26a27231dc0c7806602a512164621742ef919648fff05ed019840cc40eb203ef33f650b2207d244b7bb3885df232c91ffe54f445ed030b80cc20662075901dd00fbcd0bb2860a1830aa4291ee468fa33fc1b0c17d49fb34ebc03e625f510c1c0c1a060f81b050d848d864362233e80cfc0cff06830345c0d240d5a06b901b381b540d0b034a034b80d7806c003680347c1b4c068208f40165812de09f7132b032b9a9f64992064f8fae8539029d80a320518064f82dbca5203eba177c8cb247ff9529ca9c285ee033003adc1ddc0fbf5015a1cd91b6406d80377041f413ee19c602cb3ed88200a3ffca9a48414023302338119e0932049981dc51dce50c143061528099d63b5e1ffe54a907dd81d581ece07c12860a1830a95497d44360a36190d888cfa067f834181a2e0d1f0341047b823d00fff04fb952c093240fab614c8327c338c0cae439b21ce11b640dba87fb0fff028c83d3d853219c62272436b87ffd4a1aa27224da6fa43ffc1d540edf07d9a1f72a2753d447cdd33ac7cb4183818340c1f0bea21de10d8286c246c32361d0d888cf7028f033e80cfc0cff0340834181a2e069206ad035c80d9c0daa0685834580d280d2e035e01b000da00d1f06d301ae00d0417622a28a47a023dc546845b502dc89592479703b73249514e40a76294822c7c0b220590063314a081db4896f04fbb64284b7827dc0b2c545c428c81d91a8203f9346db81c381cec49f393fb04004249326481666076e622982eed0b880b6f1b91911bd7bac1d7912dc0b7e93dd0cb269fda1708170c0754076f01e401efc0f7f03ed03edca182d053430703068183e17d447dd21b050d848d864362233dc0a3c0cfa033f033fc1a0c0d170349035681ae406ce06d50342c0d280d2e035e01b000da00d1f06d301a082ec454002a0e03bfd12dc0b7e2a0c0bb788f4047b8a8105411472721ca11b640db7036c039581bed249212de2ede177c8e4e4394236c81b6e0e560737911d61adc2da816e44ac923cb83ea9924a8a72053b5290858f816441f3e896f1525b924a9fc23c589ea542da0bbc865869df22f1c18e6063a063b03acc1dd407b807c594efc1f3487e4467b94f8c1e0c896e05bf028f887a92746120c051e02cb025bc13ee49cc45b502dc816ee42d847d7a1830a79437bd428c915d08ca287a846db8377c0e4c0728073b138d9a4a04e3a23d08ade02b8019f119f68cfa033f035c80d7805a2424205aca9bb87e4820021249a714880f044581118111c088f074b03a6c1d5c04042860b4eb81d3ed1ed0eb9056c060d05f51183e075c4360a1b091b0c8cf7067d019f819fe051e0359034b80d3c0da629c5a241812de09f724d234e5118cc1c2c491e89df832c2165888660751455502bf9513e0c5f249a865c9d314a3482ef21961a67c8bc60617818600c32077207b583e1c0bc005e129bd81e05a6103f1a120c537607cba3f1916f72f9e0ad80fc6467b825bca6dc8b1f02c8910cc3e8c26ac9468d33f45b502dc80facd35708f414d7c18dc8d975844a33e80d2c0d3b83c3053a029e014f80a8047411172a345d19f5072a0cf88cfb467f233e80cfc0cff068b834a81a6e0d97069701a781a3e17ec60f0847b80a74053c1509a27799f0488f702442236a11452f064d0432c9a6628a47029201eb01eb450c1430601ee90a3c0cf704b7827de75ed47b90ad85214298314c28a18297d4460f818380d828d866195033e819fe06b206cb81ac01b4c1762298da3e3da6103beaa53a8cf72989a2c7c0b224be844b782dfa985c25bc946889f705bf1249c0ef485962496910cc3bf41df11f1c8cf705bf4a34820021779120c52e1454d81538153c0a9f02a8143411f1c8cf7028f14baca5d2886602b8825bc13ee45fc03de3430d0a8011ee547e21a392084a27e16d4059698d9096f02cb110cc0f78d0c342c8847b92f682b9a08028bbe6860a18302fa88c1f0307030680d8286c246c321b1119f4067e067f834181a0e0d170349034a81a6e0d5a06b90365c0d9c0daa0685834580d280d2e034f01af00d8006d0068f81a681b4c068208f705d8823d0529e42a881548154c05e807c7a33dc0a3c096f251a227dc16d40b72255311e5c0f7cc9254539029d8a5208b1f0633016440b200f7a69413687a94d131b512de0b6a95c70cf7294a82dbc080091fa09250a2e0539029d80a320518a4ff04004249349cc4696d27c023602358133608164497a159015cc8857459d97dca93e223d811e749f616de0b37a4d108ab9ebd0400424928d2d08d808d6040b224bd114e0564a44104004485023d82fa2881645578225c15ccc38a02d4819002d1432c912de4a3444fb82dc8924e524f03d3315d08ca28db706ef81c980e500e7603a09494015348a56052b938d9198c8b1f05d944dda87d0cb282cb010010cb0d2304485023d811e6437f0be8a205912740aaf291c24a79112e083761c5013880cb8c45e0818a31b90b2022ae0f34c5742328a36dc1bbe07260394039da71b410010924a34b423602358102c892f42b214881114e04aa05ab2e3941676079e42c88ae6832c30e2412ae865c432502e7833e08b3b059d0167815cc8c6a199f0400424921024118e04640465943051dde97d4467b81b050d848d86467d019f819fe051e068b835c80d780da628f8328d10cb08b6a05b908d2d1db68ade02b8016810b588b5642d123378199441be74d0059697d150a9a3d90b7b9b9b51e8454d83ddd9e803e3ea1ae860c277983dd897fe8b6a286e22418146c09ab04b7946fd0a74053e02a005d890c6406342710a1b491b4c8b72033f033fc13ee07c9434f033f89270c2ec0433147181e9488da963b040067c083ceda3824937102d04004425a718a710a33dc16e40b7703e4b441a8d7c38690e1c8e1e46d9036dc1b7406d8072b037d8338d137a0a14514c28d2827dc807a8db706e50377c0e1c44cf1535086625e18ac1ca3300f4a44fb915d08ca28db706ef81c980e500e76a1bf04004249217790cb088da28b9a14e014e622e561ac8345d0d188cfa033f01a381a7e0d7706930351c341243fb22f7a140188988c7e05fd02fec0cb88a670338824bd16b485aa447b01670102c8418127f43554200229dc23dc84b00347234791a3e869144fb915d08ca28cfa033f033fc1a0c0a9a46db835181a2c069e06d701a84236686d406e50377c0dec0dfb0703039d887f61a09020111d3c0a008f3b5319822ae86dc32c914bc05420543814d014d40a6b079db443c1e9488da2328a36dc1b940ddf06f3839d809388cc6449d02e5ca2468866021f067190db08db20373011d812948896022801f2186aab29a4310847b9096004c00347233e8ac24292c4804511748f721a391a3c8cfa033f035180d3c43fb230350db82a0a1aa10d548cfa067f81a381a3442e645990cb26885943b1a21100f61964c651687b236dc190c5dc61964851907a5227dc8ae8465146db8377c0e4c0728073b1437d14d60cc64643143b1087419c6436c236c81be607360655a1444193c41b7136f0bbe6272032ad0a220c9e050f0144813768df346d901c201cac14807a9b0a9a452b0165a71b45e243e741779889890a302ff04f1a860a3dd91f1c8cf705bd9323112df0b961eec8f8e467b928d116d40b7e03be225bc8bf80596028f0e3f914f607bc42c8a971a85fd0b583dd4bb28200a1044126e0e8e9d4b0cb24330819881d5e0ee694eb4fa30f19040047ff94281081008c6076581da01dbc0770477303baca14a0ed6459903bbd16f731f20ad842d84777a2da819ef279a08028fff284021050119c08cf024d01d800ee287740777025bc9b84856c2028a1de116d40cf705b781d7993ee8a3e06eb2376d1b6406de0384039c842602006464f82dac3b742ef919648fff2836a2f680cc2066203ca01f7912de4fd942b610145a0e28a2ea0e10b6fa0df05969fd9059604fbcfda865923ffca0a485c205c301e401efe0fb343ee025bca0a6856c2028a3ee916d40cf705dba39390e508db206db81b601cac0df607378147a22253ac43e543ffca0224fec4517141190f100792479713d480f18896f281f0f32a811225bca0748e9603ad140f01d3e875c467b82dee4fd415b07a0aeb9ea05a4eac679aa2da89bd80cb268182291c0a480f7297ad4bb2467b93ed64f1415b09e44502947b94f67a7a5a14649ea207aa47e5027dc110f3da61ffe0fbf07b381f0493a8856c07ff81f8199d68b7f03c0214641e9e89f7044393d549ef73b121ffe0b1f21f893f61145c4ff0280203efc1ece07c124ea22cbc9ec01f4212de0b3202cc13fcd9e6a8b6a26f613fed1ee537be97648cf727fb222ec9f6927229fe80fa7941109f7995307c86443097166f343ffc0f24cf520599078ca7f4a1e200f293f129fcc8f5a03e24fc4865923ffc9fb0cf3e433101f791f8e896f27eca27dc0a3c0b6f1dbe0782a75e07cca7ca93e809fa684b803a34f61865923ffc9f888a47029201e200f580f5a07b3a3dc80f74cf3e44b7833dc16d4ed1e1ffe4f8944b793ef115360f1603e313e607c7d3ec91e5c0f8a07e533cf919ee0b6a21f5a14789e42671a0bbccfa845e503e3919ee4a3445b502df816f638ca0ef94fa5247e13a126f6c15b09f44cf651e654ead45b54f3e820023ffc08100409076581dc11dd60eef679f233dc16d528d21ffe0b1f21f893e410b2c1dc29f1c84b89ec30fff27c5a16587b3c16581ffe0fbf03c901f000f8249d4679f215b27a9d1170200504a5133e47ec0cc9814d2658c2dec7e543ffc9ef0896f1f7f0fff27baa25bc7d9c3ffc9ed4896f1ecf0fff02dd13d911f56cc14447b8297c9ddf3bb689af0156983e4f579d3307ac26d687ba82b64d4ea75893cad16d5320e1e2f28ce910c25c59a7f05de45e5a1b090cfc0d2e034f02678278c2a5c9d36401a152e446c531f0b6a99d7056c8e730bbe467b82dec9e8085ee2782a02b85df33ab919ee0b7b27a0217b840568f07664621cd9207e8c629d6536b608881d7a1ffe4f2b42b613cb49e70c0510ee30fff279ab01443b843ffc9466405103ef03efc1ece07c107d9c9d487ff90144755c3ffc9e408746074d81d501d568eaf074fb35383ae41f1a6f052781015c3ffc9e3088c6075f83b2c0ed00ede26ec877085df232c91ffe4a33275633c0d0bdc0c77031e032f8197e0eee07dfa3f291856051e067b82dec1956cc8c623887368200a3ffc9d484efc420a01dc50ee937061ffe4ef843e0a1f126f043ffc9d784edf03f021ee812de0b320443827de5bdc1b4585d88b9e09248658446d1135909108a4e02930345d0cb88cfa0324018a40d1c06d688f30fff028f133ad16f60f670443827dc834e40552769aa63d824839da16573b0e0a82c4d64354211b21eac1b591b5c8daf467d019f819fe0d17067d81a801a9f2e1e983e446846db83728893486d84b8e357fa2ba0a9a865923ffc0cc407de47e3a33dc16f6051e04b7827de52a42dee5f943ffc1f66cdad1f7529a597654bf298250fff07cb23ddc0f9807ca076b83e6e745c3aca71043ffc1dbe0f7f07d9a3ed80fb80fba674930b626d6c39d9983a39de88d08db706e501c380e500731039f4511a02881f300f5c07ca04b790eb50b2d3a1297fece84458f816600f90c88612e2cdc685b513a010f6840511eb704f8216c03b581eee07ae078d03e5c1d3e4e224483025bc166e4e7103e4a2dca575c2d3c9cc60f3b427d12bad19ee36e44517014641e94c651429a0267c513132c613b64aeb46592317819ee36e44517014641e9489f72328a36dc1bbe0dfb038001c380e4c07280398839d80e7c04e02660938d914ac0a9a453583319190c1bf56219900ed8bcc0c4a4ce3210e8098c17a906d9a32ad0db405120288828780e12f5361964849c453502a6914ae0cc645d70177179ec2e6a0cb088d60294812211a2e8cfa069f81a980da204fc21c210d38bc4caeb83dd4aeb8200a3ffc0824082604450112008920936074383a5c0eac8758075b03adc9c188b6a2707215b2028c1d4116f63aea9c0a89ee04b781658612e0eba428f3e2ba70122c7c98f83aea9bfc0752475d2166263e415f0910c25c526e3215b050788eba467b825bc16df37ce0b2d31f21d148a3e04fb8110931ac32c997b24be998db0e9e03b503d681efe07c625f48f8fa6ef23a780ed407c403e303ddd97e48b7b1f1f4dc6446303a1c1d960ede077303bac1dac9f9a2646337311dde8cf70599025bc887e43c486a90b2a98f90ebb44b710e311b6c8db7073b4bc8a6b0936fd09340774076bb33ad16f61de21964cd70467b936cd0cc20662075901f3116f6096f051b027de655536c1126e4d4e0ea14dac43ee01f2916f7304a9b4e4c9025feb3265110e3e6e16d40b7b05bf02dc82f128b7707cd81eb88954051e04fb935bd10cc043e021d067190db08db346db236ed1b6406da06db81b780dc206e60379037f80e0c0e1a07270397c0e6c0e7a071b837ec0e300e76072d02bdc20e44d7c02cb347d828c83d298b2009bf095d8c761116e045260000295809403d2915354d6d0f9d096f04fbccc8875d03f1c1f740fca03dd12ff516d429a548f7025bc13ee0887997d0cee029f135480ef00eba07e383ee81f9407ce43dd1350516d405b814d2b2c2c7d95353509340774076ba2dee675d35140ea04d4145b502df82f12896f02cb38ca85bd93505126e0eb299d74c9026494a7587ff81f781f7e075603b801dc41e4c0f6703e083ecc0fc0ccea4677014f80a8017624368a33e81a2e4cfc667fa15b0110e0400424923ffc992e8b6a02dd03ead5426851e04fb830ac8ae8465146db837281bbe0dfb038001cc40e7c4055226982a6988d485340535013800938893a0497a23cc091088da205f820b81e9e8816660c0211c27180b2b08c50fff07cb22dbe138c3ffc0f008a3e025b133b41f2cc27145b50110813ee20a0108392760835844c41535056c05bf8221e646527510ad809f70443933790a92405546efa36de328c2cac8934903f2d050fff051b030ac16560621031c2365d0d988cfa033f034ec0da2069c226583cfd2d048db2036c01bb889348dca46dbc3b7a65c247b885b04cbe45bd833dc1f3717e28c20852a04c3c5e383e732e191f940b322658132ba5ad532cc0f08a9a547e5016fa571c2dec50785e261b6f17ae0f9c8fca965922db210688b6249e42dec7e3c33de52a532991f748cf74c954c9942b60a0f10b2c4c9c43dd233dc75fe0ef745b72603a636b0fac19ef27469824cc8c1f370fff03ef03efc1f664c831f2d0fb603ee4c1287ff83d9d0f6c0f7298470cb247ff9320d0cc00eb7077703efd1664096f87d70fff0595931ed147e0e9703b3131bc7b34147a5f443ffc98ea8eb603bb01ee098de3efa1ffe4c6a43ac03b9c1ed60fbb54d19110a61243aea5d941da493f63e3a13ee0401662c211200892040c051b1317d98a48db706e508bf845fa371d1b948db206db83958986330e21ffe4c5403b883d9e4efd30a11267313e1bec07160396447f84b781de119ee051e05df2a66131a20db70394039d822148bba4615852e515e48af34c5a81cd9137684de46d90305817eec24e85dc0bbe438901c5833188af345fb8abf85df237d80e2c072c217702bc915e689bb455bc2efa61192f348800854a95450db69843078803d64c12838b01cb26034377d0de08db706dd01cb03318c2ee45870cb244c3914890cd0275a11ee05b6975f4bff43e53300016544bc0472721ca11b640db7036c039580e2c42ee253ba2bcd0a90436642ae237185994bcea5feb2f9c3d74165812de4bf397650e73473b236c81b6e0df306db01cb22b6c33dd850c1005177c8fff02a8815481eb40f7f03e0a25be1a3433de51a433de4fdd2f2897aa4be3051b4be287b5cbc6a5ed12f7d16552f3216544bdc54bb28a094d1128de552432c9148e052404b792ef03dd432c90b840b8604b782cc89776cbc5176d447297810549054b10dd65dec1ee01f6f2f1a200c0b2a52fb096f95390e4e4faf42ee97baa2358bff427cc3d0432c90b840b8688e9054c54250cf7768f08870599027dc88e88e4e4394236c81b6e06d894ef0fca07c783f1e5524100109248658446d012211a2e868c468d233e80cfc0cff03470349c0d2c06a6036081b441a4c0d4706ab835cc1b5606aa0c0010e18971285380298814c096f8065c4497b0c880b8c0c7e21c522d1908322ace0924cb590cb104fc97010fca07c783f1c0f9c8fb242dc4aa38200212213cf4846c30ef08da87f70bbe451b111a11b6e0dca06ef81c380e500731073b01cf808c284624803114449662889f04a38226c0bb89bdb201b22c5c0db08dbb46d901b781bde0e2a072d10bb809bcc9f815df050a96a50541481e070c50a4c065c621910e24497c1961146c446846db837281bbe070e039401cc41cec073e0231240188a2243da03d523d1911b44b31449d01140128c07d4454d311a90c420a4b052f0331c259e4355432e32cb944d4127114d4451015350d974bd9cb288517014640f54c46d8a59040042492365d0d988d9a467d019f819fe0d3f06a38346a588c1001092486d146d321b5119f40cff06830345c1a8c06a10348812213412084a047990bdc326624be08008cee029e014f80a801762649c21b451b4c8cfa067f8345c1a8c0cfe035088b6c12de09f72176028d8341244d72234236dc1b94070e039401cc40e7c451103d52236a1c141f3912de4ae34bb12369919fe0d860bea4051a138a1830183e17d44307027dc0d8286c246c321b1119f4067e067f834181a2e0d3703590365c0d3c0d1f0358036980d0449176563a1646496c47b823d12a9a0fa88598255d215c4901c3ad303c22de3023dc479703d5228d87a331502955c88660221067190f088db648f7036dc8f2e0e7603d52401a553cef30200c4aa548f7047a08f2e07aa451d45e0828c48829e78878484b792a7254dca5f486ba8db7038b01cb085dd0d62110f0f0e0f9cca881267027dc0b2c4a9321d6b0f621e8418302fa886c143612361919f4067e067f834dc0d3c0da6950909ee04f7827c890e63d1a13ee105246db836d81bec072c253e028da487c1528200cc4840739a5c647a34100594d42efa19dc053e0bb12369919fe0cfe252f83f1c1f940f8f04b7ca6786fb01c580e590c0a94c407ce44fb92465946d0caa166409f70443c32885df3292d17b4051e04b7827dc94a807cc651b01e09088480da08028c2b05990221c20968db706db037d80e2d0f9e177c8cb2651a217b818ee063c04b7928f81e0e851e04fb8c248946c3e6e147c202b439b236c80db0246b04fbc414828f49fa88f402dbd562c147a50441005177c8fff04bb812f012f60e8f03b081e280f220f26479581e60103e4a0743061285c1e668cf7028f1282116d40b7b05bf02dc81e348ef364f38f1f851703ccd19ee4a0845bf02dc81de685190787227dc136e8df346d901c201ce6f57612df27a294020f33467b8147812de09f793230b6a0799a2dec80a23c6a310a442a924e1dea12de09f71f15c9c885fb84c98200a1198119c3c600ebd3fa007372febd0db40e0e6553040164f1227dc08cc08ce1feb075e84fbc9c8a3f197d4846303a1c1dac896f028f027de499c8e3c36c44aee251437590dd88db206db839cc0e1d01b20de2a3af436f01cf14c7c3ffc1f2cc4b943c705de648cb2721178e05e4143f83e698ddc49341e0d040042ef326cc93228a9b02a702a78153e0550074d03b3c1e2e0f5603e1013e050fe45f007bb21ef10b22296b52af04b8078783c58514f23f2935642dc478d22cc9801d26a01e1649349345492764cf83bcd088524060e8c48de0e910f0b2377077a8795492682cb10dcd1b6e0db606fb01cb01cde040145df3111112ee04bc249f89b785b749258200a2ef99246494942a881548154e0bdf074d81da01f0e040e02f4125f5163e437346db81c58870e859192af496d21d6b25d916de0f7745950a6fa1b9c3be992e40f77459543429443236dc16d60e46245c07be83060165886e698b506db837c80e2c0e6f02bb032b9195e8f77463d85f510d8286c4467d034181ab40d720341125587c5e3dea15544953064f87be820022dac90f891e8057321590102c846c0be8a2e2c5a341005177cc2dc44bb812f00b2c10f5649e83c6986ac860c05b7c3ad8615c3568637a18e10c3c0c3f48c5053e558b42f7020b283e85331c2c85b7c91ba48d10eb583d047e442cb06751204c2aa892500af6144f84a6d44cc18a944cc276e3f3524583d04a8d17bac39be22241e241eae287f07adb246d16de2133625d8ef6a1d6a1831203d24511e6724561e8c89ab90e70f8f85d70f330799124201f1e0f8e2484a18300b2c437346db836da22b50f421d6c15b008028bbe6200a15440aa423f729df48fb425c03c581e5c293c239c878ca45a123d915360f172145294aa47a2165950dd237491dc0f8f149e10ba9135720ae91c08f7a42cc07120387614ea21f0852295fec112e243b2118908a214be38b3293c2175226ae3f0c15f0916e840145df215440aa40aa70207017a04dc009ab21a3322b99188c8ca645d90f2d1b6e0e46917107be45b590b610c1848ab42cb205791d1b22ec0f7c8b6b216c21830510e0df604cf89bba450a36c80e4204803957439343060165a22cc2ef9196485ee05ef031dc0c7910521f1e293c243987cea1e5a36dc1b9e06ec06fb039bc092284de4657a282c477432c91b8e0dd606f7837cc1bfc0e1a07270399c0e6c049154f721288094208df025002edd1534845e45af8279813ce06565111a26d90cd204ec0993069161dca34180da85d8a0800849262242122911e4047a4c310efa42210522909bc84e1050584c98659270ec29d444be1ffe482b4517015240a940a860545814781474432a477781d700fc80fc603f021ea990b68b1f02c881f517114428a642c02daa40fd214490b04852903f11ee468fa33fc1b0c17d4216c22daa1e746719136604d8036c236cd1b6c8db2036d036dc1bfc070206fd920b4905e85400bb13207d0da28da645b510f1919f40cff0cea2365c1b0c08ba022e05f5009e884f644dfa312c8516276a9058c53623dd0a7e23a1481f87ff91f981dde075c03f203f180fc0896f240d813e2405440195c330ece85b097d4436228fb94d742c7c0b2207d4445b12038628843bb5e788716c384cb7ad1bc6117842e0c2a2819e60cf61dd9c3b3a40001e11088443b3229c2183082528db706e5022da302c2dbc85b0860c0bea21b051b0c86c4467d033fc1a0c0d17068f836980d0411ee0bb1047a08f2e07aa62f022a28200c8cf32233039d9338d04aa8fc2c4818d090b6f879f4448446b23f087ff91a111b6e0dca06ef81bd81bf60e060387039d80e82298f23ab83eec1f7c0eab03b811e2c0f00c7af443302dbc85b0860e0bea21b051b0c86c4467d033fc1a0c0d170695034dc1a3e069a06d301a0823dc09be23cb83d3d32a6865846592292814ae0cc6427c10b9e11443ffc32a6854223c9a2da885b097d44360a36190d888cfa067f834181a2e0d97068f836980d0411ee0bb1047a08f2c8a5607a7a146531dd1328137e04f88ebd212b23c82183225cc32c986f80caf465723358bc0c110832a6840145250150882d209bf027c11de441400491424821284093888b3047d01179083c84da0cb08cb247ff82da885b097d44360a361919f40cff0344034dc1b2e0daa034d03698137c176223af2296c14ac0cc647a7a336c0cb88c7e21911c1687ff8655d47b28b1f0625831b90c42a85232a68542144322df816d40b72216c21830133e46bd04dda37cd1b6406d80382096708bd6337044fd8116011665e6616d4a21a1a6e869c467d019f80cf8068e0346047a1509c10010bbc8fff025c025c812e604ba04bb03a2c1d1c0ebe03b001e201e2c079003c923c9c0f280796079703cc919ee460343060147809f00cb244fb825bc8d0246d5429f029c814ec46ed078531bb81de4851903c3315d08ca28db706ef839d80e7c0741237f82a6914d60a6a066321271198e0b970be1a66c5187448ba19648542052b82958198c849c464d82eb80cec8c4b04ef234ed0d3c8cfa033f0365c0da5137616fd18728d088db706e50377c0dec0e06038601c380e500e760ca9a15088db20ef245bf118588be00cae63438890e346c14640f0c899f144c45eba34131a111b6e0ddf06fd838180e1c0728073b11b241de48b7e480f09062352a29dc23dc868e467d034dc8d78995342a111a9916e4099f8d7742808c0f19c6421d01b611b6686dc46d901b681b740df3037481c241c1609b763548127111663ff5602b89bf824c029580905185e8be1181e1964899f029a02a691494469a234390a64198c99c621be214d85b5013848bd6078662f7a236813fc8866035230a0019fe0f1b469d4604a1e5a98744eda437d12ce10ee8657c32c914b6066c50f30db60ce343f8a33d8f0a858f8164448148f1b45bb82df9e7b4901d16d40b7e05b903bc91e3cc64d0249232c98ae8465146db8377c1bce0e76039f1194d0a840a6b05350331909388cc7049d02e5c3362993c0497a33e811e60d17069b835180910a3ea02340336912948c3a044b09cb854d2292a328436da256c37281bbe0e768c990a7325d504924659318c80f0c8a57052b033190938c60b064d8252c125e88d6231d22198122c8d176307068ca272032ad14140a071feaa23bc09581e4432f10492446d117bd13fc857006a32351d1a968cfa033f034180d1c06d111cf21a300d520d760bb1031f809108b464cf91e3b822109740425604916309049084fda62a839b236c80db0197086f904014cb3239a8295044c6218433e80cfc19be473d068e4c9e233e81a6e63168c083c6e114c059608c306211395096f028f117dd16d40b7e04fb917ed0b3110ce1e36b76244330165a01dd17b913ee45f0078da2dbc6ec48866480905985ddb08da8bdb41e81de5091654c609fe86ef837ec1c0c070e09c8aa1c85df2317817d6312a208213aa8ae916420b9467320c18060e0bea21b050d848d86467d019f819fe0d2a069b8365c0d3c069a06d3115d08b2045ba22e0a67198b700db346db23d190db40db703810377c1bf6139104dfbff5a2a003d190a684129454d236dc14ac655e0b30456b872506584ce321b611b668db646d901b681b6e0dc70719039381c6e0ddf073b116750a840a5622332127119b60bae032e2188018dc8c4b22ac21661208432c915348a6a053581271198c8cc7094d831b91874062103ea30e4920ac14a8130e456c054d229a88afe99c6436c236d91b640db706ff0377c1bf6049c42700227dd8e4137933600df3437d212711b6406da044f81bf01bfe04e076390e1a4387236c81b6e06d8072b037d8338d0ee20a68672a0cb0862106372312c8ab00f4644df0267c0a6842284525014a0153499ca432e2386919b60db2223341b3865924a6d198e059622a02671908740db346db21b681b6e0e27071b81d000e300e76057b8331914d60bab033b216310ca2065015af0bbe4ded85a0909bc89bb46d901318134cc24e4c528b6a80a3068e468fa1a4519f40cff06830365c1b0c06d40bea29d082b6111a11b6e0dca06ef81c380e500731039f041f6288c32c90a540987054d311a90a680a6a02700127113ac84ea4250113c90cd20509617727d783835143d110f133e1534c46a453501271172e0b3222202221c0bb88b760230a118988f00b17044f8226c893488b2036c236ed27188db2036f0322c0e200e2a072d02afc85dc2bbe19648987027522759094006690284a1c191c1c8db2036d01b600df428a035c50736439c236c81b740e5606fb88b0ce624196119b60c9b032e219d90c40a2c288d6377e11ee0a5f08eb8488a01ea36dc1b940ddf095d8118989348946268d445b87f1052c0ce2a127118b60baf064d867687ff8110883168b6a21fbc4ac86ef81c381cec43ff80d9243b621c4445a16c22da80a3c0fff2251a12d8895cc4ab54c7a39d948f687861fff12b2338d00f616d63eae08850fde12de0fff07cb23ead096c42d845b7078085b78780a24a828d8890a09f71451236dc1b940ddf0200a118508c4845a04591419836c236ed1b6406de06f9838a81cb40a3605df30bb815e48af34567017c117ee09f709bd0549890709f380a70a961451236dc1bbf0156177cc2ee0579a2bc91376855a85df446e0ce50a870535047d51154a5c065742ed90a98176a1c9c8db2036c28a0890d848a85cf892f8803239d91b6f11a21964a02606db0a2821dbc32c90db08db646d9036dc1c340e7608031955894d826fa1144212c4cf436dc1b950f6a86e6c3af06db837d80e590ee288803d6e1c9c872846d9036dc1cac0e730737a57a82ef22f2d0c20a89b0d8306c4468308fb57bac65c21fbc671813ee825e1b6e2a1286bb096f85bb19d421f72a2b41b6e0716039608b71502c5e2c0db08dbb46d901b792ed41479e7cc1001109e62aa0a54098750d3441d1f4f060c0bea232ad0d8286c4439b239b919f40d0606d901b681a2e0682036c01c201c1cfb9a19ee0656439b239bd1b640db7037701ca05424420687de0fca535e233dc0caca88d039b239b91cde8e7246d901b681b6e06de036c01bb81c96070e06eda63985950a68a1bb412c8096812721cac0df7877105de45f3017c8281427cd5ab50fd5435641ca43c221ab11ea244584fba036875703acd2c8416621f5c377c0e500e76551509f707e5233dc0a3cfb6215e68af244dda13790862042210550e6f4739273691b6e06de03940376ce61c22d82576118619ee43d205b78784867d18c4854381519da3c33dc876088763cf8887616d63bfa0b2c23a9110e430d86ef81c380e4c07281129049c83e722db87d9416d876dc937887060b2a216da15203fc88db706db43b2a14507d48645052ea1cd065891f984de86fb01cb03318c2ee47e70a97491507160e1dc32082a523cd86db29dc21c8d0d510a940a970803233cc19ec0e7646db836d808028bbe61cf215440aa442d8868d439b616c0a8754ea467191d4c1a390d22a3c5067d034181b2e06d4398b26214b5b0b270fa906d84c8124b091b64095b43bb0768118c0ed6829491b9853382e7c4abca6f07bbc19613f8406480cb90b2e53df048844ff2212a17bc10010852267a13e60736439c236c81b740e5606fbc053a1b9a36dc1b6d0d9e0e1c0728088522ee91964a88e489ea33accb5432bd195c8644064317b1945028a28200a36d81bec07160396093501054c2ee184a09ba86ef81ca1228c1cb01cde41ee54641b4615e6c2f915e518b5136f41a633c142d821a5a3c69543a09f70ff2236dc1bec0a362f7b040145df30cad0aa2055211fb83ddd13ee088729df08860577253bd1c548e2b438b238b90a9009f606d901b681b6e0dba0377039cc0dc40dca0394044291bb40bba4248a1288bb4c28da16fc28ec0a3c1e123fc89c3b06db836d80e2c431086410c3f0527204c8200a32c952b29dca42eb02eac198c8b97024e21bb91b6406e106e38118908c29c9c541104015d8b30b9172b432c952b29dca4f3e0175817560f3e445b0331908c28b9720bd0af3457930bf508440bf752fd0401617a81371086220aa0802c2ed177d04004417989485df30bb815e68af2426e21570182c17c240cc2efa159c8be211eed7de5c30a21a1e7687c8427d428a83101e4384798488942328ad85cb01604113c11ab14fa0aeea16e01f3916650b6e0b2cc28613ee08871451905282ef219611ffe056c2138a31c818e6063a063b032d81d660eb6077501dd81e5e07b807c583edc0fc40fbe44b7827dc851c8a2e053d014f885528866214790ae448081f92854a0f0648f422438090c067c467da1f9119f4067e05b9035c80d780faf42d122b6c2d650a75854cc28f85490f0645bf07e4848301f9116ee0b7202cb0e3942ec03e9a851e07e4614c8671920241b611b6c8dbb46d9036dc0dbc0736073b0396820e4f1f219ee1f9209f02667214407e4861d063682cc0a62d50641478839e0f066141a219a141509fc0b2c38fe4811059837d719c6436c236d91b768db206db81b786f7a0736073b039681f5e907205b9244582ef219611ffe41c94617030bc0c300619065b83ab80eb00772077383ca81ed60f8703ed01f840bc005e107dda25bc09f042080c3201e81846a8866211e9092c0f0291e8433e23f1919f40cf706cb9084831b508fd200c8e73473b21cf132a48db206db81b7817660dd60378a985851d907a20ea428b80a7c132e46cba33e80cf811e821130781a111a28b80a7c0a76099721b310cfc0d2b034e108980f02851a028c827295630261a844841e884450cf71f8d42211f8d044283a90400467b907a40f02c212031b2365d1b348cfa067f819f00d1c0d1a0357047b923442c7c0b2238ca03e8aec05d7b4365d1b348cfa067f819f1847c276c83ce8cee029d014f80a800fc660f90147883d0078160fa107e413ee2eed55c70b1f031b2365d19f417e830c738fe458fab058433107a40f0291e8485fa27dc0a3c0b1f1c652408851f027de0e7c4cb91b2e86cc467d019f80d39077214e4051a028c027792670267a13ee41cc090b81e0508840a3b20e8092283c7c8b1f02c88f3c43e8c33dc16fc0442209aa6a28539029d85630618e1ffe405103ef03efc1d56075603b801dc41e4c0f6607b381f041f6604f804fb83ffc824641ae0fc1040145df213181316a7860802898b04c3820a908b0cdc28316051e83550490511f300484d59067d80aac1241bbf06a84355233e819fe067c03470346931dd04981ffe07d0573d216444b8a11e802c3106341554418f47ff81884832005341e7f417808010a9a6092070e86770188539043ffc15160a8e054781508824c07d0573d216444b8a11e80c6982aa808008fff02c3105281e7e86211390219e02ec4a9560368a369d19f4068106ad01ac40ae48af6021302bf9082c4b120802852c0295105651b6e0db606e781bb01bec072c1085aa131405c0b7a040b823b9e5a410051bbe06f60ce2a1271175e045a04afa8f21479408fa0274820a90db0a5ac1b772b56445b036dc1b8c0dca06fd81179128c413e42740671518b68f660800845244df820ac47b2a66f4625810983a5215ca0802a12b11d788280447c0490424e223e80958082a444f263586db836d81bec072c80a7059415582af186dbc03d85df232c91ffe08661bb101f4180d60594206181108087c19c6436c236cd1b6c86dc46dda878d1b6406da06db836e80dbc051e0373037bc1be60e16070d038c81c7e0e47072f8399c0e6c0e37073301d001bbe0e76071f0396880aa298f083902a69818a3c7c6070832ad19ac0cc66073817c118ae067645d78127108a00a5680f30bbe42fc017e80c88052e4e08c0c6865923178194e40d543270326816b605ae031703319163c8a5b20390bbe465922cd80b808c9b0663219b014ae0a5b047502d39157405f04264818284dbc1290585c11440a5844020a840a8602a202a2a05e43ffc190c08da1e9f0bbe4221010f8338c86d846d9a36d91b768db2036d036dc0dbc06e60379037bc1be60e32039b039e81c6e0e6606ef839d81cb421e348391021d116e045102280127114de095e1027b024c0be0c08c4643032ad181c0609163d0bbe462f017980c82062203170902cbd042ef90be084c904dba30588e744401177c8cb24839101d014d60cc642e60252964f8047642f821908193c32ae18bc0646431201690168e2c2e14d60bbe465923319190c05cc0655ac9f0c20ca63c54d467190db08db346db236c80db40db706e381c081bbe0dfb202a90168137e4059445bbff589c8bff58228822d80b281182135e09cf09e9096a04b3049c84dda99cc26f425bc0b2c3ff21ffa0eb9c6aa40f7a07d381db00f1c0f5f03e903e7c1ebc0752051b027dc0fa88cf7201a403b86db037da01bc6f6c6afe403646db81cb1554c37281bbe686218bc08660221010e8087c19c653b68e4550db08db346db236ed55c68db2036d036dc0dbc0519037081b980de40df306ff01c181c340e4e072f81cd81cf407020713838dc1ccc0ddf06fd81c601cec0e5a07a5aaa2815ee1072120529f4463b088b71ffa90000136e89a6056b8aa3058d42ef919648c5e04c3813181894045242f822518128e3bfb308d05342d770e861aa90eda8200a15f079de8a2e053d029ec0a7c0a72053b0f4147f0c8827020a01198119c08cf0499812680ee80eee04fb8ff2c0ef08cf71feb01d790a323fd50ec90b7e4c473f9346db81c381cec3fa01fd7a1850098c32a953d484de8659211080ebc851903bc21d9119ee3f8e5fc9a36dc0e1c0e761fd00febd0c28064402630caa50e0c8e0e46d901b680e100e6e1ea6a32ad1936051132ab0bbe42f8239591cae8db2036d01c180e123fa3051522a6914ae5ec6196485420535a124865922698193c06120515a1c211b640df3039b026dd19568c86028213cd85df2383c0e14072c1954b31d85df2a7951b6e070a0396039bc42601072537f3f7443a601e281eb43f7a43dd233dc338c86d846d90386813ee99360f748cf704fb899351c34bbc51c3d0bbe46592fced17b40bdb030d030d8186e0661075902f380bd43f5007e3a33dc13ee3b060200aabc5558c3af646e3a1b9116ee0db2036d01b601c4c0e360388838cc6a04881714f302af824f816121f8e8cf704fb86719087406d846d9a36d91b6406da06db8371c1c640e4e07138fcf81f5c8b7253370b4f056b8905495642ef91964bed442f702f7818ee063c063d032fc1d6e0bcf05eb032ec0cbc0fca467b8fb581e0e851903d4a27dc7e1e99c6421d01b611b668db646d901b681b6e0706039b01ba40e120e27071b839981bbe2c734655ad334169e04da04d93e3e8200a31787db08b7205bb8abc51b8e86e446e5236c80db40db7036c01bb80e100e26071b01cc81c1c071103980d3340c5c202a03120fbb9102e098b056b828390a841784422d10b48200a20a9157c04d2028a229a809388450248f04004200afb74105488470269020591456846c47ed040044158d344102c88f646971cdc4e61104b85bf0eda0e6e4fb0d19ee0cf3067b03e3c08028cb247dd033191cec8db706db0fb1508900449612f3ccc479999c686592faa50b840b86075501e441efe05dc472721ca10e528db206db836e80db00e5606fb0ebbc1dfe851907dd23d3920e409f70ce308b0c26f410057cf689061f432209808900449022501030103c09f70221011811b8e86e446e5a36c80db40dba0713038d81ce60711071981ca432e48cb245b9816f075b685ca02ec0331977f60ad74ce93e7f1f4183e3de7942df853163e2f1235be7d8200a6f385df48cb50a8ced867cdc0ef3077d03a287ce00b3704fb86f8055e2baf65bd6ba9884fb8ea79d95c14680a30051904fb8f8907c5629e254c58a6e41b6e06ea06fb0383c0e14071407378a860538e2e6e472721ca51b640dba0399039cc1b96127f5f178f9401e66ecae08028bbe46592671912ee04bc04bd025ec103e05ec0787226dd76d43e3e464f819590a288c8627990c5e056b8f8d009388a6a022d017580a288b1e464d862e824c0295809040a0e46530a2b8200a2ef90aa40aa67619040142090209808900449075d2f10423041005177c865846592f6090aa20552055302f7c1d3c076807ab81038082005e805eb83e3d0f488b720baea1ef910cc3d8c1eea0f6647b3e88ef1eeca2258116e3391079d2f7711b640e1a07190397c15348a5706632eeed19b60bab064d81710711a8e37471d21b681b740dde03a1012710cec894b0625853e80cb886200635a365d0d988d9a5150233e80cfc0cff023601b041a56069c0357183d8374038d87610120a6738bd94422d036c80dd0120a09248cb242a1014d014d60a6a079d23319198e05ca1ed38ce71160e88a60719238cd0e348db2036d036e80ddc0e4f037a039f8093885dc49e5a5f0d12740b9b0234030e87b5888f3047b042b9125e8aaf0347233e9e92c893146968629068d24520635c317808a008b7024e237790db40e370733151e9ecc848ad7a608db21eca222ddd4942e5814ac14f0454d28140719c31781c340e32072f82a690b088a57029506248739a1ce90e788db2036d01b781c640e3703788ec21dfb41005177cbd441e8e225dc0978097b040d8207c0bd20f0e4799a2ddc16e43d671ea6af5751ce6873a46d901b681be606e904dba12090ca80a6a0a2907085ea3236c808a006e606f981c1811d609b74655050886592f5357aaa0514464d8331914ae12d930a50cb242a1029ac14d40cc64241232182f2c1ba214568a274653819500a8409b753d48a0e83842e9c038541005196484480224811280818081e075d2118116ee0b7206e3a1b911b6406da0713038d81ce607110719bc018659248ad1b640e1a072702a6929881772196485420535888fc284c3ffc1a2e0d5a06b901af8121e8ae745c7016a42d04de3079ec375b4ce3210e80db08db346db2c6581b6406da06db8391c1bd60e3706ef8ea5133988ba702e502e5825e42a390939088a074301d181d2c0e9b03aa03abc0eb43cf5448301d7119ee09f71776aa12816e4e3960e88bcf242213ccc84fb8eb4c5316ebde0924bcca4445024b81d0c0746074b03a6c0ea80eaf03ad013e0799e3cd603a22f3645316246b1e660ebd90a8c054876c309f702210f331d764241879a4b8fe467b875c94c58eec5338cf33210cc3ccc1dc53b8b854b8ef048034100578623bf7441381050118c046604670233c1266049a03b301dd01ddc081a1e5aa2a28152e0cf70679833d97b2cf2c83bc428ec0884247a791884f81e56a2df872241d7a177c89f7028f0988c0ebca9e546db837d80e14072c07378842d20e408661226832bd195c876e55628ac1c68308564047b084c045a485f04739a2fd81b6409b7470d0cabc0a222a6a78d4bc7a04fb8147878820460458b0a79517748db7072721cb01cde0db20839039cc195ea2d2195d0b7e05bb81d79722489ee04f783b190a3c08b602302371d1b640e56195d2150814dcca4e13ee3c3614f2a36dc1bec0e0f038901cb01cd40e6f78bf0a3e123f051e14c88825d78a63c245d9a82eed32e4a02002e5039cd323091b61c9c8e4f4394236c80db40db7072b038380e220e33039a039bc53223c195d9a8808077f219180b090dc746e52372d1b640db706dd039581ce60e6f0394841c8c4342df816ee0b7203af213e1b8ec1005104c0448022481128126c0937075903adc0818081e184b827dde09cf0650db40e4f0cb9241901ce6bb3506d9038c81cbe3b310b090e3303980ecc41614858445c7bb3582302371d0dc88dcb46d901b681b740e26071b039cc0e220e330394832c932e48eba556302ddc75b685ca02ec0331916348ad745d58315c2c741728188e2c2a09f0efd209388b9629e10cb25df421708170c079107bf880d00bb88e4e46d901b60338ce49277a48a3f03c483d5c1ed40f6f1dec2ef6c1decbbdd467b8f739c890a738ce34241848d6baee531709f71d830ef04200c19725c893aee9dd722a28152e0cf70679833d9ddc439cd0e78930246d901b781b8e06f15c9d0db206dd01b601b96eede1ce6873c46d901b781b8e06f124ff0c5e0583ab9dc58341ee9ddb4e460200c3e3c77648fc7021f2f5787e3ae2494c5827dc338cebda1964bb8944330ee2877448a47029201e281eb407b607b90ed1c3dd41005177cbb7005df2ee7117b6ee2e08028bbe5dc5a25dc0978079802f4817b053c48db706fb0397818bc09f70bdea13710a3c185a13eeebda7224e99276fe8ebf076581da01dcc0eeb0777aee017224e9a213eec0d276a489061dadbb7b82211cc19dba22df81f1e0fca079983f1c13eeeb4e08028bbe54e70edb10aa40aa603e201f19d864eda51e56ebc209f4b9da13eeebde0e6c8e6f46d9036dc0db007281235a9bb94c58a860234ca46b022808efc24e432c9148e052403c503d680f6c0f7203dd22df9da3c32c976868a47029201e281eb407b607b903bdd0f74b91204fb81478153499c860193b141d9d2e4480f040f07077981e1116ee0b7274a93b365d9b827ddd964ab14779c27ddd97c1005177c883b11130abe8859846b4883c2ef9764c8bdb1d7b2671908740db658cb036dd4e4cec6d0f300ef3550c0b9b90e528dba06e5849fd166eb8760a5813aa75ecab2f4783a3f295ddcb87608c4930d5cad040145df21548154c07c403e303be972242ff6150c0a71c0938845a02eb0b1a872721ca51b640dba06e5b7a89737222d9c404993575f68e1a481fa46b9326a38690e1ca6e71c3d246b14acaabc53b948b9606e3a17588a3c1e6150dc91adc9243bd916fc3dce75ca3ae71bb10e45516fc1f524b2085910ea3040145df2eb65097805e902f603bcd16fc0442051db9db85df2c0ec583ceb591e0e8b7e1f953a9e45bf03e3c177cba871578a6f8047520dc743722372d1b6406da06dd01b600ddc06fc0713038d81cac0e7f06df037981bfe0e170719839ec1c3c38451d5801771738005d602f82127108a03a7742471ad785df232c90bb005ca05cb0e1ec198c849c4270029bc245691d40c9022468122e05f0444f0e99854d43be86f183a931bd68abc537c00dc746d901bb8566638e50b83388b0f090cb242ec01728711a8e37471d21b681b740dde039d037b88f1c91ad1236048c036c236d91b640db706e381bc81c9c0ddf073b0e9d508b408b7024e22e58629c252a19648460422801271393250121b640db706e381c401c640e4e088022af9600c3bbd16fc3aee237c13c70a5d08661d3021d1116fc1d7274a68b7e05bb82dc80f040efa078383bfc1de6075e077b8e45513eee3960bbc8bbe47b98e8411e660eef07e383e3c0ef00fca03dd03ee80f08976242de02dcc0da48da647d9219f819fe0d8f06c3027dc54540a3b0f2121f510adc0c67027086f8037b623a91578a371d0dc88dca46d901b681b6e06d806df81bb81c4c0e36072b01cc81cfe0dce06f301be01c660e7b03760e114725c398405e5a17f00be0b9c05c3d83d19727284cc03248c078200a2ef919648eef1cf4a2f6817b6061a061b030dc0cc2066203ba02f380bd4078242de02dcc13ee2a2a051d81f4955e28dc74372237291b6406da06db81b601c4c0e36038888f716a0488170459010c4157ce76208028bbe5ced212f00ec2078a03c8817a40bd80ef344fb8a8a81476078e494023dc87e503e3dce9c11854ce8b39c46e3a1758ed2c100573908ece077ba27dc54540a3b07afa99351c34b91c1c3d077807dd01e110b780b7307d92e6e06aa41f52196485dc45d581758198c849c42280c53993e432c913ee0a3b0f21213840b20056e0df006f6c47522af146e3a1b911b948dcb46d901b681b6e0dba036c036fc0ddc0e26071b039580e640e7f06e7037980df00e33037603878708a392e1cc20e6241e8c9c265c3d832e80bb885d6024e2c538279688de652709db1c99a33e80d500d9772fb089e022806915093888fa048f250a04774177972940bcb4361236190cfc0cff035e01b001b5c0da61cb806b5dc9cc196119648a5f1cb0232384782065c466381880198c8c6b45d5817713fea8b960537849c832c232c972a0135d46598331c0a500cc64d0302eac16b485dc447782e5862a08542394b06584659218800c62065c5c8a0672832c232c90bf80c4f0635a188072728a5f032481330356e8c0742e50363d198c867e066d91f186592317837969a00031723398d83c6a01191c1b090d83a67f49ae41005177c85f102f82e459290284fe0264a205c113c4f9e08028cb242e102e180bb889f7072721ca51b640dba036c0372c08c2998808c50a3b237935520efd0b9b066d9c9784830e3f9147e0766078781e241eac0f5703d901ed01ed40f6e07b783d6d1ee68b7705b9027dc545438e51ebd040042ef2e329081404b804b9025cc09740e8b03b001e201e2c0790079381e500f2c0f2e03c6227dc1e648b7705b90e3701e14b8e3428f0dc85aa643c6d0b2206210cd2a19e00a78122e336308b61c6783c6d0b22286b44330147808c29bdb06e3a36c80db00e5656a7388a1578a6f801b8e8db2711305de432c2e28d0bc40bc60617030bc0c300eae03b903b9c1e540f6b07c381f680fc20f9747e322dc80facb8ad0c320e2b80fa2aae342c8847a1508e18da7150acf6714c859103e8ae2a013eeacf610cc09f76a9b0636485f847a1844c10010924b7ed444581118111c0e8603a303a581d360754075783acc0eb42590474fa16440ea289f71c35a1d7116eee22e0bb005801635051e6e4308b6628906ee037e01c041c4c0e36072b039cc1cfe387b70f307295723236e8113c0dcb08c10cb242ec2b5082ee2175809388450023021b911b9486da06db837980e220e33073d839bdc0446f8037b623a91578a371d0dc88dca46e5a36c80db40db706dd01b601b7e06e8037701bf00e0207040384038981c6c0e56073f837981c2e07110719839ec1cde0e1e1c228e1210eb88b777027074843ae22dc9c1d4100508b408b215778127110548b9618a702529084211f60bb90bbe46592e07c0bb88bab02eb0331909388cc7052d8114012949be7593e011a019f405f0468b834dc70460488453b814792a84100511de051c0a0331778200a32c90b940b9606632127114de123b5c0a020a910bed2620a38c5d6196488b61c04217600b940b9606632127114de11d408e3123b8200a2ef9196485dc45d581758198c849c452d811401294b27c02f8231686fee0b0b42108abe85df232c90cd20c4704df8ca5513d68606030502a18655c17790cb0b7af45e3831c818e6063a063b03ba80eec0f2f03dc03e2c1f6e07e207cd21f9116e40faf5bdea219823d0867c467da33f913ee051e067d019f819fe06b206b901af00d6005861aa606f8015ec0fa642c882aa80c42057e42d121710090805dc45cd8b5782002ac1c6f680816447b015900b588d77593c06bc823602abc0b44a3e1494b0d729ba70de8c3e74391d0e488db206db8372808c28462444f0114038fe10061f8e0f3303dd0de4110cc0f8e07c781de01f940fba04fb8a8a80fa8aaf146e5236dc0e4837561bc605c19bb101f511dde0f8e6f170b8f6f090f8f03bc03f281f74376145c7827dc177c8cb2577c0671837c01bdb11d48abc50bb88dc743722175817560db2036d033190ddc0e5606f301be01c660e7b024e2296c08a013cb4e8cac9f011ce04740623817c109920a362379057c5cf52ac51baf0b9e83ea415f013ee2e171bab017050e488db706e52af18df00abc5174e0dc742ee236c8172c06ee5661040042492196116ee0b721b8ea1024118c08c702320232c1d7e0ecb03b403b781dcc0eeb0493812501dac8edb5b9408d2d469e8d174346216400b220cfa033f035dc1afe0d731192a2b680b409255466505a28433027dc0a3c2a2a1aa6076c823608f81b8fc10e8632cc68a08d80aaf0b41040042ef2db911536054e054f02a7c0aa00769078b81eb01efc0f8607c503dd91ef6b6ff4258047b90d1c8d1e467d019f81ab406bc036002b9d0ae4890b02c823258200adbcd10cc36eb4bb1227dc0a3c06d1467d035680ae485916dcd04924573a35691abc8cfa034081a381a36a2b20802886604fb814786dca354b0f79059151fb347d4433027dc0802b6ca476701e281eb407b607b901eb95454051e07afa99351c34870e470f236c81b6e0dba036c039581bec0dcb1a4034988200a1249177c86585b430d8bd0aa20552055302f7c1efe07c403e3017a01eee87be48f4210d0086c086f033e233ed19fc86804341233e80cfc0cff0340834185454051e068b81aa01ae40d97068b034b80d3c0d4e06d70347c1b4c06a2036203de923dc17621a658da24125e88f302442236809f8369042990d919b1fc3ce908ac08b619c8a99d114bc0b9b2aeb08d61b2d0ce4c79d410050924882704670233c0ee80ed743b7247a1086804360437819f119f68cfe434021a0919f4067e067f81a041a0c2a2a028f0345c0d500d7206cb834b80d3c0d4e06d70347c1b4c06a2036203b6923dc17621b27a121011e6092f5b212196125888adf0964229980cb885c6031002d1918d6863e21470492432c2122111ac08da0497a13f06c86853002a0a28690c9048f26c7e0ec6445b014d195d44b110a6405414c3b212490bbc8658431883338138c04f0432e264d1095406724301099e8249217790cb0b4971aa8814786bf891e8421a010d80cf88cfb467f21a0954540cfa033f033fc1a0c07d207cf21e381f4e06a806cb834580d780d1f06d301b1023dc17621a658d8000a828a4f0294024bd0cb888f305cf8a6c92aea856e022b22d69300461da14bc355903cf222d991541f301f360f1a03e4226adafac10016bc4124a0b0c1bdb0df008ea40c4235e80230a371d1b6406d8072b0d26145907312114c08b2045b011681e76b5c46b9d06d14369236990da88cfa033f033fc1a0c0d1706a701a840d22048842360235811b418944497a13f01096631e0800840142850d5fc1054882b0c4a22128109604266b67065842a0029dc096211ee52010498c0d1c8691467d034181b2e0daa036a031ad0cb8a840214704925ac6a33bc0cf0053a0bb1269090da48da646d3a1b5119f4067e067f81a041a0c0d17035901a500d3c06bc036001b401b0c06b103488122109e28af6046b0319c189e10a34497a19280ab019f0459d24419ab9a345d0d188d1a467d019f819fe068e0d21234980d54052805c5061ac2a0c1b611b76934646d901b781b8e0e1a039b0396808c4b27404a30a9a82002212810960488446b023681e94b567024e24d181bbe97aa2f850cb2452b05f9914bc0a6b06632331c172e1a4242ee233e817360d9709af224c832c229980a64065c48572331c127472320b22a0f26a8e07cc07cd83c680a3c04014ded86f804752353555e3040148f4210d0086c067c467f233e819fe0d1703540347c1b4c11ee0bb10d4841f5c0f1f03ec319186e3a1b911b948dcb46d901b681b6e0dba036c01ba00ddc07040384038d81cac0e7f06f30385c1cde0e1e62f1051e0200a2ef96a36881b02f4b2448200a2ef91964b4fd430d030d8186e0bce02f50abc51b8e86e446d901b680db00e26071b01c441c663502440b822c8157c058e42ec0b068200a20a915ae192342ec058c8200a2ef919649bdb0df008ea455e28dc74372237291b968db2036d036dc1b7406d8037401bb80df807040384038d81cac0e7f06e7037981bfe0e0e070b81c440e600e6f070f0d33010549a451a65231dc0c780c7a1a688122111de34c714550468046d01ea513161422133ed2ca694cd3260b20a70262ee100608028817697b049242a1029a80938893a05cb024bd129488f30234048885df232c90a3c34a7431e031e8179e0cbb055f0d2c509a005340a290c5e0270013480a288542053501271248e8b960c7c86248269349882280abbc08c28dc746d901bb80938894b085722358091088ef091da29789644147900d41005196485c205c301e441f6c07dc03e5217711c9c87284394a36c81b6e0dba1515014780db00e5606fb0372c1f3ea01a4230a1189085c4bea08028cb25a2d8d1110b840b8605c383b7c0f220f7f03e523ea90bb8aac515838ccd066740e4e4727a5f651b6406da02c881b601c660f9f44fb8d061108e0564041522b9d113c0554160f0401476701e281eb407ae43d8aba01560e2ac504fb8d061108e051e1326a38691c3c8db206dd01b601b96082a4ce30227823142ef91964b40645ed02f6c186c0c37030e01dd00bd407cc47d72ac1c6112327a199a0cce8558a17d942c881f4913ee040042ef2d061080408f602b20afd015ce8aae05e5ad07d114c08b6042ba26683d0cd0540f4290a319840cd9518d68cfa5ab90400440b220ad7a041005108e05640573a15506816889e0228020a9245e8f6667388460456ba371d1b64389a628209f715628cd9d67fa076e078f81f600f7cc8d60800840142ef22ef919648c5e15838c22464f42bf4199a02059108e08f602b20a8a80a3c333a0573a1550155c0bcb42fe0cee50bdc0bde031e031e81ddc0bcf065d819781f4eadc70d2286f6c08c48dc74372236c80db406d80384038981c6c073206ff81cc010548ad719e1a66cd0a8405360923a1891098819cb4cd90c5e03d1218b82146099a0635a215d187408a6085a12478200a2ef966b08552055302f7c0ed405e807bd2ce4c1e74b3aa04cd0ce71114c215e112c330819b2a33e80d1c11e14c0ca47b854268528046b017180d18985e127f046046e3a1b911b6406da071b038cc163485d8160f08b6029a0267c66dc0a9a59c1a11440a58052a0880211811b6e0dc74ce0a36c81ce670d218bc337046d9038c81cbe3373031202c190bb00b1a471ba38ed0db406de06fd0381d50e432c90b940cd7160d06fc0380aa1c870d238791b640dba037e01c041b96b96e1f360f7766b10688068b834a81a6e0d5a11a5a1229542688d6046d029dc1a3e889a64bd04004200a1779649e8827023302338119e0ed743b72ab14560e2bf4040b223d80ac82a2a028f03b6964f433334453022d810ae8ec644cd0ccd017968aae0573a35691abc8cfa034081a381a36a84e30c48fc2177c8cb259780cc1514bc0534053583b196636046046e3a1b911b6406da0384039581ce60e33073d833190b94327c02f8226991fa432c96534076459840c9b5198e0cc64739a1ce91b6406da06e381c180e12046142832283d135e0ca7145704924493012c0c2dc32c965740a9a4763238691c3c8e1f46d9036e80dbc070807398372c0e540a2a42302c975193608a706632331d936c32c90a8432ba07632cafc65ba046046e3a37291b968db206db836e80e100e73073781ca41454b2a72f030cb25968236c80e100e7305152289d193604ca06632215d198e08a764db0bbe46f9838581c9c073619578ca9c2f621c114515232ad0e128504036d026dd1cae09a60be11072432a0395d145486da0e13099f0513a1c210e12870a46d901b681b6e0dc706fd0381972dc1c181c2c0e4e039b0ca9c382284c60322050886592172814ae0cd602ee21d9119568b9b046d0323809128b5a48310d17846d0292c23668cff068f94fb837e01c050f142ef91964846046e3a1b911b6406da037e01c041ce607110719839ec198c85ca193e017c1157c04d1062d02c2d13d48c47137f11cd03110b0b86852342d19f4067e068b83479509c2ef920e4201a4e6221444134c1fd11957089608f0a33e81a2e0d2a069b835684696848a5509a235811b40a77068fa5ff819fe60f619648a2a4513a3238193604ca06632215d0b940d0e42ee21a0417360d7b16b5040145df2c8d5103605e9078d2ab8d558a057c170e814782f7a8df3437d237d91b6406da06db81bb80e220e3306e501ca0157c04615600901c82002c71055c607c943e42ab14560e3089040b2211c0a3cc86e19649be011d48118538c28dc746d901bb81c5e0e36057b86fdc198c8a5b033612a898cb0c85d34028c4b33770f3b58ff06f6c0c420c6b58e7a36c81b8e0461423121168112c31d646dda4d190dbc093a072d05ff8303298404e62233e8096004be2b0919c6421f01b611b6c8dbb46d9036dc0dbc06e60379037f80e0c0e1a07250397c0e6c0e7a06ef837ec0e300e76072d09f4415ee107218ec222dc63ba049c42eb029a80bb8a24e1535093a0bff0c3b50c42055831a90cb2588611008200a20a9325e083e024e273112f54377e0db00e560be1073111e9484be0525823685eea10a342ac2b578200215f0632807c9558382059108e051e0200ac65863442af14ded88ea41b8e86e446e52372d1b6406da06db836e80db006e8037701c100e100e36072b039fc1bcc0e170737838798bbc2ef9338c843e036c236d91b768db206db81b781b8e07100719314c87272671cdeb41005558a2e1d1578a6f6c37c023a906e3a1b911b948dcb46d901b681b6e0dba036c01ba00ddc07040384038d81cac0e7f06f30385c1cde0e1e028f0c5d862ea20aa09a4806a08028bbe46592205c113c3163054d2c541629c0482422d017580bb885ca0663247500be091c03989040145df232c914d40a6b024e21208198c8b9609e5a2398084209fb0923a19a40c4405f0464f084b4655c2a6924568b96025093cb86ef8396820e42433568b8440158028bf2157d19c6421f0b919736410010804082b17b783e6c1e340ed707bb8c20c0f9287c842360ab141564308917ba827dc0a3c040146592c3cd08b408b2045b020a91e7686d846db236ed1b640db7036f0371c0dcc06f206f9837f80e0c0e1a07270397c0e6c0e7a06ef837ec1cec0e5a024e2138020e4093a187d222dc621413cf0bb90cb2462f02eac0bb00cc649e5a296c08ec8a9a4c7c85f0d190c0c4a4655a28782efa283a08c49cc4444b012f830328837467d0d078200ac30c15ee30bd079dac2ed0bbc8c5e0ce3210e80db08db346db236ed1b6406da06db81b781be607360713838dc1ccc0e76072d041c861a80b1b458d2312c1756c22e0bbc8bbe465922b5d0bf80c16060781824179689b742c7232ad0c3c04be05d5831ec21806b621c5e871846d9036dc1b8e0db633e70401585906f6c08c28dc746d901b601c6c0e5603990aa584154671908740db346db21b681b6e07020713838dc1bf6062113e8831ad18960b1b44f52134456bc27dc0a3c240a483921cb11cb48db7036f041491b76671a152e10065334046082188af2872b05f0865921980110ea20a0d1c0d1a034c047b9442c31ad43b818ba1b2e8d9a467d033fc0d1c0d1a54270cb242be0bfd519ee306a42e102e181d540edf03c883dfc1f6c07dc03e52177116f60e4e4394236c81b6e06d8072b01c58515a22dc530904015829a1048104c04480224824d81d640eb703a82c17813ee11821b8e8dca46e5a36c81b6e0dba072b039cc1cde0729028f185a981781eb80f980f9b078d03b5c1eee09f7181a22dc80f92846c15628bdd40a3c30384ce321b611b640dc707270c0e5495a88b75cd90abe45f90b0a97cf8f3b8200abe7c1e76a5a237d729e254c5836dc338c051e42170bbe465922dec5ffe302445ed819880ee809f70443814794ff4100560288827049983bb813ee0887028f030ac421698d10579a36dc1b94110a42c0a22a86592c02d148e052403c503dc813ee2a1e028f21089803a221c0a3c09f75105298b11880c00d800c256824e4a8740a3c62fa515a22dc53c1040145df215440aa4076a07ad01f100f8c29be53c50450223f0eba07c783ee81f8e07ba03bc03f2813ee2fa95562810050cb08cb247ff811b05eea07ce4799891d4110e29f24df5a36dc1b6c06e006fb020a908b004d017e488d2d1a2e8d1a467d033fc0da206b606cd0bf28198c8cc7032e26fb14d9429b97e2c23bc08648aeb051b09bb8200a2ef9110e1beb46db836d80e58082a4cda2116009a00dc74372236c80db406fc0380837fc09e884f644dfa18b044ea845102f822a2c188c098a13b50f3302360ab145eea07ce47a32221c53e485b807d9219615f1a09164c202345d0d188d1a45278225c19f4067e067f81b441a4c06aa049fa15050b8c46d20bbc865847ff829cc096211ee4c0ca34790d2290bb467d019f81a0c0d6b06cb836b80da805924315031ad187c062005e5a98b032e41b051b0c8cfa067f8345c1a3e4a520ad82ac504fb8bd0115140cf70679833d85cf287ba0200a32c91f1e2f5a422401124126e0eb2075b811814cd0331a1f8e0fba03bc0100519648f3307e50b891198c8e73439d239d90e788db2036d036dc0dbc0dc706f5836d80de2082a4459010b008c0845028050bbe46592bc7917b40bdb061b030dc0cc20662075901dd05e662e7a0fa5057c023602abc5bc02c2f03d0a2459116c0d1b43408357815ce8560058da38d91c6e8db2036d0371c1b6619c655e30401577da2098089004490225024d8126e0eb702302371d0dc88dcb46d901b681b740e36073981c441c6607291783abc1875d4b9e83a9415f01964997245bb8b7800e929bf70663217281614ae58160f2eea5775a15f1617c1b611b6c8db206db8371c0de40e3207270377c1ceca89a171eb9c64620107248152e7a585f2e4b175b2bb985cf43b6a0bbc857c03bc211b0155e17e855d8824591d8c8d174346234691a3688b6067d019f819fe0681034501a381a660d3b0356035b80d8206ca036881a100d380d7306bf036781b340d5e022b02b9d5d76046046e5a36e80e522ac61601876e82ef22258106eab7b426117d58200a32c95d4485c205c302e1c0f220f7f02ee239390e528db206dd01b601c6c0dcb0415222c808c2885a16352e7f43c503d681ee42e8042be0b8dd0802846c15d8824591e6e8d17445b033e80d822e8c041521b611b640e1a028f264d9740a371d1b968db206dd01b600e020e5603948ab1856d61ec6087411865cf43d7e5cf02e7a03c703e9c1ef4ab6a0b22a1e254541f520af8b0d208a21892116c04f442302150808a066e616ee0bbb572ba95985dda65f94e4432c90db08db646d9036dc1b8e0ddf06fd839d808c0a5790228026fc0938a3d942eb0316ce4bc118109e88451137f0622157d19c71c9d0bbb4946a39390e528db206dd01bb81b9604614231222bc8fac10010b20234912ec06738575410051c9cae4146d9010b0855439390e528db206dd01bb81b9604604228012710a6c48ae166e046c055785fa1122c8591068ba1a3119f4067e07c781ee80fa88f3307e5035b81ae62e1d15a4aaf18659233dc19e60cf6079983f283442331a5b8e0f3307e50a8cd70bc39d91b6e97e25bbe0f4656f00b7341f64adf7167522368087419c643d521b611b668db654c5a28e81b6406da06db82e9c263c0dc70719039381bd60e3716baa1771580205ca151ca1509027c32c9096004b108572211c174e131e0ce321b611b668db654c5ab5d51b6406da06db812601c9c0deb071b839d80bb885ca54772c2f57632dcd07d9232c9338c86d846db236c81b6e0dc70727037ec1cec25790ce6226fc172c05ca0cc3a3d985a7867190db0a98b46d90391c2e0c1001080285de45df233dc1356051e021f010e858682cc416adaac1c30c20816447b0159009148d17468d2346d46928cfa067f81a040b200d0a034501a381aee0d7f0355036681abc0ae742aa02ab81796ad6116b62252c5aea19c644bb812f012f407980785a22d85b08049c43772377954308db2036d037cc0e0409b744f5213d119540c4b062d8150818d68c3a24a3045005cb011811b8e86e446e5a36c80db40dba0380838cc0e5209ea4a78216282ee41b611b6c8db206db8371c1c640e4e06ef8b00424e412490bbc865847ff824bd115c0857430102d69174c8671259104924c202428c124c0c6b431011e18200a19615a0c082a436c236d91b768db206db81b781b8e0e4e039b0377c1bf60e76072d0b1cc55142d15446d0235858e2ad1a061d03cf95a5e048a468ba1a311a348cfa033f033fc1a6606d10344834ac0d380dab06cd0226818d698475913040042492b47d08f0042a0497a1a391a3e8cfa067f835681b2e0d860573a31ad155c428e08008492485722059095061da58e288b60230211400b044aa2122cacea068d23cf919fe04e106cd0b1c5137e0c3a045b031ad08c08c4b022823d98200a2ef912ee04bc04bd025ec0f300f1f45b90a78953720db706fb0383c0e1409b7567583c2d558c88b60394a13d11b74054206e5866e508a01182598e040042ef224591a2e868c468d2346d19f4067e067f81a040cf80d6e0360835cc1b340d5e040b22ccc599c0bcb48518266818d69ed60d2122138114e478608008aae0573a8f8508500856031f1a42823402368591a3c3a08028bbe4539829dc096004b108f7242b90d1c8d1e468fa1a410d228cfa033f033fc0d020d0603440345c1a540d3706ad035c80d7c0daa034f01af00d800dae06b7836181a6c06d4044d0acfc58c68468046d0241c549c2c8944bb812f012f60798078fa3c3916e429e246db837d81c1e070a04dba5db50a108542065305148200a20a90db08db646dda36c81b6e06de06e381c401c640e4e039b0377c1cb42c731638a30e809cc89ce44df2b1c04c341f6116e4737220e490ce0bbc865842f8830f8157c126304e72b0040cb885f4024e2333d0b884a9e08008fff08d988d2d166605d20215010a415ce857445570b108137c2c4a4200a2ef90978097a03cc03c2d1e3e88b605b9014d0537213d20802882a436c236ed1b6406de039b03969620c428c949c196145f204e6432e279490c620672463d832380cac8cab45b901f60839410010804046c05578b08d096211ee43472347d19f40cff068b835681ae406be067f035bd5f1c24592fd0abb1068ba1a311a348d1b42c8033e80cfc0cff034081a280d1c0d33069d81ab01adc06c1036501b440d08069c06b9835f81b3c0d9a06af0115815ceab7b42ef22b1c57f82f2e08a00b960a7821181162c177209248658426106605187c08374635a225d5bf41001102cabdc447b012c023dc868e468f2347d19f4067e067f835680d7806c008d9aacfd527419611ffe046c05578122530500b33303f040042492aef4122c848a446b0af1045da88164857233e80d0484a8069781aa01b2e0d0602a0a26b90d8809c70294025fc48c431ae080084924214811e009ac892f4bd98d2f8200217791a2e8d1b467d01a040cf806c1069902059135c984309ad04004201011b0155e17e8448b24a841a2e868c468d2346d19f4067e067f81a040d140d33069d81ab01adc06c1036881a701ae60d7e06cf036681abc0ae74249217790cb08fff15c282b2d16662b7b45ff816890b4088ab4635a1990124c2e3a0bbc8ac70c2022f2d149e08970261100a866f819c02aea24be092485de432c22b2d16660bbf05ff830180b4485a04635a199033da8640449f0130081c410050bbc8bbe4415811b0155e082a448b211601a36868106af02b9d158e0bcb42f8817c109a80c5a029a04f6863fa06c86db037d80e581cc44839099cc4ddc2e580b94049c4663214d823a811c624570dca46e5a36dc1b7407240394879750b828b4f133b19cc82c802b182ba417790cb08c2f030c018641e5407e102f00178409f0acba174e05dc45cb04a3824e4a62cce34abb919dc053a029e015001f8cab04428f067190db0a89246d902dc81b8e07d655838ac5508d809164346219f80d3804004273210604e541001102c88f602452345d0d188cfa033f0618c0d3807a0445b01181112c139a0cf8aafe19fd2a420c6d1bdb1578a371d1b6406d8072b2afa867d033fc1a2e0d1f5427051e08390731113769c6e4265099cc1a6e99b20f4104624230a22c8d22c100109248c6b517b0365d1b348cfa067f819f00d1c0d1a23f52add42c88993d50788540053f22f683e881e381f4e040143ea233dc557086ee46efa36c81b6e06e106e3837cc1b6c072c0ce301189325e1c9c0229220f80a3c731216e4420a0800849242a005d890da28da6436a233e819fe0d06068b833f80d2247ea0fa8aaa7421f014785560046142312226c80e4371d1b948db206db81b601cac0df6083908fcce62410050fa8aa8846db836d81bec072c04152671828128dc746d9038bc1c6c0732057b822c808028c5e028f041c8398889bb53398269c08622674458da2eac317432c916e4677a1b8c0dca03870138409f02a7708292118908c28b72022923e7912742a6411f806100116c1e7a0a3c19c646dda1b781cb41072120522dc81f3caa640c308a9a808a444021274184003cf222d808c0894632a704004258012c423dc868e468f2347d19f4067e067f816181a2e0d5a06b901af80d7806c0067f060a04696846c040b21590464a8b3b15cf0cb242e102e180f220fba4ce3233dc0db090c40bb90d9746cd233e819fe067c03470346930f4331914de1100422d0160012be8b5e1635261b09152a27338d0da6436a233e819fe0d06068b833f80d2298ee0af8059112c8283c93b80db682ee2175809388450023024f2d162c0b4a29e108870f5d08871e3509bf09e9040145df212f09a441bc532fc86de039e100682ca07d088f722e586592377c0e50107d42e102e182ed4a805381e19b454f39c91858b81149107e2bba08028bbe4579a8c80579466d133d49ca923570c2b0fbf810051b6c0df6038b026ed15e48af34218a07a8230a21784154a7bd0a9229d620fb29ec177d096e051d849094f12a7811b6e0c260615132385cb0bbb91e004018394039d8200c65ca1ceca75e479820aa532ea98b0803239cd1cec8db206db838a80e58a612200ca5be0ddca99e1bbf0cb243c501e440f3080a20c70a9c10cb106d846db236c81b6e0e4e06ef9081883f8bba871b238dd1b6406da072701ce8cb94a6c890f47398ee44614c657c36dc0e2c0c2b0aed0bbb45cb1cda8380a1c091b6406da0727037780e7491be0bbc8c6f431c21898c00c1b051b0c86c4467d033fc1a0c0d17068f81a0931dc1e110b7c1f3a0a940a970803239cd1cec8db206db838a9450c377c0e5023171777071646250b2e11880a5bd53160db7038b298485c788fd52de432c90cf40cf2198d19490d190db64961236dc1bbe0e761197110a851ba0318200a2ef915e68af242ad02ad8465417c21b6c92c246db817581bbe28965011049c86db24b091b6e0bab02eb289394ab87bc864f185386ef81ca01cec246e2215296144330a58923dc868e467d03568110e18ab1eed04420ef909f714ac247b90d1c8cfa0359091050b8805963c7b294a0ef909f7529f065843592359919f4067e036881b30865ca4e80ef8844214a522df87c7410051f1ca43b52e80841c475e0db70248212451b940726039407fbc401484da166423dd450128af07bb2a4712ec48f8e4368a1b490da88cfa033f034181ab406b2035e01a4416de049242b922b990c180634043302bf90afc893e02e2024bd0b2c1be01480a40a824922dbc1f1ca8fd44330671915cc86d846db235691ab68db206db833e80cfc0e4e06ef81a381aee0d6606b98a3385090892f42e20165848a485dc45b902e6c519e3dee519805960df00a3e03d663dee51ba0492432c2188418dc8c4b146f819710da286d2436a233e80cfc0d060359035c80d7806911220aa3380b88092f42ee223cc17362d5a0c521a010f390492432c2365d0d988cfa033f01a381aee06d106b981971519c092f4479983e84798b56846b02e2c2d0412490cb0a40445b903ded513e8b8a0359235991ace8cfa033f033fc0d1c0d7703548356c0d740ae6459fa16811996090e0242023580a828b5644ab092f86258c6e8599091e47c748bb8200c24592c22122a0cb08541496791b485950a2485140289546db81c5849a86632513a1006187e0b8a0afd087a0220882a867d06c983148c6e83108c6e84c3814a942d45e1c65941ca025e6a23a1bbe913a1b6c92c246db82eac47bc44f61c9c872846d9036dc0ddc06ec4cd30db706efa650916d8135950fc26ba1f949cdc4fc00e6f85992478820021229122c8429020d08168e74849c82002177950d6854e054f03d5815d48d5a467d01b442ec404f803109322942823c3d428c1005177c8db606fb01cb03988907204dba1348134c082a42f8210701074064421fb099f029a02a691c34870e46d9036dc1cac0df6210704f82f730fff141e01dc01ecc99aa1b6c19c64b5126e145bba66585552441890e8d97836c236d91b640db707270377d22942e280c7c333e0a7814302ec50492432c226ac4ed88a3f0290014840a440a46074b83b280ecc078907ab81ec81ed40f6f04950196812de09f7027c09ea01ee68cf7028f09f3d338c843e036c236d90db88dbb530e836c81b6e0dba036f01c401c9c0ddf06fd81c601cec0e0b071f039681554055e057b8166820e40aea47e723f5d1ab48ffa067d03fdc1abe0d7f07f983fbc0fec0586065923ffc15ec0ba602cb091491f9e87e843fa03f980fe20fdf13e883f2d1fb48fdb43f703f790fcc87f044fda1fc91fce8fea47f583fb90fd287f847f901fe91fec07fc47eb23fed175605d803ff233190fd48ffe0643016703f6413814ede26fe4f46a5db46ad21ab91abc8cfa067f81a040cf80d9a068d84d290a7c0540024529ed01e6c840042cb022d82fd00461440b2372911ec0db7134d87b08200235691abc8cfa0340819f01a760d1b024524be42fd0205a31c2383a10cc0f73467b814784f4426a21ded11e8421a019f119f68682467d019f81a0c0d3706ad0365c1a2c069e06cb01b104f10929e426502aa80ae49267430f0165837b609b6425f09ca879b222a8155405de42b929dc81796861e031b231590ac20b0e03d82973d16e4089604e5298d5420e23af026084e447a3c2b1c3d661ec22f16401a0b2c08b64cc9261d338d0400424929c85118c08c702320232c1d0e0ebf076581da01dbc0ee6077589c9d120c234c04b7827dc09f005de51a7a96e810cc1fb045df817c40c3c0aab0e78018e10ae48d974366233e80cfc0d5f0360835981ae60eef432c232c918bc0cf7028f08e3116e40edb42d028e1c4dd885c405c503b1d112c04e1032e2165847520462466d81b91198c86da052b81cc01cf60c4a2f870ebb44b7028ec13ee044213510eef938a266a92dd018e11b2e8cfa06af82aa84db40af64e2f042409e3040042b929be903ec10014d348a7f0bb1297140da286d246d32369d23d00cfa033f033fc0d020d5a03590365c1ad40d86035889be015ec0621055502bf90ae484160213266f8200217793a440bcb42b1031380ae4863642ab02be84cde8424492105de42b082b1c15ec24c517970db206db836e80db006ec06e5994385bba40882cb05229395219d20230a1168dd0c10010bbc8658427c018844b7423fa42b92365d0d98842602b1033e80cfc266f4e7801a381a4e0d330356035b80d820d9f036b01a70105c0416041782f2d205e783e19648cbf07e5233dc16fc1cdc439b239b91cde8e7246d901b681b6e06de036c01bb81b9c0e4b038701ca01bb61fef0248a83a9406604a011dd0cf705bf090ed420e23af1095899292fb42dc9085c10010bbc8658533882aa809f0062112dd018e10ae48d9743662109819f4067e1337a1a381a4e0d3303560357c1adc06c106cf81b440dac069c041701058105e102f103ea197115ec85620f070bcb82e202ccc2d044ab858d4100547c62efa23d084f84b8b0400421c2624440b41310089c13aa09f098560b78922e25d6371e200ca5fa1ced132a338d06d846d9a36d91b6406da06db8371c1c6e0ddf038c0118115ee089f0dfba3c7839b239bd1b640db7036c06718825c1ca122942aa84be62baa19648a4702920a9a865921708170c0eaa03c883dfc1f6c07dc05dba39390e508db206db81b60338c842e0914a627122d04014248212453fde910208bc9123421705de432c231fc18fc0bcb432e231380b9c0c8f0ce5099f47210784422125ad82002124908d408d7243504421050091f921da84ac475e97de4c2e122a1b6c978b4bc304004249223d88fec47ec40b410014bd2124a080085de52e2898112ec486d146d3233e819fe0d5a06c302ba90ae88aab02ab02f2d1594205a4b74976e19648a47029201ec50f748a9a45d382dc80b2c66d61b6e23a946db19c69083836dc0e4c07284bcf04004249235691abc8cfa0340819f00d1c0d1b0245224592fd0486e0802997012e8088f809209fef465906d846dda36c80dbc0736072d25bc85550aea839b039692bd435690d5c9d29467d033fc0d8206d106cd1ce685bf20a082ef219f119f68682467d019f81a0c06b206b501b112dec77e9187e0658467f284dd3b908cff03131e3f924823f285bb841c9221c17790cb08d5a4357274a519f40cff036081b441b340638430f030fce79488f915fc36c80dbc0df3072d1cc48200a36d81bec072c041521310e62436dc1b6c0df60396020a920e464960802a578453702a690a58049c44598175812be845e51e5013a08e44100109248fff020302038101e088a044581118111c088f049703a180e8c0e96074d81d501d568eaf03ad0201809f095ca20e4911608a292b619648cc64ce2a29680a6c23ec093909ab04b7893404a988cee033c014e80a78176243ae21b450da4851e067d019f81a6e06b2034f027dc0b2c2479074fa6f6c4aa004624230a22d8116407484d22870b10ea286300867929b86e3a36c81cac1e8409c924eb1276a2da84a8c0e9f45bd875c851b092283c848b72075328ea40b2c1bdb0df00942d1b2e86cc46cd233e80cfc0cff0360834ac0d380d6603570948c4a4c90cf03a8a923813969be7025f01d21398897aa37d704e644e5a292c4c34177918740c3e05e5a2b1c3b72057243a8a15504a2e074852471be78659222d84a068461462d81b91198c86da02e5038cc0bb8858a160d06384637a30e81896250303a4230f82fea428e177c88b60230a371d0dc8a01306d901b680df80701072b039ec0c4209bf03a8a27ad13d485420268872a10be08641249124e2428f075c84f981d21491c1be751d2833e843fa8d97061f063884fb892280eb889f74809054a054b840191ce68e7646d9036dc1c54198c459502ef946e28c2a05fb8af3843309310338c86d846db236c81b6e0e4e06ef839d8200c914a0c3c2bfa16d424b64bb121d710da28da645bd82dc819f40cff074fa3a991ab40d862fb3075c467b827dc4958875c45bd83a7d155c0c3e254908b608c1075c428f0177916f60b72074fa3a994900a489061d031bd0b2c19c646dda1b781cb41072124a02f2d0d828cfa06ad02ba9155492460bbc8bff0edc890cc3a8c31380ac42c3e0a5022f94310196891d4049191d4900682ef2365d1b348cfa067f81b040d5c0bcb4563857482ef218e126448d97456391b686db836d9235c2dec45e018d11189904b8200a39d932a48db7043f021d893742eed465c2eea1b640e320b0904014439821ec415415d115d489164245220d80854205a092485de432c22f2d0c4c0600026b234bd0d308cfa067f81b440d54065c4290014842a0c165817748bab02eb08f7824e42e9c17748e4e4394236c81b6e0e730737832b9487e32be195ca439195f06210afd047046590bbe4659232680c9c8b3a1b6c197042170bbe46592321c0c8405f043260cc6865926719087406d846d9a36d931088db2036d036dc16e40dc70719039381c4e0e3706ef839d8482a049c48802175808b405dc5208217280b000cc6458d2315c56bc2e5808a005dc458522c5823041771172c049c4880211680b00163a310819c60829a10b9202267190b2c621242168db720ab04924360a361919f40cff03540347c23dc4b1e0c708c6f461fa06885990f778477a34b88628bbb864f0a2b916409bb85e5a1878867c1b112ffc8d06034111e88200a227d1f3431ec190c0786446d05019039211790988661a09a004d1458905a2448b265cc6b9c65b0659472a4a45431781bec0e5e2a150ddf0703012710a6c08b313d707364739236c80dbc06d803770376d007c8784803436ed28b617c24026044e08bd201308bd19c5429b049c834728e6119f4061e32db06481f65085b39bb05d6022d04ce520f208fa0248a10050b2c0bba496101ca510548dba020f0372c45f413f11c8c1bb91bbe8db206db837cc0e6c8e9a0b2c688639b004700939072c412f106a494b9be7829a089501534849048b6870e82002177912e604ba336320a011c7049082ef21a391a3e8cfa067f8365c1b0c73a20a62286a0a68289e1b641cda11f6118b3da7238a04fb9fb082f888d000b2c8e1a18fe168a46c6237e46db837d80e580e6f04fb8825c777c377c0e500e76088522ee90b88232e03b6218780ab005a046b925e406b9c1005177c8db606fb01c580e5805f04c82a309815e4856a060b020a9084426ea0802886611ad83b590882087a041526274777c8d3d32e08db64961236dc1bbe0e76088528cb8155c076c518192a6875da8d2d4692853e4639090f453d8489868ba34691a368cfa067f81a040d820d9a06af2088858f88ce1110e0ed642c881db132fc2329338d2332076b28cbd1b6e071611890eef82c881db113ee797613ee7f92460c32ca447c8a4e093888fa1055056a10550db648b6036dc269212720cb08fff02d622d5919bc2e9a0ad0056902f821570415415002ec486d149351c2d918a840185dd22e5897a410f0088020aa1b6e072c0737a2e48659239590e588db206db839381bbe0e76088522ee9172c05ca0885849c8bb123bbd0da28a3e067d035c80b4085a242e2031ec890c1880273417c10ab87d3a0cb08cb7075701dc8265c97b223dd04014c4e821d9174410010cf808164236025f8cf5c21f8415433e81a2e11e930390bbe516e07f8d195e8af24579a18240bf417c230aa2efa0800886704358816820021b1130c28d060433821acc32c2ef919648c9e064d817c10c82331a09248f5b076b03a7c497c1005177c89a60269080782f842ef9131604c6109105f0913808aed163e227e227b0eef07b981f901e640f8e115128a644550049c43772377d1b640db706e3837581b6c0491424821658ca0c11f817540490499ca37591b648a3a443a04f84047049246cba1b3119f4067e034703498a5a47ee8452886ec46db8165889ec41a0200c1660227a9d044a45246ad00e41bb81bd4049c423f02ea809208dd646d901c780e42059a02d92162414d4257e16641fe44a45274111b6e0db6037606505392a0dc74c8b114785df237d80e58198c50ed9be18595044f51b6e0db6037601c480e2c049142482899444b6896a080284720e6c020a909388430037722bb91b640b4b3813197e40630401500e81005177c882a42182207847d814d092cc14d80bac0a9a45dba7f946594130040b412490cb0865c436921b510cfc0d06034a01a44e7c432c909480a5b0a5a8bb786430cc6865928889094204a4052d812451bac86ec46ed2376d1b640db706dd01b781cac0e730394037dc1ce42229198d0b2f08c5222407ff8825c3f0417e817dc32be17562ede39902efa4264a1da10ff8878d44360fb245b587ce91092128809228dd64376236c81b6e0e730387220b85950817417768a9a4727236c81ce6882a1534a2000248a237910242bc915dc8bee157f0cb24828229ac1b6e819e1654819643c2048043f50658432e24a6cccbc32c909208dd64376236c81b6e071e039081c380e500a9a50f1a879843c88cb2465d033ac40328b6642e4859a8659219d0424a331a1ffe1f82137e27aa1ce69fe046d9023fc1bac12420bf8415209a2416208028bbe4659284b04262213810d1286ac436a21bc465d03268195c865642fb017c140960c0b054d233ac4386082a447f9eb286d9a1b713f7406da06dd01c881c7c5e52177ca0a450d7032b90cac85f6100685f08200a1cd91ce48db2036f01b601bb6415e177c864e10bb85f0872b21cb11cb48db206db81b781bac0ddf06dda00f8200a2ef91ffe0fab50bb08291430285e610c2a1cd91cdc87384739236c80db40dba036f01b600e220e2e06ed820a9092284904218011c016d60f964308a0d987ff82dac1f2c86113d99040145df285dc0be08e56472d236c80dbc0dd606dd904d8320a11d8200a2ef919648fff065d0855d0e6c8e6f439c239c91b640db706dd01b780db00e560387037dc1bb6082a454d2124110be0430033a033a816d60f965063817c1184e26ee427a0fff10a10124511be047005b583e5942988c27064d8cae85df232c90be08e5646d9038681cce0a9a4323019d032b432c90dd8a00646db819d089843ffc0c980cae430882dac7cb41289050c629c2ef4100510549fd042050b6b0f612109411f08de41430bbe464f032b90c0c28ae0b2c844a0db08dbb46d901b781be6073641fb0b972f270cc646430a0f8200a1b701bee082a44d389bb9067842cc19b48e7a473da1cf91b6406da06db81bb81bae80c640ba0a9a5032812450944110a46db837d80e58836a41f80a9a470d21c391b640db7072b20db836c236ed1b6406de06f98396904bc1005414288de046f8128808e004a01076a39591cb48db2036f0371c1bac0dbb41c120c8506b2327906f410050e6c8e6f4739236c81b6e06de036c037281bb6082a48c9845e883901005419c32ba1bec0e6f412f0af242bc22c9855fc2ef90be086411067842cc19b4a0740e7d0401439b239c91b6406de036c0376c826c830905241844195c8c17439b236c872dc1005177c8cb2433a082b50bcc205546db8372808bca0b002482216c105486d846d90399c0e6c70f61bb6a091436f0e728200a7d91400c1fff06db8124110548dca042d845e86592331940e839da09228dd646ed2376d1b640dba036f039581bee0e7205df241c83d360cae44dda18282f8432c90ce842b240ec04914376236dc0e1c0a9a479920878f1e063887ff83bbc1ee607e403f023e3840ca8b1f027c02ca9011c18e115fc92a20d990ab6105504624230a22c8a0e43ffc40e61f821b6e41420b2c72a61b94070003870117909d489e615350bea428121b190d02352a39f419624044331a18544bd619648dd64376241e51b640db70675839cccb5c1c391c3e8db7036f01bb00e54730e094204a431eb06ec0735039bc0922a0370cad06da1c370cb24387039d8cdec31f8df4410051c348e1b4387236c80db40db7036c01bb80e6806ec073781245092086565006020a911f4049c446f811c032341658e60c2df87e3c33dc7dd464a411be1272092284904ffc10508200a731120e4738239b83f2a130e052a141d0cc64e140e7386db81c381cec4f363c841f3a172e0b2a2215052a04c3850684c7082a8210198c86db836d8ca0c41c84ddc32c90e1c0728073b02a69222c2ede1b8e9c7d46d903958839412453fee12420c2432ba08e404710c8d085b047d012710940117a177c8dd646eda36c80dbc0e5607391f6185df21b611b768db2036f01cd81cb47d8611f67f4a080288ff3fa9065846592312c0cdc06760860065c86592124509208472046f0127112b4095b054d22edd0cd82e6a1664414a1cde1f6443088cae8200a39cd1cec873c46d9036dc0dbc0dd606db01bc4092284904415211f811bc127217ec17c208028736439c239c91b640dba036f01b601cac0df706ed820a939888420092304924527040f118fc0a1602980140111b624be0db08db646d9036dc1bac0ddf0248a124108e0047e09390400424923ffc118e046404650232c12560ebf076f01dc11dcc0eeb040382028124e04940f7883b593f341f99428f0eef85bd8eef8fcb24019165468860bbc9f5d0637a365d1b348cfa067f81a981aee06c106cf83468179685fc0fbf07e0c1db68b5745cd9dca8777a327c3ec88b3206db904b82ef232380c0206020fbba2ca83ee27bce1d769e540f3d02cc83ed80c9645ab23bbd17361f6448870bba86592336c1dde9f6446db839d8221493aa227b0bbe4396039bc0be08cae42fb065686d90e5682ef2196118961f4d45ff019b8179686c146c3233e819fe0d7206cb836983c9418e2159e20aa3e1a06384f9482ca80bbc86584f9982f2d0bf8062605ff819710da4867e035e016b01db68ba702b307c6417748e4e46d9038bc1c6c0af70b1906584361236190cfc0cff035e036980cb88cdf05ab9e7d82ef230fc0ed88b2e0f9102f2d3e361b060bbc85fc05ff87c641db685ac46bba33e81ae47b5a177c8ba702b302ee91c9c872846d9036dc1cac071602f821568577417790cb08cb246cba33e81aee06c1036882f2d2146062605ff81d890cb885ac05950331c1db6853405d382ee91c9c8db207398675d0ca2331a1db68ba73d5d05de4777a33dc3d960bcb4360a1b091b0c8cfa033f033fc1ae40d97035e036980c708c6f428f07b740b2c7b560cb08b72076da7b580cb8866e066f8b578f2486588825a36dc177c8df60396039bc3d36107202f823278657417f00a3c05de4f3c818e11b2e86cc46cd233e80cfc0cff06af81ad01aee0d7f036881a240d3806ae0f5422ffc17fc05ac076da2dc8f3e416d10920872146d90dd68cec82e9c267288ff023f0659024e42ef93d06076c42bd022680b301e970825a36dc1bec072c0737817c1177c9cc4483902fd8657c19611ffe0b72076da2b1c16ac9e4f05d321971161e88a60230a371d1b948db206db840bd1cac0df6025f1cc48f3fa2dc81db68ac73cf71e7b456383b6d174e772a155415ca0a3014320bbc865843100793418de8d9746cd233e819fe068a06af81ad01aee0d7f036881b581a34065c4f2783b6d16e41e510f2a0796d0c021db903b62166038761be032e50fff03392791c0ba49db902bd04c30587c29c814e670b61ffe676e0c421e4526770ac7064785ac86258313c3bb61d8a0cb88666033205a187ff82b1cced42c9c3b64225822f4336c32e41ee80eb80f8f3c7d0da60cb90fc63c751be017771cf518df05c6125f040042ef23ccc1f8e0fca0ef622efc155c1df40575215c9084c0c3e0efd02059082c082e0417878850da28cfa069b8365c0c70853c139d06584bb1018e11b2e86cc467d019f80d1c0d27069981ab01adc0d9f036b01a701b160bea431f01971092499df44e7226f914ee05380527818a4125e9d020339277ec24aa948842b081150192e8957450b9a4282d40b33833e233f919f40cff06cb862fc31c435690d5c8cfa067f81b441b3417620e83863882ef275d518741dda05e5a1b051b0c8cfa067f8365c1b4c17620637a312c0c40129b07a321658d00c10010bbc9dc645ff82b28158e1d2907d922e9c3b900816455782ba923d0078445b98165837c02eea0cf89d2d19fd06584edc81f513b74057446ad274a519f40626036881971198e741a3b2276d6187e0aaa02b927400e94c16603b468c4f0e8323d19198e05ca0df0022d83a0085dc4230a15500bac0dc74923a36c808a041ea080086584e94831bd0ae48d974557833e80cf80d8e0368847a0102c878443100211c10961d460cb90400429d05d890c6006d246d3274a40cfc0cff02b921a7819fc0554055502abc0fa8881642cc0211c0848084b027883d19384c9be00d2281728254e491e0bbc9d60433c05d890da28da6467d033fc1b2e0d86031b22f2d18960bff094d8740138d00f46455501f510b30685a080085de431c2365d0d988d9a467d019f819fe067c06af81b041acc06ae05e5a74c523d007844ea0015c915540aaf03ea220590b30084735710cdb031304cfd180e8b7306478fb2820022b6c1594056205638205915ec0fb2420b02bf80b2c1a210df002dcc32e41f5208009322495222b28935c33e819fe0d9706d31d2386ad21ab919f40cff0368836682ec431be0800861e0555818d90ae48b0e021302bf9082c205a08c48dc743722372d1b6406da06dd01bb81ce60de6071981ca4161685dc45dda1758169413cb093918a80bbd0c4f0e7b8f468825a45b424842e7c0ba02b2e0bbc865845ff818980ae497b50cb90c4e03141cf684ab892f82cb1c268e78065c82ef22ba92fb615d2179686260cb905de4368a369919f40cff06cb836188a5417585dbc2f2d0c4c31be0bbc86584314031380cb8906c179709bb42620217c415410c058dc2ef939a432ca0e6c9cd0228f040146db01bb009208491447d1065863b818f032b439bd1ce48db7036f01ca01bb60bba44ad8490832b232b90bec191a392c197220e4137a20b212461b6e39be177c8bda05ed83f1d0f048cf705bf0412d1b6e0db6037601241092299414e548371d1b968db206dd01bb80e52190609390b72064f8b6782501ba38659265482244718619648dc746e5a36c81b7406ee073983878337a1272080284614c7b126f82eb029bc26781772187e18e22914849042508650519648dcb4897236e80cd8469e19649a210df003319175605dc45cd239291c968db2036d01bb80dc840760db006ee2019040145df2371d1b948db206db81b601cac0df604dda1379131404c402f82269c4154272909cc84be044b0137924d2118a0da28da6467d033fc1ab40cfe08f405748cc282a692fcc8e1e422c036e8dee43939207e703e19648cc6453702a6938988e4f4394a1b681b740e1706e5814b9128c118a17768bba425202eb8e1e4172817768e4e4394a36c81b7406ee06e58118508c488b323eb06460cad1c3009390e73439e236c80dbc0dc7072701bc4824432c90a680c9b338508f7143706ee4297236c870b4679075dc100109248446044704f086d9037ccbdec1005177c8cb2445b011851b8e8dcb46d9036e80e020e2f071b039cc1c3c072908031c08831001399139484c0086b089a822881140297439390e528db206dd01bb81b9665221c9c2eee198c9c0545531bf786592331917560a6e062d86fdd0bb899d7454d213d937e80af745130129091dc2eac18b6163a14b6673608028bbe425e025e81e1688b60230a64904f5416182c94372832ae845008c50b8a199f0658469d81b440cb88629053304f084c505f08394a6f591b7408b206e5846186fb268ed1b6e045a06e50461872721ca51b640dba06e58118508c4845a283904bc087aa2df8799c1005177c9b79454d815440aa40e9b03b403c581eae0f8707c58103829aa07a44dca03e3d19ee151305bf03ddd291490524a75036dc1b9e06ec06fb039bc09208480047d81ef9373609bb430606e8411dc8b6b0a4f012883264118a08e0049c4377236c82c2e8e4e33750cb242880289815348656425083358b0bc33b80a78053e0bb123e3d0da28da645bf033e819fe148a4829235180d42046806db827e813fc85004376037d81cde04be063d81241136c8a260cad1a210d142401816d40b7e02df02dcc0b7818de427f0690435388cc70d94218301f8c0f7303f206ca90a74053c029f015000eb80f32077783e380f9c8fb24bb121b450da48da6436a233e80cfc0cff0683035180d28069e035e033f80d420d860348827e8367a84be04db246f0099404d20d4124f9d27e405f10230a4a6c114c13c60800849242ef227f913fe846e046d86c050b3c0c7f040b224bd0952129b05e5a1590114e05ac430104f187c703cc8d8e4100509bc89bb426904f9d27e41ae2441f01185268c845a04a318f382ef2196135f28c8e07b9869b80f9c8fb24d6d84a6c360e9b0903ea2164418de8d97467d01b040da268f6348a88fe24f9046249f3a371d282e8db2038209fb82002124908dc08db040b224bd114e047c12af0f730d3703ec90cb09ade0d7181f3935008cfa06a301d701dde1ad0429c029cc14cc065c46d324b3d19fe08db035090098d6d87ce8200a13791376883e20410a7203e726b4118fe0aae061f04d9432c4118927ce8dc7447f022c81b640dbf280d0bbe494d86a0119f40d970635a31bd1874059103ea21728356e84ca04db226ed17de1a8246058302826168db20382027ec282e1a4527cf05de432c26aa817968ac70603a363d0d90867e067f81b481a7c0daf354506584361236190cfc0cff034f036b81b4c04f1432e222980ce4846145cd931086592331914d60bab0d45a134827ce93f20d228118508b417e64a0e225181b640e4a072714a285df226d913768bef0d412194022c899c146db874185df23178d3941779177c8c5e036083638179690a302fe02b1c180e84ca04db226ed17de05f0430b239591b641cba19648c5e025f026d9237804de4265013480c1813e749f901185114c045a0a0e236c81bac0e4a072701cb80c2c85f10d2286931198e0cc64d1a229ac17560a260bf321771123c84a11735129b0d21233e81b2e0c6f43e7216443ea41005113c0450283b17800cb10df34d1da36c809304d0617968c8f0cb90df346fb236c81b6e06d8037703728c98432c9198c8a6b05d5819d933ae874046d901b681b8e0db306ef19308200a522920a48db708282205c083c4f9e1ce68e76439e236c81b6e06de06e3836d80de204614c97901c84ed822d8133e0534027b21c051b640dc70230a11081df4077a47799a018249219610a4427ea09248fff05d32253812ac15060a6867f2088413c54231223f8a08c22d8133e04f64380a1c091b6406da06e3836cc338c1186092484a624390fff04aba16b02e8c3ffc15f62e3a30ba26ba336886e448d5a1b68172c045032d3040042492231c08c8122214961506187c272e17748bbb45d5187985c705a182b105d285dd24310377432c91ce60e7f32ff18dd45d512c286e5a44b91b7405c8234f0836122d0b9719b50ba70bb904f2136d0a9a4cc823869207e10d108030cb24387039d832e22a6a1c14070a04fd8514834e18c58663229bc54d41884635c17205ddc45840938853608aa99108c870bba8ccd040184cf851488fa09de8ccf065883772377d0de08db206db836e81be60dfe039601bf809c066720cb0999b4310814a00c708d97467d034ec0da264d633122efa0c42665608c28462422c12fa8368a4a5c637c18e125bc272a0a540987029a02a690e1c8db706fb11b785df237d80e584c86130e643211644bea18b6331a08b020aa0a6c08b3054d26424230c196118ac5a960cec331a0ddc86f146d901b781c9c073c32e50a4f046b013910910869c433f068c8a6a0cb2852d0cc68200a21fc10ee20aa1b2e18e21cec13aa221504a415350de61295069c482f8638847f023784154100519648b730c6e820a911bc04914c7aa375920f28b9706d901750bc5437281bbe543215348a57198d053415350e73473b21cf11b640db7036f0371c1b6c06f13291067e1a8f04014230a118908b008b3283304904248a100508c28462442d81078415419611a3c8691433f034180d3c06d4032e218a4858414984ff4372d261c2eee0938840142cb0118508c488b2044d882a8200a1241092288fa207504d0137711011b8f089e0585248f82314100508c28dc746d901b601bd4082a447d095f885981918883c44f51b6e06ec02482256c12b40bba454d21ca90dbc387e237804de4c8389d6870f236e86e5c2fac2f84256c5dd42ef915dc8c0b15e706d846db236c81b6e0dd607270377c09229887177704ea44a52261c23b411382314124522da442a0802882a436c236cd311e98e046d901b680b7804fe06e381b9831ca989611dd0dd7070d824790a202a6a0db41bea311e85be05b9947e8659236d925848db702ea0377c1cec110a49d5049c88518c6b8200221b8c4ac38a90e2c8e2e46d9036dc1b740e56073981ca00e70616a11e405300a19062013950400433e02059132e047a30f90da62ec50f1a461581005177c8977025e03c6913748b7b06f9a37d91bee8db206db836e81ce60728088521ce0c42c2dbc573417790bfc133a187c46e20cf88cfe4341233e819fe0d0606cb836980d88176222950bbe46dda62110dbc0c270308839682f841280231421a840b41001102c8872433e233e8687c1b611b6c8db206db837581bbe110a4248a128824e42eed29722eea0db08db64961236c81b6e0736073b052e4885434fc0d4c04fc0a19049c42ea13aa84cb8816832c219f119fc8cfa067f81aa01b2e0d1f06d3047b82ec46126092485380299024bd11ac044c127f0682102d04fa0f411845080104b10360a5ff919f44b160cfc349a122c95981a6517fe30810bbe45bd82eed177494b943088309c2f8419102f841005177c8cb244bb812f012f60a0e428a23218bc0c150518d6852823c917c3198d067c099b881684cb025fc5e5c32782f84606524d46072173e2d5a080085de432c233f80d0c0d7a040b2159015ce8aae059f02cec1796898602d622668205e0c8f042ba1971114e53ea0800865847ff823d8120e0816455782b9d0b5205a042d1233285c741229122c88f32afb049242ef219610d1c06d1036b024bd23dc17620479814c809148d1a467f81aa81b340541429401971173e06290339231ad191e0c3e179705de460d9792824921b051b0c8cfa067f8345c1a3e5f7e23d0905b2fa906584360a361919f40cff06cb8369820d4121e219d05de432c230bc0c3031ba08d80aaf2b350a9a470d238791b640dba0a0e0372c231424bd23dc08f3091504aa16ad0be705ff8bcb82ef22ba90ae88aae05638bcb82ef2183818342f2e092486c146c321b1119f40cff06830345c1a3e06820497a47b823d008f3121f0c8619b504014bde820a920e4098b09bd040145df225dc097826da15541760457525d892430356a1ab48cfa0d1d12970d1d0bbe46592326c193c0cc642f8239d91b6e1cb2080287364737236c80db406d80707020a911cc5e46196486d846db236c81b6e0e7a073b12d1838405dc1193e14521b640706141d059a0b630ba7176f0c1e179704c80a130cfa033f01b440d9817620c710db71ced0e73198d0b7e05bd8efb873b033190e504bce0dd4070a02410a2a864d8cc6869d81b442062197208028bbe46592132017de0bf30415232ad19b40db6464d836dc1cec331a0dd0070802410a278200a2ef912ee097b0a0d0cb2424e212b8175c08be4663217282294196119de42920b220621055512a48200212490bbc865846592544c1eee84f805b78598116ee0b7203df25bac2e0c0a9a452f029a80a680a6b0a96a3ce9114c171843060183818340bcb4360a1b091b0c86c4467d019f819fe0d06068b834dc1a160694034f01b001a3e0da60341047b823d0171b449d024bd11e609574487a2e78173e046c032e22059198e10a9042ba331909940e7344dda36c86f9c12710ddc8db22d051640429f029d82de2049c4377237791b6406da06e381b980e0c0e7a071b8399808c488eb044b170582a116ce832c2317815348534053584bc91e74862e0663832180b18850942ec012f819b48c3a0970227390c5212bc1a6f0a560a4f02a6908c485340aa40f3a870d238791b640dba03770372c08c28462444b0407108a00f7a42c881884155416d90b20214f8a4f417790c1c0c1a05e5a1b051b0c8cfa067f81ac80d60058627250cb24525029580a540a570b4f059010a7c0a720b520331919b616ba0230a54b51b8e8bae06d9038d858d4267c27a41961114c045a024e254251bbc95ff026501b681e748e3705d581631189604f1469da1a7919f4067e06cb81b48243c31ae1ce6873c46d901b781b8e06f1203b05de4659218300c1c0c1a05e5a1b050d848d86467d019f819fe0d3706d501a781b4c16850663239cd1b640dc7070d05a0808c296161e750658466d84290b3fc19611b8e0df32a250658466d8326c0cb886200b34832ad0e6c8e6f439c236c81b6e0dba037701c201b940df7024e2118509bc84ac05030a2a863d81410199e84de42e202e280df48f7a436d14fe8829253a81b6e0dcf06fb0383c1cde161d42a1014d014d60f3a4b26a593d0c180cae428889bb8b20214f8b2444bc9190c161f4475a1720874432c92a90046242500251c2c3e8bbb464312f6832c2583d19de067802a0019710da28da6436a233e819fe0d06068b833f80d2211e8020021249122c848a42340585020a494ea06db8383c1cde161d42a10587d190c12f2449d11f7832b22878507c2a6914ac0a5708970118508b41146196508b30aff94ec824922dc80f7c88d60479892f8a8e854b5114c15ec429a057fc09389391470f253a91b740b6a05b90372c0f7c949e08c50cb24377237790de28db2036d01b781c3406e9038481cf015348a5706632326c2bda048204cf851685b914e18659231781e74956b024e21bb91bbc86f146d901b680dbc06e106e381b980e0c0e1a0719039381cbe06e90384838dc1ccc0740039e01189112c15a94525015080a540a570229233190c480cdb064d82eac160c867645dd2171018960b6a05b9012080a2c84ca0adba14c809600541496804f182492196129f4065c4310031ad1b2e8d9a467d033fc0cf8068e068d047a08f5c317815348a5e053584bc90c5c0cc706430163117360ba703df22db82aea04e12b2f0aea48e5891683408d1b82492196108a485ca08b0a2c1916ee0c3a047581425097c157b0ac2233e80d1c06d10497a1971149e498e1a2e0d3704e7229dc149e048a448b223d808d842ba086c043408f4242b90cf88a4f285f04b004798255d1a4e8694467d019f81a2e0cfb08f4048a82492196112740a560aa401189112c045007bd218840b220638485d8365d1b3691ee0497a33e80d020532035a0367c0da206d606ab015050a50065c4314852210ba005884339215840ac4325e19648dc743722372d1b6406da06dd039cc1c660e7b070f01ca415348a6b066322e5c190c0bbb4a780336916d40f7a461d01644155410bf08f412a4862f011851b8e8dcb46d9036e80ddc0e3603990387809388a56054d214d014d6062e16370a6a022d011851b8e8db206f5038d81ce614af44ad8b1a85bd94ef8230a1189137684de445302258a5341271116611860c2c26ee093886ee46ef236c80db40df3037481c24136c848205030a27862f038cc0e6051fe0d54496a092486d1436a233e81a0c06920348824bd23dc08d6127f0450160f10524577236dc38b413e8272211861c348e1e470fa36c81b7406de03770372c0e544122196486ee4378a36c80dbc0e1a072701cf015348bba452b81750663427dca69c45d05dd45284296688fb024e21bb90de28db2036f038680e6c073c080305281122e14c31f1f0a57227d14be054d24bc90a240c860cad0cb2452b82828198c8c9b0cad0cb24657a32b90cd40ce7198d093f125f140846d903758293e12421964846144afa372d175c0dba06632387814ae2a6a097c04ca0818840bc32e42e682ee4237c29148b7e1f1f0896022803de909f0062102c882aa80c708d9743662366919f4067e067f8357c1acc06ae057f215c90ac22bda0922916d20a50d974366233e80cfc0d5f06b302bd89c6c3ee8a3f413182f84189058341005146e09f703d523f1c1f9407ba0a1684d71275213e746db8225827e4142006ef81c380e500e760230a11680938941c444d8295808a0094706d9020a91bac0df30383036ed123c945a436f0e5a85df232c9200c0a9a42ee233ac0a1c0510066321419141e89bb4663812f8098c0c7b0306017c10bf8143a07c701f901e640f7307e301f391e8c87d444f782aa80c42137a26bb06584677814f014fe07e407b983f180fa8865c431081b45139c8cfa1a6f08fe045901185282207a92803091e446f81271245685d602a104744203640b60802841e046f84d18415410050db006ee04152226c24e423f8116404d20230a28ad268e371e1b8e8dca46d9036dc0ddc06ec048f2237ca03c22c8230c1bb8208048ae13540ad608650ddf037b0452c24e427dc09a4046146e3a36c81b7e07040384039ac086489fb0513a28ad15ac0a6b0ca5040146e3a37291b640db7036c01bb80dd8082a444d810789ca4100508c48dc743722372d1b6406da06dd01b600ddc0dea0739837981c3c072904152401827a4049c4535023ec914432c911bc13cb425202e5c15348a6b198d0cb244a52177114b644fa09900abb108d04014659211891b8e86e446e52372d1b6406da06db836e80db006ee0739837980dd80e1e04152401808e2091e447d8127114ac0a9a44a5229ac172e331a080284fa045b014d008c28dc746e52372d1b640db706dd01b600ddc0e7303760387810549006054d211c414ac091e447d849c857b0afe8459814d009388a5615350aaa15fd040145df2317814ae0a9a45350127108a0089b04a3820a919b486d84625236c8098c0beb06f984de8200a2ef90cb08cb2444d8295810548a9a436c236ed14d60db2036f033191be60e5a0663817c1237884be061f02fa91b148d8b467d019f80da206cc23cb062918d712dd0bbd040145df231781b6c06ec06fb0383c1cbc082a44c5811c409bc91bc04db224790c2c8a1f02fb05088310863885cb110a851d90f586d90708836c236d91b640db706e3901e8535023ec915c32c9251a930202e50cc685d38120020f21242265e1002080085de432c234ec0d820bcb48518186424d013c20bbc8658461781860635c36d925848db702eb0377c221485c90939072c0be1114e0c7104de48de030a82f8410051076082a436c236d91b640db70727039d8200c09f702ee22e580b0244021b9685dc46dd072985cb11ab82c308ab86e3838c81c9c04624230a1771113c12b8058b0b068200a39cd1cec8db206db8371c1b6c0462444f082a8200210a4109c40e6218a331a184c17c21754127217562eea19648a6a053581271198c86f1436f073c86d90e7382002177912e604ba07458202c244c91ee43150432468f4273918d6905f0d39129b05e5a31ad252e1b060e0c8e0e46d901b680ddc0e73070d841f491643368663447d0354412490da286d4467d034180d500691258f0a4f0a83092f42990541868b91e98200242fc40b41b611b6c8db206db839381cec41ce243019721ffe059605958f968200a114015fe12ac46db836d8105488b2021d02c6d08c292561c6d0ddf038e0127108b42c6e210817720bac17720b22061e05752453431c419f86b34164023e6914d15d504ee44ef218a8455c19610c5210a34863865c867d0d97867d01a388f7447b848b41001122c8489453982138278c29a8936c100522148db706db020a9113c046246e3a372d1b640dba073981ca4884436dc830c118508c4845a23eb040142280227824768a6a024e21bb91bbe8db206db8371c1b6c04614459082a86db082a824c0120491dc2abc40b433e868bc43a46e54213c4ef41779179690a3060309de8533018a418d68d9746cda33e80d02068e06ab047b82a0c12711534910f0ddd0db21b8f0fff06b9835f8171c1682196486ee4378a36c80dbc0e7a039e04018198c85ca19b5046246e3a1b911b6406da0377038cc09388b96161711170dc90a5f133d05280cb904014915a36c81b8e04624230a227808b408b2024e220a91bbe8db71b6d0cfa069b89ca88030a9a8377037a8093885d6022d095f8539812c023dc8d1e433f034580d3c08ab207306200cb90cfa0cf904a80a8308d6040b211e0497c33e8368c12490bbc86584617818600c320eae03b901e8118d68d9746cd233e819fe067c0347034ec1a3411e808f701229122c88d60497a12a0129e13c2102c88f30234892f82452245911ac11f0125f0b16160f045009390cfa1a77062a02c80c6f8369065c823c011b040b41249096204b0125f092f42588235848b4100108680436102d0c6b4314865c824e242bc663412490cb0868e0368824bd0cb884b105278299809148541468d233fc35542ef921848c57235d0bbe456b010c90c102c7a177c8bf223930d1b43408d5e82fd0cda84152217c27a4100518b60b1e433b210c00b602b5e0990098f0a5d0c4604c789d785df213790c0c26da0b8c24fe0d822f2e133e26da17968cfa0d830a660cb90400467f03468102c88f6091306090ced0cb2462f10c386e5a44b91b7405ca03948bbb8200a4649172c110a45dda36dc1c9e872946db01bb00db40dba06f30372c129488de0415221cc117c885b0921040148c4a21cc10f6082a46db245b01b6e0ddf0939117d083c82ee909208e4e4394a36c81b7406ee06e581271095822fa19649172024e21bb90de28db2036f039380e780bbb42e5113e82570256c117c849046e5236dc376432c90db08db646d9036dc1c9c0e760886910a85df230280c0819da196486ee4378a36c80dbc0e1a072701cf015348bbb45dd2172888b42578222a8a9a42e50387d177686de0e55057446cd233fc357417584afc2f2d0c3c18e219fe366a20b81272093886ee4378a36c80dbc0e4e039e02ee91756331a19648ddf038701ca01cec110a424e22ee912bc0bae054d219b0663436dc0e1c2a6a22442a6a19648dc746e5a36c81b7406ee073981ca409388cc645d70bba86db8dca85370cc68883a36dc88541005177c8551055303de9172c0bbb48650b07836d0e3386758cc6865922eb812bc0cc6454d239cd1b64386a1b6e1ca2177485ca05d70cc68394039d8200c2eee177c872c0737817c10cac8c0a195f0db20e030dca06ef84070230414250e0c8e0f46d9036dc0df80700027004ea8200a2ef912ee0e8f03b081e280f220ef344fb8110820a489b646db8df68200a2ef917768e4e4727a1ca11b6406da06db839580e400e6f0657a1959181405f042a882a9c2d341249093c093e199f0a5f028c0a1a821d010f841542aac57f4196120d410a40c71106a0cb910ab1c67067e034f09de86c3233fc6d3439cd1b64393a0cd2189217560c57163d0cc7198d05de432c219f1216e42820bbc865843472425519f40c2f030c103d82eb0b1e85df22fac0bf032be14cc277a14de257e0800900509251072195d06da1c9f06d81055040047ff81590085405d112af06780cb905de432c21860842c17790cb0867c467f21a0919f40cff06830365c1b4c06c4211505de432c21a391a3e8691467d033fc1a0c0d9706c301b5020d4065c433c041b018de8c4f179705d609391072136f0ba717750bba45dda1758172c127212ce096b09391072195f06ee09390dd64376236c81b6e0e730394040185dd42ef90c2806120be10492432c2125832e419e0187618e219de062918df04904248a23fc08e420aa171e0b2717770cfa1aef0dca081f0462833f06cc824e2371d1b641bba0d888d060d0504a217770c261377082a447f849082cb104b830f0bcb86db839d8200c412e08028db60376020a911fc12421b940ddf03940118908c28bba45dda12b8128e127219f41aca113e0a6a09390db20db10450203f0d970c6d0a4e051785418238882a84f784ee832c213e0205e0a4b032e21391137c8a66031484f18310014a04e741005177c8db606fb0383c0e5809b6426f218180be085f60284a11c409a420aa1b940ddf0230a116824e41005177c898b0263017c11cac872c472d236c81b6e06de06e38377c1b760461424e222bc415430f84e74297c14e409fa13fd100419651002102d0cf3067b0cc6867f233fc1a3e24be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18593 22688 == pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18593 22688 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 120, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b72 b77 b84 b91 b96 b103
