import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 18143619768329))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579283))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716168319113) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 65425170161715) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136616439954784637960077444)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 44535120437257) (leaf 57729259970569))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625501773)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 114912858267791) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 101553310987325458780586000))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 70926084186193))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833403)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4211055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 4571543)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4424125)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4587991) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))))) (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 46176444995) (.fork (leaf 46847615557) (leaf 46981849669)))))) (.fork (.fork (.fork (.fork (leaf 5800635) (leaf 5817021)) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bc986008f78414b60c5b0ea085e443c621cdb0f6d85e6c3cb6166705138d7825d931f9b042d85f6a4d930a5b18604eb262c621e3105688e7c2459314d10ea04f32618b61d409664c52542d0134c98eb98782a49932f610b6d4e3262e421db89464c2d7417ba28a10f7e876e25e930b25051182e8c18361e1b0eb9873cc16160c2b1aa4cebc43cc925498bcd8736a72931fff0435875ac3bda094c9f24c294c3a7608bb0bcd8556c16ce1d67160087b4c5893081d0e994d1263c621cdb056d85e6c10b61d3b062387724183a08f493c4c904415b53b898f1287e62571309c50ea94ce2618022a890bcd8736c3c6216310bc882b4429a21dc90ea085cec6d130a5b062d49a263ae6094b0f1c4aa263a7616bb0ee48267415a217a89a44c7a9410d23af10b8585dcc14160b4b0ea8896026e13159d04ae49c2639861d529d84c75cc2ae52b099d7882a2266131eb11184c5a042ee208c89684c75cc2e353509852482d7418a6084306218590c172e1cb70e6782e8c1836161b0eb9823cc2ae60b0b0ea58542c79e23af1054485a243d6208c9045487ca42f713bf18b40823c467e30ab1046448fc6151216890f588dbc4119125f18afa82dd273e308510ee44a7c63ae61d4a98f8c5dcc2cd521f18b118243410c52ef18f8d8754a6de317710ad885a0275e30a490634821a4119122f18f5885a2279e308010f30875842d0124f185d18e3c614461d529478c23cc29d530f185248314c1616171b04648754c18d21ec5059282a247ae31e650a858d5c611e6082a92b8c5d7464c2092315984c5c62eba1fd506308b9c618060a0c9b38c5d7414fa22709d38c742c39e61d2a9938cccc42c3522718f3e874ca78e3175d05f28c1c43a460a0d0f0182de260e30c010bae8294c117a35b10f698b2c4104a085505ec8f6c63a8217a104bc4d6c618020b23050682ecc3f420b2d041a4fac639b20979059c82f624d631ec30b8c852e25563175d0aec85ff439b13cb18af6820a259630a53040e824cc11e938b18fb582f7251630bdd0eb987daa41630b250ea94fcc610021f730a8585a0439e21c889598c280c1765333184798542a46631d7304e54f4c614a61f2315304d4c613861d329298c76542daa16b49498c7b6c76221e5b040e8b8c6144e1d5c9b18c300467a20c1d1ef08757414b6082705138316c3c76085b0f2d872ec3db61d290bd88750429c2083115e8c5684109133d186008874429c215e10ea08316c72a229d1852d85cec3b9121d192688f7042aba08490fe38289c2f361e5b0e9d87b6c3b9216a904184934614a633510ee4874ec1176179b0aad87f1c3ace3b518eae82074652133518ed4826a4106208490b6d8954614b61e3a9ca8c294c17360c5b0bcd8296c3f8e096715f08f78274a30a530e9d822ec2f36155b048387f1c3ace0be50eae85574103a38109fc8c2ea450220be5040e85c1c3aba155b0b1348e46296a3d918b0d823cc2a55359184ce85ea24b230bdd0fa18318a532327410ee44c6463b921d3b045d85e6c2ab61fc70eb38557465231e9d0f6948a4614a6173b0e838309c12ce3de10ee4855741752159d05f28dc462a661ed29388c741c17c93b1185298736c3db6179b0f2d874ec2cce0a270ee487b4c2b3a155c9088c296c2db53e11845287b4a5c2325e11b08c296c7bc12611860085d742c2a091505f7830743aba316105ba4904610b60c469c08c76cc3da5281185298567417521ed305f28599c2f3609069df0c296c184d2be18aae8207447c3159d0f694f786184e09671af0cb0043ab925e18bae8549c10ce08bd10f0c5e4c3bfa08529770c5e6c39f536e18b6d85cec56020a309570c30042eba1ee90bf38535c121e168f063b87be418222c410e6c8bd8614b61e7a9bb0c29242f921fc906194ad863c4a1d850e4248d8639c21de10ea04b5862e2a16749ab0c314c458238a106314a58645821d5298b0c8684188d21618bb982d2c3b712e618a758d98611e6089a9330c599c74c3179b0fe34a986146615c29930c7a7412460a0c9e30c274c3da52c6185ae8314c2ae62fa11f904a18616ba0c530585894845f431d7304218310c47013ba184ce828325743175d05de831f410a53da18592876e25b4322c117504d6862be225a18a5285ea2734308011a0082922634321c10fc94868610b608269f50c2e6c3a812ea185ae8314c45420c4314508ab043aa522a185ae8314c2f46086304218e28610e61d529450c2d7418a60c4312104fc8616ba0c530ab987dcc15e61d73047985bcc1836089b05758c8824a430b5d062982c2c3e16148b0eb9823cc2de60c1b0a758726c644322c10ea9821cc558208631210c208c17b93821852487ffc12de08c89010c26743b913fc18e4e855725f83155d0eae89f06133a0c1d0ee44af063cd21d690ee448f063a761dc89ee0c28ec3c76179b052d8599c184e31c19600855724383175d0ac185a0c117936c185248314c2e921d529560c21cc2e860c629160c7ecc144608629660c212418921df11c60c29c43a8128c18eb9829aa618316db19c0878c27e831773050d4bd063b921cdb13a0c5e6c3a753b4185ee8ad062d023341857585bcc15e53d41860085d7414b217fd0ea087f042bb131418b148757242831e8304ec4f9062f360a5b05cd878ec74831d410ef88212264831c8d1220489063e860bdc9e20c296c588309671600891062db6173b06138c1063c6216310aae875743b5209290ee44ee063ae614aa95c0c5e6c1735338184288dc0247030c1b0bd14f6062d8a15850f324d60618e21d4092c0c7de42b7139818629823e455021cc50ea9858e43bb2268185928288c3f712a818e61827143a7122818bae879ec13f617fb0a93873642bb217fd045e85ef45e031df90a824dc062db627018b9d8ec062c622b0185688772266030c010bae854643a3208bd0f138549c3a4e179b052d8556c39b6173b04ad858c454031dc90fa887502440308c30e9c4f00611f216389600c900414a53401940085a0248030a730f3987b4a50031f73047987c2c1191) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e90b8787b642ada3415853d879ec12f6179b052d8796c2cce0c271ef08319c4cc93be58ed687cd257cb0b5d0fbe85e6247cb08c31c584f796100216810bcc82dcc2ee6178a94f2c55cc3ee60af30eb9823cc2de60c1b044d82bac5d7225909172c5d7412b63a650aad8260c15061d27045e4c39618a61d5304e2879942f961d730fa58746c5b4a09f905788f8925acb17730ae54d59612c2168092b2c2f2473413965840085a0411c221658ab9875cc2fe52e658b14877226ccb1d5d1332ccb642ab93a6585cd8316c7952179b052d85e9c12ce32d91ef04e196100214f10fb885a047342157306348df124f4b15730fb9875cc11e61e0b0f858ac225b4b1f4b04e5827e4110939a58ee482a74663131a58f4c85a02434b0c530ab987dcc3ae608f30be58306c3e16089b1d788bae4638934a584e58a2943ae617ca9452c292418a615cb0ee585dcc11e6170b0f8d85d2c75e22eb90f3287b14138a08c90ea9825444d013125857985a02424b0af90e674f8962a2614849712c200411d61ceb057585dcc39e616f30ae58732c15e638249212cbb14100138258b40827e429e208849012c31a47f8b1f6b11428df163ae62aa893e2c5dcc15153bc58b448ece4189533c591428ab12478b175d0ab6875742aba32d91ce2c2a0c130608bc98e2c799417463ec584e28e3c25d8b15731bf485a024d8b16990ff482f72558b38451a648b112458b0b1d0be64f31610020b5d062987dcc17e61e6b0b4085d54116a08950b268313417ba161904168566455020a1305508754c12a2383894a2c200418a61fff0e78878242d021495045a87734648b094d0ea68774c3bd92c45854485a2411e22b389c22c292416ba0c53058585c6c3d3608c91d788bae411e21d2505448542c11e6082b0b0d87994138a1d53058e8288c15660ba31342c284c750b08c305ee4aa1616ba0b03153c48a1614921f6b0a75875cc11e61e0b0f8588812610b0aeb05ee4821679e233411efc4bc1618a61f6b0a75875cc11e60c1b044d88b044e1235609a82c2d7418a60843062187e8a620b15b10a4a8dce27c0b0be5048382c1c2f361e5b134c87b6c3c61220584648ebc411e20a889a02c52a42f9924058400872d4296a27f90a4a85d5456812ff984de853f417b927f985ae872d4296a089511fcc2d5417b93df985ae85c0c3a060bdc92fcc29243ed614eb0575875cc11e616f30f0587c2c15e608c91d788f3c411e20888967cc278c3a6534f98600883e43a8221c10a8c8576241f30c010bae87ba413d21cd893bcc2c544d721cb5175c88de65a121e2a9ebcc78ac5af31d7305854d5e648520b0a92bcc296c2a4d3979852982e6c18b6179b052d82d9c12ce2ea8933cc76342e593a798e4e8797254f31f0305ee4c9e63ae617730b8d8286c5d720c62923cc296c12cd38798b3387b4a50f30b6d0ab685dda40f31e9d04ae4fee612ce1ed306138e1a24f731d4b0b8d89a043aa533b9860085d743dd21de904824d6e614a61dc90ed48567410621ed3040e859425d730c530fd98e2824d73150d056182c54525132b984ec85e6c14f53cb98bcd8e2e25973179b052387fd24973270905d14e2e618a61cdb053d8d8e24173319105294fce63d6208f104644dce6396a3a710b444ece639e61d0a959cc73c42b6239a0919cc21a411e20aa90b4587a2c3ae617730f0582dcc79e20a88971cc75542d0136398b18878c413b215d90f2882a4449b13c398ee4873442c6134398bc1827624873082b1aa44e0e61492171b0e4d875cc2de61c8b0a458232475e21eb104144cf6610a20b7491eccb1042d6a0a5b0ac34d7662da2163092ecc241c160e17070bcd8796c2ab61d3b0f6d8589c60813ad9854e87b4a55b33b510aae4cb6614a608530fc9858cc69b31eb30f694936617d2149913408aa043aa520d985488214417de08f9056185434162a0c63060d8286c2c361d730bb9823cc16561cab0a95859d42e6a095505da499661892255116204a96618360a1b0eb985dcc16561cab05da8946270b3171b0e9c875cc129520598bc487ec43b922a8904ce8259462e23301114048e66180217a10f44827c439b21dc90e8c82f1471321d05050e85f8a6d3322190ea049a6618020b9b0e9d8ca663a821d910ee44f26629a21630964cc5cec137624999ac88772271330a530e9482574184a32909f8cc7c645e33085505104dc663da60c330f4e85bb412b93319850e87b4a46330a49062982d147801351992148318a4a330b150b3a4e4663b7a16eb0f75875cc2ee6171b050d893c24c3329a905ae4e86615860c62950cc30747bc1321986228ab8244330b9b062d85e6c14b61cdb13804e06614a63bc918b488066103a1ed29ff4cf70410912fe99af4820026fd3080105ae8314c3a961f6b05ee8a2842c8635e99c6485ee24bd30b5d06298210c18860ba290f4c20643ab13ee9862d8f2a414b6099d0b9d8f7843fda1dc89174c549c11793ce991c88318a59d315d915588760c117938e98600857043a820b9b062d85e6c14b61fc704b38b0043df2095d060e825d46dc135698f6d8257472d31e5b05134a5a6183a293098b4c30042cce09670bcd8296c39b60c5b0f188c9a62f221d409134c200411420b2112c04d1a63d0608bc9234c5a743b9138698f4e8557250d31dc90f69822ec2ab61d6697d4c5e6c2ccd37a9840082d7439d20ae90af38740469123af10b11885842e1539a99fa08552a5353222905ee82e8c48521f6a9754c74cc3da536a98f62879924d5308c90e928799255531e0b11784caa610022c610b404f2a617360c5b0bcd8296c3f8e096718e04c2a65a121d529054c5dcc16353f298fff87234291a1e9e9394c58c44a920a469594c5cec3c8e1dc90568820325a53202104ae4d4a6133a095c9294c54343e8629298e5a8f64418c521298bb9872aa7c53090d10f88f644396926298bea872b2745315b90edc8588c3aa1222986298288c51422e610ea9490a63ae60c1a9c14c75cc16163af09814cebc42d112029840085a2439121ea513e4c2c843f71) (ReplayFast.packedGroup 6 0x93f0b7b825cc16da2441052d8316c3c76084906248acd46a7a1cdb0f6d85e6c3cb61d3b05138e3543b912b3d8bf682b343da61eb30bc94b4f616da2ae09a9ec30a47759253d85248314c2e6a1e2b0eb982c2c14d6171b04648754c3de21e130616488f614a62ab51f088c672687b0a530e6d87b6c2f361e5b0e9d8599c160e2a0d0ee449f76180216311aaa88b2267bb179b0e6d8acd27bbb099d0a528d7764032095c92eec530c18c539dd932c8212414522b351f6ec294c3db63b110f2d854cc5c612add85298af346cda1ed30f4e825743c3a09c70ae385e6c10b61d3b056d8ec026ebb0b9b0e9d8a80276bb0c010bae8736c2db6179b052d82e6c3c4e1e7b04ec8576412321e19172ec22f414b21d40932ec78e42a720be905488576449921e30962ec200414921d390f1c854443bb1305d9d4e87f146d6a0a5b062d893d439b60adb1d8885e6c10b6166d0e9d8571c3b921e1d1b844c67641ea0be51f0282c1c11a21e5b19364ea766bb21cdb0bcd875ec39f60bd90b6882c8c3af1389d842d87e6a513b081d0eae87f1c144e179b0f2d874ec3db616310f188734473e13d1d840985e4a5a3b1cdb13a08e3b24a3b16670eb385e6c2ab61cdb0fe3822ec6081361d857885a124c3b378d0eab4e87610020a490e8882c442f713c1d8bcd829ec41f1341d8b68858c439b6179b05238599c11ce2c0119764dfb615e2148893f6c730c2a721e39060c8dd842b213ded8400876c4140a0b4d04608265253db0c5104288289243db1fc7051385e6c3cb61d3b0f6d8c2d255db1fc70eae4cbb614a61ed30f4e8229469db0b2312b88fb3271db0a53050e854cc41ea1dc89fb6c7a7416460c0c9bb6c53d43a19276d8b6d8dad410a21e3099b6c202418c1236d8f76830ca7adb0c530ea585c6c3aa60a23059285ee262db0919045e485b63aba155d0bf68ca426cdb0a271c368796c29a2326d8f6d858c244db1e7b18168296c15a216db0b184e1b63f8e0a270bcd8796c3db616310f1882b444d313bad8b148a4d43c6133ad8438877243a76179b105c87f1c581939ad9c8c8314a535b0b5d06298d2b417ba0b5504fe877ac17d61773047987c6c2e96159b1b964d2b618a608eb0a7585dcc11e60b4b04cd8226c6e5b1fb90ea98794415661631048e8d5a27a5b0b5d0bae87c8c3ed615eb05ee8a2843afa0b5504fe8526439b209d9043e822f42f061e270bcd85c9a685b0c010bc8821446d31282d93dc8314a605b0a7b0f3d85e6c14b60b9b0e9d85b6c42692bcd8b338259c3ace179b052d8556c39b60c5b045d858c47c6a2b009f66c5b4414a6274d0b188727439b61edb0bcd8796c148e166704738289c141a2c010f69855742c5a08a505d949d3614a616d10b188736c2f3615a70b338239c15262c010f69822947569214d852487ffc293a17290e5487992749b310d0b184a9363ffe0aa9041687c72789b1fff063a877b2689b3bc50eac49136401a0adb14988216c183a0851163a4be362a4216809bc6c2004149215310e9885222671b1cc50f3248e36118609389ec6c55743aba169d1cd24963610020b5d0b7e87c1417ba1f6b0475875cc2ee61e0b0bc585e642a420a889e46c77b42a992c8d8ee48d2362aba3a610e9d4e23614a6166704738add2411b3c550b4e8f2a25e1b1edb1d888796c2fda2e309586c7b042d11330d8e4e82572461b0a4905858272c6e2a08c89286c21e439b1390d84838a4365702310d91b083002421b0a530e838259c62ea0be49306c5dcc2a963b149506c7b4c294a0be49106ca644120d3c0d859482322581b17ed0eae4d03674a21dc90f928fe446da9300d9d6a85572401b29f506004ffd653e21db897fac5f2c3cc937f59afa8314a4feb0c531cfa82b0c138a0c63060d875cc6beb1d4b0b8d8d4d273eb0ac31b7a4a7d62c621e3104688c9a27deb171b177ac90a410c536f586318e6a43c713af58bde8541255eb1e0b05444cbd62eba1e7b0a938b3a259eb14d119344d3d616461ed2927ac30042c623555187ac23443a8120f58f928734417ca32d50b1849dd618a61e23125c4add617661ed299bac74ec1176179b0aad87f1c3ace29749cbac5dcc12152975956c8294a62eb08250f69485d6180217e10b70875026ceb1d73133ac730c74eb0c1b06314a9d612ce3275998c8f78244eb152905f24f1d668ea0be4963ac72ec3a513475943a8282248eb154b1fa08318a50eb0a530a948309475b21e5c97dac73442f5137b586008294c10da3c550ea085ec418922555051d8f704143a179b054e8e1e2436b1fd50b2c8bad63da20c609b5ac5b6c2e763c389d5ac7a7417652ab58b338259c3ace179b052d8556c39b60c5b045d8c2d6180216310f188234439a23298939ac212418922b358600858c43c6215a10ee0875026a6b1d53129ac288c7b4139358628878c2526b1edb1cb487572426b1dc91f1ac3004391a16310f18853443b221d40991ac300410920c4904f88d602686b08fd05ee490d610b209d89c1ac54944e1128358b18875e45dc21cda9feac5e443eea27890f1849f56180216310e6d85e6c173616bb0ea0827c42f5125d584098978273ab2291052d878ec109209a90f548db562aba0be51d6ac589c2ab61706996ac2c1c3cb61eda9e6ac5d742b6a28d505de822f271ab09a90aae4a3562eba16b505fe856d27eab0b9b062d85e6c14b60a3b0fe385cec18922e650eae4b5563cb21cd89aaac2e443c6125558624895447bc129558529874ec1676179b042d8241c3f8e160705f2855743b661ca49e2ac294c18b63ca9052d82a742e7609671ef08cc643b912f95840082d846ac9279584fc85212772b0a3b0f1d854ec2f360a5b0aad8789c2cce0c27053388f12632b1e650a928754a7d2b1e870ac38761c2f360a5b0f2d8789c2cce0c27063388f12692b1d4b04e58746c3b72148504428288c15e215129b8ac7dc4124a08849d8ac730c3c712b15860082e6c3a761d410ee482d044ac925158400855cc2d021e990a788b6927c2b089b175c4b8562e1e0b83060085d743dd2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d530f8d85dcc2cd6082d0e9b8727415aa34ab0aae87f1c2f361787052385ed42fe93fab8629823ac29d617730479859ac11361d53045987f347ce535ab85ae8530c126e0a8d175582f7479561f6a9755c2d743afa14fd1a55874dc105a0a6b1e55c75cc3f563c8a9a55c5d74393a0ad50aae87f1c184e179b052d8789c2b0e08bd0aca85ad266570b5d060d8586c3ae608f304e587dac2a160bdd1bd9873f459652e2b85ae890ac18c60c1b0eb9829ac3ed60bdd0a7e823f44795242b85ae8ad2c4b962dcb0f8d8226c2ee608f30b35853ac17ba14fd11e5c20b4111a2aca96e5c314c45961d5292e5c2d7418a617c3045982f7411d6088d0bb9859ac3f9a2acb8e9b8cb2e393a380a9165c530c126e0a8d1e4582d743f561d73053587dac17ba14fd04168cdd47fe61d3695a5c2d7418a608fd0b9982f743ed614eb0eb9823cc3f56089b1a594f92e16ba0c530bdb825cc61160bdd0fb5823ac29d61d730bb9823cc3c161fab060d8572c2cd6089b06318218c148a2e8b10c58a22c15860c53049b8d2cc18a608b30fe68a02a43171d571bd98b22a5d170c530fd6874dc79161d530b99822cc3f993c8b92598314a5917248b1c458882a49171d850f6b4e22e18a6288b8b998d2ca61171d7d052282d7474e60c63060d8286c2c361d730bb9823cc165616ab053582dac2e36080b0aa5854ac57e614fd047e820b43a6e320b8fd68b9ca44171c850f6b4f02e395a08491a05c231c4817179b051d4e02e691a3ff29405c74dc2e1a33751ff9c72747fd21df10af88ded43b912bf38bae8d5cc126e1db50ac887a3465e62441052d879ec2a4e0867045e8dbce2eba39bd10e0825f410a532f3862987ffc3f5a1d3705aa85f344b66149d0ea982bd43ca216310e6d85b6c2f360a5b15408789c3cf62d7385f48e6f26ae731730fd6874dc16aa367298b9cd9cc16aa3e738e9b8b9ce393a2b629b39c2c542e6926738ec28221274e70c530e618a6cc10c60c1b0eb9829ac16d6171b0f4d8754c4b663bb29fd9c94746cda29749bd9c5a943d4a261c9dd9c7ffc3dae15250b0982acc29ea089c9ad9c7ffc791925b385aa8284c105929b385ae8314c2f861cfd047e8754c3e3617730ae58f2cc150a1ed69e59c5a9459671e850f6b4d2ce3aa624b38be98574c2a9928b385998754a61671eef04ab8527c6e652f33844d8754a6e671e3f159949cce6cda1d5c9d99cc00c10c52b33840082d743c9e093f0e9f8a94c3eba089514a9872d42e6a1d2104618ad4c2d0217410fa0823046066171b0eb98252c18360c6305d2874e260670c53175c8318c18360a1b0eb985dcc1616168b0525858ac3b561d1b0f4d8552c3dd61dbd04718fb4e3aa62ed3852488e343a721dd90ed282a943d8a0a2304648d80c15663b531ca48a96412aa15510b8982aa43e0a282c9da9c57342b192b538ab987dcc46a71d7304798306c7c2a0c6292a9c7b4c3fc6353094a9c78ac2a561d73047985c6c2c362eb914818318a54a7080105ae8314c68460b43157182f743ed608eb0a75873ac15d61d730bb9823cc39e616f30bf98782c12961e2b060d8282c2f160b4b0ae5859ac3e16164b044d8732c15e62eb904318e44c296a17351e788be54162a14950afb87d842abe1e8d0e618588412421d530599822cc2e6638190616821b439bd391384008ff8c396a2405058a8525439be155f0b40858842942170d18b48d9b452ea086d0afb87abc75e21d8505444ff8e10020c531e788be543a421f610e6185d0411821d531114852cc1846173305a8877642f321eaf0b1c8e6042b4a27949571c200416ba2d630a7e87d5416aa28830e6f8727446c616810a4a872d479e215f704368ad8e391a366d0aae48d8e2ae62c830fb94b58e18a632630aaf8a98c296a1e2b1441875cc2f86171b0ea98274c62052a6398518d18a64c714c3058a85cd4740628829a31c7a347346082318818273c13a6081d1b3685b447406095d0b1887454133a1cdb1a248d68e2f36085111e04e68e10020c5314418218c2e6a0c1b0a4a875cc2ae615eb0b8d8f3c42d0215f70e61858842a423f830ea94c28e100209a5175c8528c3e36089b144185dcc11e6173505a587dcc3a2a0b150a4a8557c2d021e8d0b10878842a421fb904e78d0746cda342d040e8d4a468913423840082d744586087304d2821945d72171b0f8d8226c3ae617730479878ac183615cb0fb9853ac2f460bdd0a7e823f439fa3a030a5a852542d0209210b4287aba4587080105ae8314c18c60c1b050d8586c3ae617730479855cc16561f6b0af585c6c3956152b05ee8aa0c79e215f719c185cd4162a14950aaf85a043d1a16210a908c5a47f061d5304e98c40c13fa366d14ba821b43d5e09130e6f4fe0e166617c31c0c827f410da0a130e6f4ce0e100216350faa8555416aa168105da8737c2e8216750e468af346cda086d14ba8557a550708011e748a4a43eaa2cc89641c75cc11e60c1b044d89c0a51071e2b0a95875cc11e6171b0b0d89c0e5d7208629d81c20043e8617150bd185cd439ea1d210b3a85d042d01290391f282d72620708231c018273a7c07244112a8821226c070b1d0b8e8735274070b5d0629853f42f86173511bc8754a68071fc306118a00a70071c8d1a0e4a00e4ffa1d529801c2d74396a2ff90a5a4bff617ba17c30ea949ff616ba171b044d875cc11e60c1b0a75896426bfb099d0f2e497f617ba17c304314a7f616ba0c53061187f0c3aa62ac105ee49bf615320bdc9d7ec27643c3217a10ea048bf662fa1dc90e9d822ec2f36155b0fe38759c3aba377d0aae4bdf659721fc69bbecacf414a5277d8bae8e9f414a52b7d8bd38c9f45321237d8bae8294c10a617930efe82d8c3d66169298bec300418b61e3b04248312413e238c09d3ec758c16c61792993ec219c14ce0a5b0aad8309c2a76155d04d48212260fb0c0111488296c3bb61e3b0f3d8549c18921d710fe08e6f27b7b17930fc985ef4102525bd92ee8754a737b21c10aec4a6f662820c4898dec296c10cd21bd8bae854f43a7a) (ReplayFast.packedGroup 6 0xc49042485e4c6d0e1d4104f8877243f622cf784388204a69ef1c8d10de493de646e26370fff89bec76ee0adf17bbc25cc3bbd377784248d02c11593b778fff8f5dc131e09730f274f5de16ba0c53165b8fedc12e62c010b338259c3ace179b052d8556c14760c5b045d8312410923f7b0e6f87abc4f76091318cb4c1de646a1fb10ee44fede3ffe0c3f052987ffc2ce60c730f698599c12ce1d670bcd8296c2ab60a3b062d822ec189208491fbd82d7c43ae091304574cade180239bd10e08ebf2596f0b5d062987ffc6eae0b5d0629825cc58021d6d062e8255c2f3e2357040082d7411fa0afd19a38a20c2e6a1681058a8588462d2155e971bc7c3414b6276c931bc7ffc107e09730e9f4c8de16ba175d06298294c3ffe3ad70b9e8534c107e2ed71cb389f5c6faf277d0e9f49f5e2f4e0a670bcd8556c17361d3b0a9d8312410923f7b0a6f8244c2d5d21d785ae88d5c18a52ed78eb682db461660b9e9d6bc7ffc432e2597146b8779c131e1d6d05b68dccc2e1d28d785ae8314c3ffe26fb16cb8dd5e2b2e0c3f0bb687a7c52ae235785ee8f7ec3ed627bb0eb9899d43aa5295784008300416ba175d0fff875f411fa0afd19a38a20c2e6a1681058a8588418be1f0d1a16878c439b616db0bcd8296c17361e270f3d87504117a0b191cde4b65e3ada0b6d13334965e3ffe0adf05b68777a632f39870ea94865e14a61fff124b853b439da168f056f87974184e0a5b04338961c3bbd2497860085d7418a61fff19b3827a4131e0841060789eec3c9e1d5304e98a45c1092093b0f2d825ec41f1291785ae8294c73ce170f1df382f7442761f6b04e6875cc1836086305e1883e414f6179b05ed8599c11ce0a090f6987aa413520bb29df3c2d7411fa0afd144185cd455c21e8d058a8223a73cf0c351e738eb9c12261c8f0af887724783a1d3a9d73c84ec79f6088f05468b85279cf14c91bb3884ec139a3cfb05048223c3fb60c1d05468d8426ecf0913199d8723a76cf1ed31e0e8599a66cf1fff1ee3830fc16ba0c5311338e59e17ba1f6b0eb98306c18c608630b998c99a4ccf30b30bcf4e99e143a088d1ef04c99e4e120c529133c30042eba0c530529875f461661eaf0b098244c3aa6179f0e6f8274c614e15f10ef88b89c5b760c490f69828ec2c761e3b054e85e6c10b60a5b05cd874ec3c4e0b5b0613875043b9208bd0f2e82c642f2a092905104c29e1802175d0529821241476093b0bcd8796c173608c70f138599c12f608bd0f698760c678e15d91f13c2c643a812e2786008294c2be21df11fe38b6ec3a821ed305cd8316c153a179b052d87f1c2e762bc69fe3c30043f8217b114e88cbd2778f1fc1197a4af1e5cca1e5c99e3c2a742baa1cac9ee3c314c7e0e27bb0ea98274c670e3e871b638a51a7d8f0a5b062d8acd26d8f2c4715638d21c10912ac7860085e8413e21dc90b14828a47e8e0a5b0f3d8549c418f21c104ec4fd1e14a61d0706138259c17ca38110f2e4cd1e10020b5d047e82bf4510617350a60852d2528f1fff1d23875f412262ffb1a038861c16bd3a479cc382d72548f1cdb1dae85e6c3c4e21c09623c30042eba3cbb0fc985e4c2f7a168310e08bfec3c4e1d410bcd85a9c6d0d33878e9d85cec2f360a5b0bd38961e5d0e2bea9cc3c2f746cea1f6a98c3c3124430f3f7b04244fa1e690e0c489743c5a0c3f2536878538831c410253a87860087724141217b10bed8e2743a813487851d854ec2f36155b0f138299c63413f079efd875f457d60a5b0b6d85cec3a0e1dc706138bfec680e0c490424830043ffe36070ea08881c115d360786008981e2b4209f10ee4830a43fa122079ebd85ec43d1a22909a03c5d741476153b0bcd8556c3c4e0a671ef54bfee2eba0b9b04ad85e6c2ab617a70e938f7aa7bf70b5d062982f743ed608eb0eb985dcc18360b1b043185ccc3a2526fb85ae82bcc46c616f3047e8c21279f70b5d062989eec12261d5305ee8530c6a321f6a9fbdc30043be22aba9bbdc314c14a60bc30b9982ecc78c21d529ebdc294c18920849053885ec43b921ea904d482f943cba367b8a99878724cf70b5d0b8d8226c3ae608f3060d853ac686a0862923dc5d741736095b0bcd8556c2f4e1d271ce287e4a4f771e130b09884ea5777098d16204ceee10ce2beb054187e4a5b770c010b338259c3ace179b052d8556c14760c5b045d8312410922abb8ea0857c42f621dc89e5dc30042f4e0c67053385e6c3cb6155b05cd8789c12f6153b0ea08e6f43f820c48999dc294c131a2659128e8f80c6a7a1ed30af882a745919213b85ae8314c17ba37db0fb585ccc5de92a3b8400878944f9208849e1dc5bc4124a2da49a1dc29242d8a3d810a7185c14124a080505d8823226fb70b5d05ee8544c415208ea99edc2e6c18b6179b052d828ec2e760c490424821c42be21dc89f6dc200414921fff0a98874c41662173105a487d5c2e6e08b7055b856dc3c021e490aa48f92c2c6e2b5b19ad829142f6d2b5b8ab685eda66b72d5b16008223457992d5b85ae8abac10c60c1b0b0d875cc11e609cb053582dac3ed61d1b0a8582f743afa251b102d8755c6f66248b11054a16e131a305b852d8910240b7088d1ecd8ab2c16ba0c53041687f343dfa1cb316594f66e3ffe17b711728fa547d36149d12f587f343a6d3e9b934d820b461361d36934dc795411aa1d3706008fa54772a16b50424831241042289b8ef887502613717b71f4a8ee5456360849059682e0c13692b1b95f58ee5414b60c491ef0858a44521251b85ae8304c15fa16fd1b0d8223478362aca9b0dc755c6f66267304c68a06c16263c1b8be685edc123a2beb1df08557250370a53059985edc57d60a5b04b38f7846632229095f5c5d742a4e08671ef5c22f43f2617bd0bc9497ae2eba0ad50e4e85ad4136a155d0fde87f1c117a3aeb8bcd8789a55d70b5d062982f0c5c56336b047e85ccc17ba1f6b0a75875cc11e61fab060d8226c69660c6295b5c7b543a81336b99958318c6b56088d05ae8314c7f560bdd0ebe85f0c29fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88d1e4755f06dd825bc12ee082f92f78316d10fe856f063a0e6f41052d85ec43c760c48b1e0c314c3aa622291f7a57706cb827f410bd8831247d9e6cc0b2e0c294c3ffe1ed3236085ec418921e3b052d8309c487e0c3ebf60c7de4299d5ec185ec855e2dd83166716dd85e6c3be266c1851d821228d830a533a608212414761e3b0bcd8296c2cce0c270f69890fcd9831fff061f533063afa2240ba60c30043ffe1df10ea082e6c2f360a3b0fe3831242c523a79061f5030618b22140bfa0c294c13665740b7a0c3004120e3e410e8355d0618020a5326a08212414761e3b0bcd8296c173608c70e838750417ca1db313145350618021fff0ef887504173633db0bcd9790414761fc70a96831242c521e5d061f5790618020a533cc085e6c14760907042482f943be21db327c087502e4830c010bae8294c4a7e353f1b9f9ca049d025d8135c082d4c11261f930bc985ef4117a2bf705fe82f943b664f810ea0877c478154f818fcd8596c67b6085b0f2d8531c168e2678b5c0c5d747a7e41810fc985e4c2f7a2e87045e57606180217a7053385e6c2ab60b9b0a9d8e902f3030c0105cd8551c118e1d410ec6877c4295941818bae8524c6cde7001045e53a063c4e15270e9385e6c14b6155b051d85cec12b63186b940c30042eba1fff05af88bfc7a7e7c010bee96c042f4e1fa706338299c2f36085b0f2d8556c173608870ec3854ec3a820c49042487e8410e21ead0f4f82a0c69dd5b018bae87ffc627e393f0f5687a7c15061f930ffe8280c2c0649010b1d824ec10b61e5b04438761c69dd49018600821245bbe15a121008bf3c5ebe0a7b0abd8796c2f36155b0be385e1c148e0b870fce826d4161a17b50b065080665721e26be00c5d743ffe60013800822f4124e085b0ed385a4c3d5a1f9305c187a7ae00316e311af85e4ac0030c010bae87ffc2f4e1fa706338d9bc2f36085b0f2d8d01c5ff61e270bb38761c10921d41045e8d9c43f4216e30e9987ab4177a1eb50f4f48bfe1802175d052987ffc16a6327f0bd38219c18ce0a670bcd8296c3cb6155b05cd8789c3a0e097b0a9d8750417ca08490bd087e84136615b30f5687a7c48de08bd04c18276264ff28bf060085d7414a61fff1e5f8312410921fb1043887ab43d3e31bf04c187e4c10a609b30f3e82f945bbe1d070fd08296c2b0e1eb498dfc5d7414a608bd0f1385e6c120e16a705f28204c136617929e5fc294c3c763407052d826cc4e2128bf8fff87c4c3f260a830f5687a7a6e7f1629111749cfe53ca0b5c9d9fc30043a823cbb13cf48cfe3d5a0a6e9e9fce0fc547d2d3f9c2f8b73a6a7f17b11117494fe391a265e9c9fc7b8c17c62a3e989fc87842eb9213f85cd8256c2f36155b053d85e9c7b3d2a3f85298febc3da608710b338902c1891243f850e8e9e2707f0a530fd8831241476163b0bcd8216c3df6166705fd877e43da63ddf84f1874125bbf0c010ea08bb24141139df85248314c1616162b053585c6c3d3608c90ea982494163a0ab306168308c29a934df862985cd44a7a1e2b1441822cc61513f5f8fea8bad25ebf0c010b2d825ec3a820a5904ec4cd7e1852232e91afcd9bc57421d331cbc82d9c2ece179b042d874ec2b4e163b1f37831224cbf3f0f05f28f23c189216291ef08296c68bf1e7b0a938b3ba70bf2d9f142fc2f9460bf09070e8385e6c14b61e271e7749e7e1736095b0bcd8556c14f63d9f8e938bf3a5b3f0c01111785ec43f6216290438830a4493e1e270e9385e6c2ab61cdb051d8256c6a3d3c9f8529876cc2b660a0c924fc294c68de0b5317b78e07c723d3f1f860085e9c10ce0a670bcd8296c2ab60b9b0b6d854ec6a3f1d4115e887f42723f21c10fc985e9c18ce0a670bcd8796c2ab60b9b05ed874ec12f6153b04248fdec5c1e09d89c0fc30042eba14930ffe8f7bc3a820b9b0fcd85e6c10b60a3b0bed8ea3a7bdf3cef052d82dec2df61e071377821241276153b0f2d8556c405d26ef860085684551e1fd905ec48bbe51de0c529e77c79ec59df086717e74d3be136a1eb505868595251df1f7311b1823cc18462f3297b7c5d74117a16e310578d9bc57421d331cbc82d9c2ece179b042d874ec2b4e163b1f37c21247ef616929b37c30042f4e0a670bcd8556c173615a70a9d8a8ba68df35af1fd7491be15061f93048185e9c2f360b269fd7c5d7414a61ed31e978599c12ce17dd0bcd8296c2d4e25d49ad7c30042eba0a5304d9882bc2fba3d0f052d85b6c3fa238af0424856843a820b9b0bcd85a9c2f4e3d1c9c57c54ec479e155b0533482be18022beb1a038bfec14b608490ea085b6c465f15a10fe84f4be18020a530f698599c3cce09670bcd8216c14b60a3b0ed38316c57d62a2f84248a26c2d25222f86248f0be1476093b0a9d85e6c3cb6155b0f13880be12f60a6717e7c5d74438236f30fc9827642c0608bc91e7c294c136631a096e7cdd3c18921e3b052d8741c17ca164f1b674fb3e391a3c8e9767ceccc18c536cf8fff85edc2dde153f061f8227c791e1e0d047c822344ccd38cf8631859d442520a1a9067c76543a813f4f8528858743a51374f8fff8c53c187d3b4f8bae8294c2d6a09b51dc787ef42caa0bd90bec822944aa5314f8e468d4f2429f16db0a7d8741c3fa208b9063c82f92549f1dbd0502827ac39e61eca9627cd00c18a5344f8529874ec1176179b0aad87f1c3ace155d0eae87a746e213b8f8bae85ad4136a1fbd045e8c9842bfa2a8e92c7c760c68d1398f8529828ec138e1fc70bd3831243cba330f0bc94ea3e141208489547c30042f4215790e524f23e14a60a3b0f1d8f7042f360a5b0ed98599c64e93f0f8e8385c1c14b6155b0f1d8589c5379330f8b1982b343c393d0f8f1d8269c10ce0c49167b85e4a521f0a530e838259c54193e0f8a7188db25c1f0c010bd0828224c1f15ed06194e83e14a61fff0609831144cf624f705698d3dc2fbd380f8424828ec2f361d3b0aa38231c3b921d8d0b4e822b257ef0c0104838541c3a0e179b042d8296c17361d3b0f53878ec10ce) (ReplayFast.packedGroup 6 0x6f71040e879d43da61ff50491820d2a1e30c1d0428825743eea15f505185bdc612ba0c1d0ee48db8415a247718f3a83032f6e33a652db8cc434d6e33c411a2f52dc6c6e2310d0e468e992c6e3345f052d8c902fae30801052487c042a220b1105cb8315c292e0ac30a9c8252c2a961d730bb987dac14363df90631579c614921f6b0a75875cc11e617cb0f858ebc44d515a7186318218c29862c4eb938c26342bdd52718bbe82f72c4e328f11542509c614a6305f05f2830943da6166721e88259ac8e326610eae511c615d622852c38c5bccd0e30af31e78521c618021f9124d8541c63ec609e30bfb876c418095fb185599dec469921e9abbd8c200414920ab304cd8566c3b361773047985bcc16e6170b04658772c131608c90fb882aa42d0a1f092f6885c8413f209b10b40526c6429e1fd10f0c8c3d2c3630c530611822cc16a20aa8b758c216418b25410bb58c7534ad6316891cba821aa8d631f7105445eac654ea0a52ad58c294c4bb2251d0f6982874184a1d5d05f287f1c144e179b0f2d8281c3db635d90e525e2c616161f0b0eb9823cc3f161f730a759e8c28163353d132c5fcc63bb609fb0bfd938c43bf20be304b8824128e630a530ee4875c41176155b0eb387b4c3dc617ed0b665f4c698621dc8ae98c7c8c3cf61f271a1c5d4c62e7616fb0ee487c9439a21d78ac98c5e9c14ce179b0aad82e6c3a76153b18c35f8c6dd822c00af18ca91c17221fd0a718c27ec2ff62f00ab18ca91c3fa16631908687c943b917a3185ae918442ab226fd04008556443d27b10a118c2c2cd3a21d730fa18e9d298630a530e9d822ec2f36155b0bd38759cd5421792a418cc1dc189170318f098737aa063099d05688ffa47b8209f1062483004391a155d1e548289c3a821e5b0ee087b6c106173d184fc97b42a7a31d3b0b9d90f462f360a5b053d85e9c8ba14dd194aa87722eba31c8d15e65574662fa08710ee4517462a4e2fcebce8c8b0448523d6cb4e8c2d7416161f0b0eb9823cc183614eb12fe57b462a4a1c84b768c5e6c2f4d4ed18e42896344ce556d1a36887be47db546d18a5e97144391a4ad0b568c738c3a994ad1b1a89334414b61e7b0a938219c3df22fcf0bdb533462e760c2704b38f7842aba16ed27c8824dc3e860a9504a687eac64f2086abfa8c30042eba0c5b0f3d8561c2a4e08bd146a87a0c136a1dd50f018750418421ed8b1a8c300414c265510b1b8204413c21d41117285edacaa36e5110ba8316c79520a5b0b9d8259c7bc24f91044a824dc91222528b728c755ccca27a512b28c2194dd216651844487e9439117a518f058542c3a161d730479873cc3ed6161b0e958bb3ab8a31e0d2c28858442c6e150d049b8cdd4b722310cac28d01442c6e6f91052d8561ce52217b6a028c5434126e1ef91fd95be463df22bbaa7c8de24414a57791b2d097382af231dc904f8875028f231dd50ea05ee46cd226d90adc8c316c72a20a5b150c87722a7230c530fff820b42f9a1f330a4e5b646772a3e9539488312410920a5b0b9d8309c7bc2155d0b14826a43b91619184ea85754117a17950ea05ba462cca2eb90b8d8d3244c396691ad48830028d23155d060e891a2b5231ee10ff08750295230a5b3948c549c10ce4910b148c294c3c4e15270bcd8296c3f8e173b04b38f7842aba7891860e8207447c21dc8a448cbae42f6e171b0b22875cc3f56094d0ea685bb43ec62e10ab88c730c2a716711845e85e5456d57b118e4c85a02b6230c530aa982e5c396e25e91abc8ebc286230c0111729744615c24510b688c20042ae616810ad885fa46899451185f087502f2231d730f059a44645e22c44a488c5d74cc2233bb0429826d42b6a0a030f3e822f29c231db10eb98782c291166119ce285d728c2308010b30855842d016a11840082bac7f8a16f30b308558462497c11845e85b8c3da56c118be782cbc3b6237ecaa08cf89c117964118bae854643a322f5f045e5a04656fa2291052d8316c3c760c49117e96f84efc23235183e5df86689e1dc8abf0da584a7c21e0d39b088a42b7c30be51cea8883297c31dc919ee874eaa7c317b70b77854fc2c9e089f337096b84fdc21dc90e9d85cec2f360a5b0e6d828ec18b60c4904248723456697ee18af885a7410923fe9051d85e6cf1c166e1a590823e44ccd7ae184fe82f72b5c333db3170878ec14b61c8d114858b8659820c00a170c24842a421684ae70c7a3445223e03132c8a4c47d8d64e18bb9877cc154178e18e9d85aec3b92175d0af885a741092380f051d85e6c2a8e08c70ad3876343e5a0a030b7a8d68439256b6184c68aeece6c326591f018296c18b61e3b159a8e77439b639d514c8555862eba1e7b0a938cbd48182316cb4b0c223445220a5b062d878ec290e15870a9382e9c18920849233097184b74146618600829c462fa1d410ee487e843a7616b50bcd8733455d95c6186008cb2c66ea1dc904d487aa413e239d50aae875043f8e08270ee0820844a62179b042d8f3542d6a0a93062385dd459621ef51c4656e8618023bc7060085d743a821fa13e1050e863e4a099d05f2879746cf60a52bad0c5cbc3c4a1f4eb2d0c5324954145a18514854a43c5261a0b4d0c5d74177a167d0aec5468618321680b0d0c31242c761e3b042d8296c39760c27143a874a2cd430a530a948309469b21e5cb550c278c3da54aa1852999c841452152906128312414761e3b049d854ec2f360a5b0f2d8556c3c4e16670613825ec14ce7f210f69502862d1a1e30bf90d3c843ffe2fcf061f53c863d3a1e5cbb90c8cc42d0957219ede85d72ce432d3f392095f04d98253212590c737ce6431ead0bcf54c86ca4216290624828ec3c76179b052d8599c3a0e5120b290c22347e1e1d5d05f287f1c2f36166730905448617ca612186009df04189208490bd887ec42c52087116ef87e842b42175d2610822347bc20a5b0a438561cf84309b50b5a87ef42ca94c2185468f7843aba0a5b0fe38209c290e15870a938269c2f36085b0ebd873ec140e0a470bb38ed3aef83)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc112e4c85eda99b340d92d0c5d366bb520c63060d875cc16560b152c2c82ed4100217352cac8e33a81b308012c4c829945d7247a90b8d87c6c1136149b1e78875cc2ee608f30e79878ac29560c1b0f55853ac1156495905da82b0c162a16750b9a965662e8269598e909d86292b3080105ae8ec0c17ba15550fe185cd42f461f15043a9d8643c425088a32cc2d7412aa0b5505da9ee2417b972598bcd8296c3cb60b9b0f1d87b6c4e696c598b369adc298b31c8d132c8d4f45e1a163105688ceb2b0b3080105ae8314c11f20ac32ed4969c42e6a0c1b050d874842aaa1d730bb99d8644ffa0b0b0b458292c2c561dab0fb58746c3d36154b0fa085d0411820bdd15408fb4a8b330a530a69874fc12e60b6d13be85e9c3f4e0867053385e6c10b60a5b0aad82e6c3a7615db0ae38741c184e153b1ebd831247e3e30770614875c2b933097305b6917c460be53d1109f93fa4f2d178998fd68d17ab133080105ae8314cdc320b15047c82b0cbb520c630b9a8306c14361d210eb985dccec320b0b0b458292c2c560b2b0ed587dac3a36171b0f4d8552c3e82174104608aa04719e1d5305da855545da60bdca88cc5bb42b1a094ca08cc9ca43fe97e1986009bac42eb96e199e78823e48f517619840087d8442ca1680a30cc7864172208b8ad0cc23e4b1d16a198f369bc2294332fa90e6d5c8665802756904b3588667dd2310ca10cc2e6c3f360c5b0bcd8216c14b61cdb0b2385cec3f0e0a310bda87e447eda6630a80cc309cffe16019858a925a439697fe9852985d143e8a0be4a7f4c294c29da1ced04cb85a3c183e1edf0aef879743f8e0c270bcd8296c1736310d1a2f5b7a6151256e90b445d7a61802084906248f5ecdbe179e98fe8967a64222345eb4f4c2d7418a61ce30a7182f743aa61fc32f74c547414260ab2a774c57dc182261a8ab74c2004149216b104d888c22b5d30c111e1787e2295d345f1109f94f448ad162e9a27482a2285d30893054e85cb2b9d30c5b123c949a299d308010524873c477e164e999f885a0289d308012b3482922b1d3080105ae91ea4d6d22eb90b8d8226c3ae608f30f15853ac396a14b50b8a87c5417ba1f550b405ada6bb524c68a5b4c294c2e8a1f450b3787bbc17ca1c9d0fd68723460197569852d9d744cad30c5b1886515a660be7969852d8771c184e4668a4b4c200414921e2b0e95875cc39e6157305858742c151256698b448c414661146698600885d4cf5265a104248f5ecaf21526985cd8256c2f36155b0bd38749c87514c69858a872d2e8d317a70e939b4a2c8d35869117785d0c56a558699e789bea2d0d31e2b0a958a20c3ae608f30fb585c6c2c3629fcb7d4c2004396a14b50e4a8b8e2cf530b6d1e1751ea656a614c3062987dcc4e7e2363047985f0c5e6543a98b368870487e15da985ae8314c3c56152b1441875cc11e61f6b0b8d8586c18c61f430a618bff2c35365a12bf0506a62aaa3b40bf54c5e6c2ab60a7b0e938e6f2ed530c01062d879ec2a4e1d410f0c8e6f2d5530a5b062d879ec2a4e1d4110e0890d2f9530c013a948229417ca1fc50ee487344133a17a90fe8978c42e723db0b854c200414921fff058085c043e0209110a8887444162217110fa482b9c3bce16170e8b87a5c2b2e1797052b8580411f26928b694c8704a7e14d2986289fa22ea530a530f6988434104a1f25243887722d25309590fb494124ff9217b3043982694174a2eb904ab85c6c3e360a450eb985dcc129614ab05a587be4391a79090f8b889b4e0521e310b1885b4429a21fe71a168e874292e14a316b0888a2e0531cdb0bcd8789c5ae61638bfe4db924fc9216ad33e487c5c2ada0956b3e4d79249e1230b30fd682a5ceba21c8d11368d9b4be920c1b050d8586c3ae61773047987dac3b16154b0e55854acb59266c916b08525c811209391eb682fa43fce39bd12bc89db2cd931539049c873142c315ac985ae82d0c11860bdd05aa8c98c2e6a14970e8a953243fce40891eb65532614a616d135a4858c416460adb0f698216c103a0c4704ae827d43ae95f4986318218c16860bc335a487f9c11862f05145056d26548e3934b5a4c5d742da216310e6d82b6c548e179b042d875ec39f61e270bb382b0c17b214970ebc855e412ca0c59111e822f42dc62c48bf24d2924bc930a4504ab5b92639f21fe720448f5b4f3a21d7331e08306c11860c62a524c7be49e1209570f7c98dc284931ee50af28b0042cce09670bcd8296c3d0e32f50446961262eba7f510ec1855f42b695049853096e248093310d05cd8316c2f360a5b0fe385cec12ce2c013ff85ee263e861674adc4c5ab48b122eb904ab85c6c1136156d0fd6875cc11e61f17054b878ac29d627f8a2c4c255c12e61ef92f448255c2ada1f17044a8230c52517e898b68828c2bd130957052282d742ada1fad0f8b82a5cba127b0905a18218c391a310d04ad8556c3a4e21c12c4482f743ed61d730f15872d4162a7088ac44c2d7429fa32633844d07c4292d50898fe18555415e9408984e295c4439862474b784d574418914f09bae88b002ee131d7304a5854e2ce131d730b8d8bae2f6130b5d060d8586c3ae608f30fb5854ac17ba0b550a5a5742616ba0c631e748306c16aa28b0b284c296c18b67608bc84c55b4b21343111f4a92a444881710986008259c556a0a5b05f082b8479916e098eae938269f22155cbb04c300429c215e10ea051826296a1cb50b4482a243d8214a10b405482614920b5d062982f742f861cfd0aac87e2c10961d73047985c6c10561d5304a2855143cc9500986318218c118628a0bff8c7234bfe3155d0f4e82674efe37ab10ee455fc6393a155d0fe38309c2f360a5b0b338219ca7e31f9326f88214a87e31f932cf88214abbe30ac3053a5b7c610e25790a6f8c5d7414a608930a499f0428be30c5b10ba8d17ab3e3175d05298578c3dc608bd0f8987b4a83e30a5318868738417361f9b062d8e9942f36085b052d87eb439b608470fe382a1c2c8e173b04b3943c43b9236e104ce82b4412ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42e59d789a442f9cb161b3ed25739614a6173b06138af0429da1ced052e513962da22834bc72d3d9443da200d35328fb72e1cb0bf50b2885f042d6940e5860085d742b6a619104da53d96401a244d1a9e8a4c2cecb0b83182d9ad92f6cb08510bc88a802d6cb0c01062d879ec2b0e09d904da856d410c220ceb6b2c58c417421d40bab2c294c82ca14ed0e769c594ff4a165d0f7298992e2cb1de50b729899414b94165b73285b94d0ca2bc0b732d59942eb94e658bb48311410915665a1329f19414b61e830ec188ba2d4cb0c1d0eae52996184e096716008a5d2c4cb530506135099612ce5864be32df494924a2c010b338259c2f360a5b0f438549cac495865960096092d0cb1d3b2d9285ceae0cb0a53048785a3c149e3b66bfd2c294c29da1ced0b4787b7c2bbe085f0f2e82a343f8e0c270bcd8296c17361e270ac39b892fb4b0c6320d28314adb4b0b9b062d85e6c14b61fc722d2c5cec5f8179a593e085572b34b0a470b2385e6c10b61fc70f338a5d2834b62a513845fa9653fa2362af52c296c2b0e0b83055a5da963aba0c1d15be59a9639f60afb0bcd8216c3f8e0b3b0f339b822a54b1fc70aae58a9616ba0863063185f0c75096ca585ae9629417ba0b7d0ed887e8c64e21688ac52c7dac29d60aeb0eb9823cc2de61e0b0f8582bccdbd16f258afb875b42f3d77258f7295c962bca2c010b338259cb64b179b052d87a1c860973258b9d8309c8d221d5ca192c561ce5217d25854698a44b04a4925052d8561cac49652585f6991c4875179258529859cc18e61ed2a492c316c79520a5b0b9d8259c9f223de0af12c211490616e258bae9f4144b1e5625860085d742b6a09b50aca87654944b4791045e5c89618b63ca9052d826742e7679051d3387722984b0c5b1e548296c3d3a099d24825e096bb8a1deeac12c5cec184e096727048f782a04b47c5053099f1475e20b0b0eb9878ac2c223be504f759f1618221d76a3e2c7be4fb8a3af10585875cc29565df10b7690f16391a2732bee2d87143aed5dc58f7c96712db8b0c530a55872ac3ae617730b8d8286c52c159c5b162875dc182261c505b68227ac38b0c01044f917c4cf52305f29e88296c10920c490b6d8771c184e3d7b13038ecfae58b098d20589ad82c58b770504f79cd145d72089f0b8d87c6c39361d730bb985bcc3c5614ab0b358522c3b5a0a490b9a87cd42a061ea30530859d414ea1fc90b7682324391a366d23229edc2e68b0a490ed68227c948a0a61188687cd417360c5b0f15824ac2f360a5b0eb985dcc3f8e173b0585829ac3956086b3342977e4119216ed0e469ffc48c8b095d0fd682474ad0a17eea522dea14e48b1c8d1b36889b4b88a320b0bf7571168b0a0a49062982b0c18c61fa30a8182764293253850ea985c6c3e361c9b0eb985dcc2de614ab0fd5859ac29165df1334285bb41192095d0478824742f995385862985ccc296608b305e6825ac2a5e16f30ec282f2c6c39458585248314c18360a1b0eb985dcc16160a6b0b8d821ac3aa666850464823c445895685847885f32cd0b1eb104f682532f50b0a49062998dc43f5a17ef368287bb429561cab0555875cc2ee608f30585829ac3f96092b063587cd43c9a094d05e985c2412121eb10f3285f34395208c8bb82c2634f212089eb382d7444180147058b448fce415115b0584469c414fa0a59052982c296cc60b15872182d612465e97d05ba8283002ba0b1f13045e5b41629861eed053a5d41613c208110ea0594163ae617eaa282c2b0c3f4579059fdc8294ab20b0c271c349f812920b173b3bf85c41618b63ca9052d87a74fc0b7ab11148578162ed222e53dc8538163f8e0c270bcd8296c3a761e3b350c5681614b66a058b9d94062940b46110aac9b0143ab162058e9f89df450b60866ae02c2634b2116c05840082a242d1208a10b6085a02880b35fd0ee45e01610020b5d2bfc87f94102a09af0e5a878ac3ae6171b175c823e415863ce8abfcd6fe4141e7bf8a3fcc8cc43c157bf9847c89de2b7f31fff30fc822dc12de5a18a9fcc316c621a76a8a1fcdb1642cda6218aefcc2c54bbe16df99d848306a9bf376093afcc2e6c18b6179b052d87f1c2e767ff0b4fcc7bb411c60c32b8fcc2e9470b22eb8b0fcc292418a609593d1c87914128a15450ea282d143c2e15d705eb8783c2b5e1e6f05b7853bc3a921e530fb487be411f25cb90b77825cc148a4bb918868778417360c5b0b2d8256cb9d2179b052d8796c2ab61f070fe385cec16f61f8704b3857ec168e1d27058a831542f6a1d8d10e0872d43e7e1ebf0f15857fc3ae61eff059582dac39fe1f7f05bf853d414a61fff05da85274391a7ff1045f852fc12fe167f063f87efcb7720b3f0adf876fc177e17bf0b9f821fc2bf20a7f0f3f855fc3afe177f0e5f823fc29fe0aff0b7f827fc2d7e1dff0f4e8217417fe1ed3055f85ffc13c61f8d04df56ee62fb2563905ec52ee6c9724c690f15854ac3a561d730479873cc2ae6161b0e858e86410ca1665054499ae42a9e08010e4685b44620a16310b4085b6c39e20a5b3c4c829bacd7308010f15874ac3ae61cf30ab98752c3a160a8911348c4142d015cb9853085bbc12e60a45225c992e6b9320976a25ccf3c43cc21d610ab982dcc15e61d730bb985bcc12961e2b060d8282c169615cb040d82c6c15d63a190432994e474521499058a85cd451921f430e46889b439b20be90f1c594e6162a0b5d0b9a978e417ba3de50fa185e8c3c4609550a899d8e2bc730b551905829ba9c73247916005d8e6290a1e2eab1cc72342da24218a31cd73a462197a3984008292499b209310a98874c42e6216e70fab8775c106e1737055b856dca5b216092b2887da43df208f905ae9b944bb520a611f6d87d74297a1f430b8a89ff418c61735060d8286c3ae61773059587dac3956086b0bdb8314c14a61f2304b982914ada21fad0e9b82534d5a246590b7687bb415ae0a910fec8754c391a75d10f1882ccc15b61ed3042d85f14294e17670ee18b3e2a5b31d570bb4831143df2) (ReplayFast.packedGroup 6 0xba3044a8a2829a5b080105248e6842d0208a910d25e4b6b91a16d10518924b610a215751694544b62d1275cd0a858233c11e61fd90b0d9723417b20b430b6882e8c14620bc304289d4c2e45b0c010bae87ba413d215e90ef48293c391e1fad213299a9414b61e7b0bfd8751c398e0ad90ec696f3417ee71550b688289c12f21e5b04b287b6c681a0851051856f36eb9a1cb10ed8913343fee169d054e82c1467721e9305e29f4c2eb9b080105ae85a243c16090b0a858742c3ae617730479873cc2ae61dab0fb5821ac2c361d2b0b4085634f99a0bdd14508566417463c8b141682c8412a230f0be66c2004112a08b53b5887c84394208e314165133639621db10ffb82c143d2608ad060782dc43c4a25151a6482a22de9b0c010bae8294c3d4a1da50434831a475e239a1058585c2c3e16088b0a45875cc2ee608f30e7985bcc3fe61e0b0ac58252c3c561fab0ab582a6c169615cb0b3585dac133614cb05d5853ac3c961c9b0ac8944d4811a1cb10ed887824a02a09f92cc687ba413d21de90527824f4391e1ff70fd687274e2aa426519ba966943f8e0a5b0bcd879ec2ff616870ea38731c2cce08e7056c8cee4160a1d8d04b285f14178a1e93045687b4c711a1dc90b548d6c417860c0f05fb87a645475598d86008750417360c5b04ad85e6c14b6155b0e6d87c1c108e1fc70bd385cec3a4e428d2e4682d0c2a721d390eec9b2342c31428d8a6f87eb44ef95c8d90e0907c2d91b0b5d0629852f411860a5517a4874e48bea1d530ade87724186616ed1a945023610021fff1f98999442b1a089d1c3285284114208b50a5a82254ca1a1dd90607830043a820b9b04ad85e6c2ab617a70e9391432ca1b28a110145143618a657110a9c8754c6b661ca3055987d8c1826179305c987eb429be21c0bb06c2004140215b10a4a95034b41b0c691d7882c2c3e161d7304798782c3c561fab0ab587dcc175654f4aa06c5a24620a7a750f058242c2a161d0b0486875cc2ee608f30e798302c16160a4b0ea5858ac3b561f6b0ff585c6c13e6154b0435875ac2a36161b0e9582d44116a41b505ae957d616aa71f505ee517d610a20c1d19ec828c42bea095cb8fac292418a60a1913ba8230c13820ba30b489c6d2edeb08010b40943d439e208691d7882c2c2e161f0b0eb985dcc11e61e2b0b3585dac7e625135280a553d618a61fff0ad885254391229450ac68c912e1eb0895045a543d610020a4938ba85a2415121eb12aba9b4442d0239a10eb982bcc11521f8b0be58306c2de61e650eac82bac147209c50ff49482417455575840082924114217710aac823245af21f8ab8bac200416ba1e0b0e85875cc39e615730fb58312c2d021d59136285562f4eb08010500856c4292a31050b448f8a43c16090b0a858742c3ae617730479873cc18160a4b0ea5858ac3b561f6b0b8d8552c10d61d6b0a8d8586c3a5667b5045a55ed610660b4cb3dac292416ba0c530fff956d439aa158d20da853f43a9a094d0ea882e8c2ba616490ef6556d616ba0b55156282f743d8a1691050c88802e36b08b30a5988ce4119141b5852482d7418a61cd50ac687d7429fa1efd0ea682534174615d31e2682b8c3f920c191cc050ad618020b5d0bae82d042b6214950ea085a2411a21d0b0e79874ac116a0b5505ee852f4117a16591faf8748c16f21f25040455cd639c62a4eb39ac316c3cf67b358a9396cd6737a21c13f0c82762e66b0c1d040e877243da61f2512b88d6c455114d358b6d87b6c14b61e5b0f638289c7f6608ed04e694464661951358486875542969413585ae8314c10860c430b2182e3c147e08dd0a6e823e498695a35852985b44393a095d060e820743b921ed30f928d3b2d86b49251886530d699aa17b304d282e942cca1e3f28ea82914621a0b9b388285e6c3f5a1cdb0baf9a754e7aa15b10b448242c2ee6154b2deac20042a721cc10f1c5cf56100216810e7882a243c16090b0eb985dcc484a154b0e6785b4414620a910a9c5a7562ae64ed50fb95c756b7ca17a2a8eac89b4f9aa1cdb0bcd82e6c3c4e46d4a76ac75cc11e61e0b0f8590b928dab0a4510e08e6f413b2265d0a4c9f86412963ff50e675f3563c621631366ac534468594cd584008292417465b11060d8586c3ae608f30ab982c2c2a1623f0b06addd542a1a601930fc8599418ca5b10bbaac297c111e095f28aa9ed561802155f04b99a9543a76173b0bcd8296c3eb61cdb053d8316c2a4e310d0f188f8d44fba165105e082914737971558fd68ff02a2ab08010524859945d72171b044d8726c3ae608f30b798782c3ee6148b11f85a9561802155f39ca87a04168208f90ef082914c8aa16310f1887644560164558e6d85b6c2f360a5b05cd8789c3cf6345f10e08d3e4737a1fad04ec87f3c3f3e7e190ed8873148c2a75a11f988d5c43cc9739586008557c952a0a5b062d879ec2a4e1d4118868f26439b6179b0bc38291c394e17b50a689465618021f23052288704737a09d93f0c8296410c24119040687a742e455a95852987eb47b194a958a6d85b6c3a0e0c270fec823e4a12a2c410f18858c43f5a16510fcf82f248c2a4471156285b443e9d509585228c43412b6155b0e9388704f6e21fad0fcf918547f8a14f5258a859446dc14b1584008292417922c4515628782c2a161f4f0eb9823cc2da20c0b0585820ac146208c90494878a412ba0be5048e8589446721e650b9782d442e421cc51e1d518561002086906348ebc41616170b0f85875cc2ee608f30a7a8782c3c561fab0ab5859ac2ed61f7314a2999442b621681280ac5d54a7220c4d045a5ff9614a614ed0e7685a3c3bbe310d04b982e6c74c2095cadf2c306c2c361d730479855cc1616150b31745f7963da614a536f2cdb8415a21e750bd4878b43fe945e5a67482a22f3cb71e51886567963f6a150d3854987e2e3cb4e39062d5479612ba099d0ee482144146238990afa8233467b156e58b0887ebacdcb16110b8751b961802175d04f48c862d5cb08bb19ba8556c3ace2c00b172c7c3418bd))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d73047982c2c2a1642e4b221c294c3f6a57fd04b990e0c29da1ced04cb87cdc2d1e0c1f0f6f8577c2d3e095d0ab687f1c184e179b052d82e6c3c4e1587338299844ac494383860099a0c2c821e410f8882244139208570f2b8225c93061ef905185260e39b616db0f6d85e6c14b61e5b0f138599c10ce0a27052288f12cd074b030fd78567c173e170f0f1b857bc3df267030fd682a7c2b625155243e82914de06310d05cd85e6c39b61fc73f819fa242ba2679cb041c295414fa1f74bf81d75f42e9d5f038b0182e4ade070c012ebe85d3cd552276cb381d0994924a0a5b18868291468bd4b038bae8294c2ada48033281874f42da61eb70f7c85844148a6764b281c3004cc0609410b6482edc3df21611052282e0c68be3e950ada8296c2db63de104ba90282cc070a53210185d143e8a090f057787be4adca620385228a17a84074c030b08829143df26204a601d2494c52244032c015900e3d521dc8a201d9b94148a2e14ac01d9c14cc227c64a401c30042eba16150f0a828dc175e1d1f0f8f97a9484c977fd842889842affb15570a4f8777c127e1eef0fdb874fc3df2477d28aa8314c14a61fff0ad8921f42f3e1e4f38848584482ca17ad0e6f9abf4cca21e0b0a85875cc11e6171b0ad58586cb5fa1ed304e98754c6eda62a4ad7ec229495f96afd857887aba95fb0c010bae858444eda0a5b062d8549c3a82200d04688216439b60adb0bcd8216c3af61cfb047d825e416f20bd90a919558418a208bd0fb287b0c12320ab8a3bec793c2b625155243e85e7c139e161120b285eb439be5d7d8629939f42d122ac50f058242c2a161ec50b48875cc2ee608f30b8d82a2c105608290f32857b441614e7d85ae8314c3ffe1ea506348ebc4708a170b0a458a1843ae617730b79826ac1836099b0e4d874342c460ba304618730c17ba5ee90ea9521f63ed614eb0eb9823cc3c161f0b181457ef6186a51550f7c9f2f42eca09730539879cc80ba1eef25dec300414a6149f32de87c44112215c9042b8795c14624a190f69596f6127e1ddf0fdb966f618020a530f27874fcc63a1ed30b338799c12ce1d670bcd8216c14b6155b0e6d87aec18b608bb0ea0853442d420a31042889262f97b175d05299b4f42a7a1d3d04a18550c15a616d3042b87adca17a605d0b2f542f63f6a15b10a4a9b7b4b41a0acf0b4485b443a161cf30e95822d43caa080d05238591c2f36085b0e6d87e6c621a7cd4b69ec3004a87a1e410f8882244392209c90ae48795c14621cdb056d87b6c2f36085b0f2d8291c2cce088706238289cb47a6a3d0aab568f6c0ba1c96b51ec7ed414a629750b369b7b4102e3f6d0f69820743eea599d05ba550f6cfba57dd0fda96832f07b0b9b062d85e6c14b61cdb0a5d8211c3f8e173b04b394792dfbb0bed2fce53f76c52221c13db855f76c0ba5a0cb3eed9a74d1ba6bdd302e854dad7bb0b5d0fda87edc2b62149518829e9d42d121cd70f058242c2a161d0b0b68875cc2ee608f30e798302c16160a4b0ea5858ac3b561f6b0ff585c6c13e6154b0435875ac2a36161b0e9582d44116a54dd051887b6c3cb60a2738aa957d4166d54dd85ae82a44138241b5050c88fe2d1bb0c01052998d7429da1ced057685a3c183e095d0fe38289c2f361e5b05cd8291c3db61d410a68858c413421ff4b1aec294cb0ba1f4504628243c175e0aef3c2e87ed4913a0c010ad89e9d42d121d4f0f0585b443ae61f6b232e875041736179b048382914ffd1465d86009117439b61edb0bcd8796c1736175b05ed873ec3c4e0a2704bc9c5543d4242b50b375117639c21630bc2ed817418dd585dbfce98174111e095f05f79ed52c0bb150d3c0250176b3ca155ebfcec7ed4ec195f9d8b3687574d33a43c4bbcec757466ea79a4b3cec294c17360c5b0bcd8296c39b6173b05bd8259c14624d29042882f643b92753104ce82c8c6bb9459d84bc8314417b1599d8b6182952d33b290d0fe3526763aba3bc90fe38289c2f361e5b0e9d87b6c9d3b16310f1887d4473e1669d840082434f4a268691586872d2953b0c010fe39f2742f3616a11f505f2763f8e0a270bcd8796c3a761edb0518821443b921f2515445a276b46a08eca44ec5e342b621495188285a242a1a1e0b0485875cc2ee6149f0f778557c3c9e1d3f0ed5821acaa3a4d353e6a58c7614a609730539879cc3c9e1d3f15e687b4aaa3b4aed0f27874fcf3ca491cac8ec259cd23b0a5b32b4524769bda09cf36f695bb439be481d3ae6876c439c2310d0b1782e6c3f360c5b249287e142f36085b052d8727471d21cdb042387f1c3d7616472836825748bea081d36f282594521d481d8529821a418d239a10b108727471d2310d05cd87e6c18b64925283685e6c10b60a5b0a6487f1c3d76164704b382574103a7de4b6f6d6834f4e94dedab768737c14a6310d05cd8316c2f360a5b0e6d87f1c16f6096726948cc3417b20c1d040e8d3d4ea6156ed84e68c434173649250bcd85b1c11d94aed84008300416ba175d04b982564148a1de10e709d834de9a45ad34ea8ff142d021cf10baa82a243c16150b0e859e9443ae608f30e79824342be60c0b0585829ac16d6082b0b0d874ac116a1d15044a82f74bb5a67ad0594941b4621a1ee904f4857a4149e0bf70b68989b43b921d3b059d9ab942f36085b053d82bec15b2157904bc8764c17860b2304b282e8c16863e48b136c2144183a0a310e6d82b6c3db6179b042d8796c39f60c470513855e467b209f504ae541b617360c5b0bcd8296c39b608470fe385cec8bea1dc8b3d6c292416ba0c530fff823242ea20aa10b7e830b4293a1cb31b54576b614922ac5145085924174665ad8e618c3c28b5b0c0106299c8b43a820b9b062d8256c2f360a5b0aad8736c3f8e17a70b9d82dec12ce1d27214696a54a25a1db10f5897234f25a0b43046793cb415121e0b04858542c3ae6177304798292c2e36080b0ec58552c2d36161b0ac882e8c7d8a598ca796c200414924d2d0bb88528411920b0b0f85875cc11e61e2b060d853ac116a) (ReplayFast.packedGroup 6 0x79f305f28241c3a0e179b052d8721c148e15a70b338219c106a6e730b4987b4c2dc60b92bcf9d87cc2f361c870523933cc106a6e72b0f9c77ec3ff61fc70bd399bcc53da1d190ef182c12cde70a53040e85f143c66095d0b6b82e4c123a1db1060987224185a28c10f05533ce14a61d7b0e7d8599c17b21ed304bc85f14293216d70550876c4d2663f310492823cc2c161750bbb9c5d7414a60a310e6d82b6c2db61edb0bcd8216c14b61e5b0e438291c3c4e15a70b338239c110e0c47043382c1c43820be52bd985f74106a6e730f6985a4c3c660b92b739c7a7416460a0cbb39c5d7439ae1e250f4c82a8412a278b305188736c15b616db0f6d85e6c10b60a5b0f2d87eec148e1e270b338239c110e0c470f3d8219c160e21c105f295ecc2fba14bd0f2c93f4c15b157b38bae8294c117a0a55165887b4c3d3a2570b9d9c2d742eba0a530b1282594c6661cd70f4c82a8412a27f3310e09e2cc14621cdb056d85b6c2f36085b052d87eec140e1c87052387a9c3cf608673a518729415b20b5304d98f27c1726083504be8204c3afa0bf9128a8b8943ae60bdd0f159c3d2f1670a913bc9827143986693305d18945413727708bf99c294c3c4e09270bcd8216c39b61fc70b038591c14621ca50f4e856cc8ee2095cb199c294c114a41330f138549c2f360a5b0efd8259c3da669331eef85b5ad2671db10e628fcc411e61f0b121c504ce2eba0a5310e091b4c18a27dd30bee852f4e866179b0ad38599c2d261ed3040e85b8c2d861d3305c985d9c10b61fa6ba19c2d7414f61dfb0bd393f4c15b209050a4c85b5c3b62487d0e4482f743c1609133b9053f4e16ba175d0e8c825f42dae0b930ed88304c90fa1c8905ee8782c3b327720bee9c5d7414a608bd062c8748cada6179b0edd829ec3bf60ad9044c8741413c61ed30f338559c10b61e5b057d85decbd8156d38ebd873ecbd8146d38bae8294c14621cdb056d85e6c10b61d7b0e7d8599c110e0c470bb387b4c103a60d3045e8295418b21d23047a855e413860bd8b069cd9c42d8608f4bfa9c2434d0d25134b7a9c5d74d0a616310e6d82b6c2db61edb0bcd8216c14b61e5b0fdd875ec39f60a0705238789c2b4e166705dd879ec10ce0b0710e08831c737a4e533a5183164114a08bd2f29c5a4c12fa0b92a729c5d7414a60be5392982464104a08bd0f698780c64c172538bae82f64a8a608bd0f2c825f43af20b93059185a4aa8a7175d0bee8580c1132160505c95a14e3ca216d1055087a6439ad60538af9877ccff271d730bb98782c2e1642e4bbc9c2a4461e21d730f058562c12961e2b332882a2485ca1eb10ed8876943e16228526c9c23cc79897593860085d74c5261d81051e85c3cc1aa51550fda95474148a4193907c829ec2cf61e7b0bcd8216c14b61d3b04438311c2db60c27052a858c48bea2b00b149c20049ec660d5054f8727ca2aa69d53e2185a042c421cf1052296c4ad1270a531b369d7442c62319d0e6d85e6c3a761787052385ed47eda1ed30612854cc5a515b13852982cbcd4c663e318868778417361f9b062d8256c2f36085b052d8556c3eb61cdb053d8241c2fb6087b0b038591c2e761f8704b38749c181217b510e094f8c2e9e1e9938098db84146214c905e487944c846228504ae854a4143a0be50f69856cc558a17f51d7887954c9c2170ab809c5744ffc60be50f148b262ffc7175d3a5182b6497c616510ee482464133a08bd06068200c3fe94be38a64824a4994553e38b689c30ac7c7175d113682b0c17460bc33f7185b44958616310bda8736c2f361c8705238789c101a20c70f01820d2fdc7174f3c7185e6c39b616310f1882b44b9c61f9b110c8216c12521e290b03825747c0a1e9d0e525738e18021d411f1a82f043b9239bd12bc85ceaf1c70b9b0f138d3e4737a17cf05f4873143b62487d145082a54ae694f63840087ed4e4c60a9f34ea85a042c420a4506009ac8cd4c661633e6a9d74439b60adb0f6d85e6c10b61e5b05cd82f6c3a760a070e5d82c1ccd461d40b0b1c5d74621a1de105cd8316c12b6179b052d8556c39b61f0704239bc8ad4c71fc714868e1b2e4c70c010bae8294ca2aa551d3e6a8d9b4eba21cdb056d85b6c3db6179b042d8296c3cb60b9b05ed874ec3af61cfb05038721c148e1e270473872ec188e08670583829149d461d411a1699a8c2da27ea304b287c94447a1dc9040e8e26410423449051985b0c138608bd05ec989b443825f02bf51d228c3fe2099d1e3853a8e10021621285185a02cd470c010f4085e44181248a304b29728c3b92343d04ce8207412b95ca38a6483074994720790e525d28e2eba1e5906018780c64c20a0d04ce8729291470be53f918aa22a14727a534ea8e1943e5d7f23860e828a471316f238b9d8749c438241f124968db848bea0a7d052a5ac8e2da27d2313b6889b414b60c5b3d9a5f48e621a1de1254e99e729a470801050082d04bf7a0b9f0b87878dc2bde6443054f8727c2b6251550b4a9f10c90fa1ef905228300490460ad10a6885b443a82174f062d8296c2e761dc905e48e114165e1d7305788782c39116423852987a743da60c250e5282f9290470c01256185ed4b986174f266182d743e46310d0e7082e6c3f360c5b04ad85e6c10b60a5b0aad829ec2f4e0a870b2382a9c12ce1d2710e09a70c101a1ff505e187a74c48569c385ae85d7414a608350ebe8780c10060a0305ee82b64181a0b930fa182fa43d3a1f631e308e6b2958717870fc385e6c14b61cdb062d8e932b9870c0138619330e44da16310e6d85e6c17360a470f138729ca32a1d40b861cc43439c21f9b062d8216c14b60afb05438591c16f60ac32ddc82e8c1786080d0abc83164106953438f7c82914f6e221c10a938749c14b6155b16208256c621945438b328bae42e36089b0eb9823cc3c161f8b0fb992812fc8715e516009286414614e438430826d2ec871c9d17be9c552cc871e27045e5190e14a61cd30b0898812d4870b0b0a858212c75e24a04b121c2e8c99821722be21c306c2c36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1315c45aeee65521d250f328869414920b5d06298728c3fa60c390bdc8754c4a6a14a9055985bf43f3169bb852482d7418a664eb2ead82914a6763cf10f30875842ae60b730fb982bccb3ca1d730bb9823cc2de6165f0fcf8223c12be17cb060d8282c2cd61f0b044d82bac75e22eb9390d96cec3cca1ec504e2823243aa608f1058e98a9446721e3505a8830b44d0a21a4ad9dc5894b6b61f4f0b689a24aa677159f05cf85c3c153e1c9f04ac954ea9a77080127ed82922aa770c0111368d9b4eba20ac32c1d858c495861cdb056d87b6c2f6a179b042d8796c17360bdb0fdd8281c148e1e270e53872ec160e54eb1cde94654fc321d4106049d28c17821fc1154482f942a523898ac1dc2004149216d10ba79e36c165e0af10f129176c5d724fdb8b8d87c6c11361c9b0eb985dcc11e616f30f058572c2996148b0a44856c43d621db11cb28232413f215211b8a5176e10026cdb276d852242b6239650a908d2942d0a08850f098244ca9b54edb84008782c1216150b0eb985dcc11e6251516d28552c2c3608c10ba082e8c3d720938b66dc2fe4398a3d7136085536e13f230e51b308532af1b70c530b328769418d23af12f388bd241616148b0eb985bcc18360a9b0e4d82e8c3aa669f9145056d6e18a60b250e928754c734209d305e48ab72fab7150d30fc5756e92b6159f05cf85c3caab70a4532adc30048ab7226d1b369d74480b67cd4a4adc300479e21e610eb085d842ae60b730fb9853cc15e61d730bb9823cc39e616f30f0585f2c18360a0b0ae587c2c11361ccb05758ebc45d72721b32cd87d7c391e14df1b369d744f9aa0a4511369016e39b60adb0b6d87b6cd646179b042d8296c3cb60b9b05ed874ec140e0a470f138729c2b4e1cbb043382c1ccd461d410a689e86acb370a45060085d74e3361d81051e9064ae3370c010bae8294cd1361e4304a18550c3fba163d3e6a8736c15b6179b042d82e6c390e0a4704438311ca9361e810a6882954181a085d0eba5526e18021d41041a8ff5410ba17f4b44dc30042eba0a5311368d9b4eba27cd50e6d82b6c2db61edb0bcd8216c14b61e5b05cd82f6c3a761d7b0e7d8281c390e0a470f138569c11ce1cbb05fd8311c10ce0b07330d87504685a521b0eb185d8cdc361489057885abadc371cb10ed8828bc2a320b04b30dc53448dd6501abd0ddc7aca32a08510f3a8b4a2e437090d3f525486e18021d412e0d85b44cd455c1bb35185ae4fd460b510b12825943e4a223d158a820744672091d04ae5406e14920b5d0bae8294c148a71eb0eb185d8cdbd616b90b5782bc429121eb10ed88232413f2092527688dc543eba3de4b6f5c7b3c2d5e0af10f12852243cca1cb10ed8853143a0a0a2eb8f5c30042eba54eb10e08e6f414b217a10430822f4914666eb9e4f9794a8dd70851366a858c439b6179b0e9d87724165239a10f588522416e233890b128daa2a9d70a451063593ae18020a530a76873b42d1e1edf0aef85a7c12ba1fc706138289c2f360a5b0f2d96794148a0b9b0f13879ec3db6085f106394dae2c621e310ed08c9a2fad70c0105299b1acb75614ed0e7682bb43e6e168f060f85a7c3abe095d28aa9a7549616570b0fe38209c4ff2179b042d8543417360c47042f87be4a95616210baa87504116a17910e8a82dd2d8d70c010beb8243c175e1faf0b379e174d3aa51550f7c952ac2c420a453ff48241c160e179b0f2d82e6c3db61d41188685e443c615bab8bae8294c8e56153d0e9e8250c2a861d430f5b858f42b3e1f5f34ea9f10cc0a64b0b2b85945544ff2150d0b2f87be410020b5d2a558280439e217553b7a822d4112a0bdd3155879442da20aa10acc82b3ac55778ab05678a284e6165e8b05d1875cccb5954ab840085a0416827cbcbc55c30042c421755045a87454de5617910428875046d127530b795d3d2c146208350e6d85e6c390d472ba69187be4a2aa418b3e9582cdc391e14df0ff798a4afa570801060082d742eba0a530f919a754f88660533b7a92c2c2d0216210e7885d54b3ca0a452b85822d43a2a089505ee875f4ad960b3d0b9e8758c16c60bb7041e85d4c3ea6095f25768d0b444da1e310e6d82b6c2db61edb0bcd8216c14b61e5b05cd82f6c3af61cfb0e438291c394e0b5b047d8529c10ce0b070ea0820d4172649cb0b689572c12ca1f251a248570c3c32250d230c5572e17ca3eb1060482d6467120a2905105272e3e461ecf0b918a2842b320ba3055082d0c3ca23ba11a2455b2e1802175d314587854122a1f3d051b82e04187a0bef39a582d3ca996159927a587944154154cb85489cc2cbd161d7305858c3c4708a3af12172827143d6215ed048589f1410514f4b85188736c15b6179b042d8291c188e1ff5042e82dd2e6970a530b689f12c2c4a09650f9282294d496179b0e6d85e9c2c620a31106c9a4cc3b920bcf059d85cec1176085b052d8556c3b4e7f310eb385a4c29b21ed304f182e4ad4971d3b052387724101a0a790f3c989b2f897484b05f28241c160e179b0f2d82f6c3db60c090518883645511484b8f919d62c2f361cdb04238229c1462718b106c831442b861d75042e87fd42c8e1e4704a38216c14b61e5b059d87f6c2b761dc9060485ea2eb170a5305ed8291c2cce0c091fb68aa24184a1ed2b8c5c294c103a09330eba5062e173e15ef314557a2e3fe61e0b0ac58252c3c566651054490b943d621db10ed287c2c2b224d92b145c20041802759304a087cc4296215810fc0873243c6e0b3728aa9a754f88676f50b40873c42eaa59e50522854dcc0a67f53218555c2e3c561d2b0eb9873cc16161d0b217252c2e404a4470b985c29242c92086919e250c2e14a609d737a99a14ce76676730b5c9ddcc18a2720b0f138249c2a4e179b042d8296c120e1fc70bd382bec16f6096705f282f643af20979059187d64cde61ed2b905c5d7414a621c12bf9822f418b21d232b6982de42f360afb0edd829ec120e1fc70bd38216c15b20be50f3382264cde616050f6987c4c172557f38bae8294c2fba) (ReplayFast.packedGroup 6 0xa53306b898642ca609d304e287b4c429a1e9d06168257416e20c1d245182594687960d786298294c39861ca30ea99365c1565775786298294c10460ba30e6187abc3c4a091304cc8a6b413fa081d0ef587b4c2ee60b3317785d55e16ba1f6b1e9682f7412261eaeacabc30041492175d0a5e8230c117a679705f49f15c17f21cc50e71822643b7a2a4f0f4087f042dd60bb10bc4875cc14120b0b1e065f15e1802162f0a8c875043bf2205904f88e7c44731785786008294c29da1ced04ae87be43f8e0a273fcbc5e6c3cb60b9b0f6d9de5e2c622cf50f1859e5e188a2ab0a3cbc2074183a1ed33613877243d0214a520a3895c43f0a330116aa5b65efab61f76a6cbc2474166635dcaacbc5824d52e1e4505eb8283c3c1e09af0ad7879bc3ade0b6f0477853bc2f5e16ef0b3687eb48d2d66978578822128d2f1ef92cf296a5e9e2e086eb54bc200416ba41170540823a429d21ce905748579c11ae160f0a8782a3c2b1e1d8f0fc78213c161e1ef90b27859b43f5a53170efb99c5c9e2f0a4521839956aae2f0a612aad59c5e3e1e150d056189fd410e60ba513448dfd2a62f16d1348b87c3c2a1a57f90530829142c62226d0e6d85e6c17361e272d9a5a45ebdce7cd51b368736c2f366ee6a08bc2d7418a66be7056e85b743f060843062182e5c396e16b705c785dbc2a3e16df051f8267ca82e1e3eae0bc306cf8861d730ab98f3c2a82f1fad0baf9ff9c424a4017052f983542a1a3cf136fc85e8a802f57e7209a5ff9e8fce150d052f95f9c3df24134abf3c29843df2555aa3f3c5e8c58c23cf13e215af9e10020a493653854443a220b1105738779c2c2e1d170f4b85e5c18ae0a57385487c5c2a1a14970f7c9fd9c12ae166d3f73c2914860d5ee78b689f48addcf1d3b0ebd873ec390e0a470f138599c11ce7ce7367352b9e144e4a9d0f2d85e443db60a30be73c294c10ba7334b673c2574133a1dc90428828c415b616db042d8296c39760887062385d9c10ce45a6bfb3cd9b444da75d13e6a8736c15b616db0bcd8216c14b60b9b05ed874ec3af61cfb0e438291c3c4e08e70e5d8221c188e176704339259c12ae166d39d35259e3fce09570fd69a99c152d4167860082b4429a26cd50ee487504183a7f230e94820844be2095cb533c294c80ce095d0f4e826743da61dc904e98309410a21d291eb6872c43ae61e0b04a59819c29121da505229c0a2c0cf0af1060b5019e18020a53040e830743da61dc90a528ce24d74e1d410bd0953aad74f0c010f4083022e74f0a530b689169c10ba081d060e87b4c3b9214a512b88d6c4671145a7860085d7414a6095d0f4e826743da61dc90612821443a5260d3045e8748cf54e08f5041082952f54f175d0529828cc13860bd92b69875e42ffa16030ab282e4ad94f0b5d06299f09c13ba0a630b318798c12c609b70edb8313c39de171f04ef858fc3b3e153f0fd68237cdc4e0a611e78855cc16e61f730f7c829143ae617730479852ac3f56166b0f95853d4cab6366d05da8797c2a1a0b150561829d43a9a16ed048482574123a1fccb713c2004d3aa4a270b40873c42eaa082d05359fe4c2cd54a278ad8852543a9a76b11c1487eaaf84f6e8723e385e7ad84f0c01052982e6c3a7616bb0b3399f1c3a821dc90f6982fc44b4150278b6387b1c2f360a5b0b6d9bf1e2c621e310bc882144cf8f375d060051f1e127e1e4f0f779271c14c2089f0a4f87edc3a7e1ddf0f7c967942abe7cd50b6d8296c3d8e69c705d69c51ad38f7ec704765271efa8e155f0bdb8227cbd8d41c785d69fb1e17da62c6af63c527c3f6e1d3f0eef9751c175a0bed25635eb1e10020a0105a097ef2958f1ef931635cb1e3ae60c69157a58b1e1802175d05299e0f4621a366d3ae89f35412ba1cdb056d826743d3a179b042d87b4c2eb60bdb0e9d8789c39760c470bb387724184a08511c4c9834c2ce208bd0ea087f5414b214d119b65f51e3f6a605caea3d4554ea8e605d0aaf5d51e3f6a1ef9248e9c51c11da1ec7052d85b6cf9a97147a023855943f0a4147860085d7414a6366d3ae89f354393a1cdb056d825742f36085b040e8307417361d3b05238789c11ce2a8905ad8576c3da61dc90ab882fc42d5225711a1687504117a0b19178c5011e1802175d05298d9b444da75d13e6a8727439b616db04ae85e6c14b6081d060e82e6c3a7616bb0fdd8291c3c4e08e70f6387b4c3b92689d0568852942f52257105f8822f43a821e59058c87362dd0f080105248314c2cda1fad268383204126215310e9885cc43eae1dd7041b85cdc156e15b70f24855242c6e1d373d8399944dca21e0b0485824342a1a1d730bb9829ac16d6086b29c8828d4129a39490ee987532f60f0a610f7c82914b3ca655b049b54c1e2b6256b12e8350c1e39c26a6330b15741e2b62149504a65341e10020b5d39fd85f943fca0815060a82854186e1d0f0ed78207c123e0b1f04f785fbcb80e08691d7882c2c2e161d730bb9878ac2cd6176b045a85cd43a12090d29c85701e18025007053095fec5d721ef9052285c6c3ae61e2b0b9a85434d7f550078524822d43c561d2b0eb9873cc16161d0b238255fee18020a610f7c8291497f66bfba2ad877ba97f7150d25225cfeefad60a610f7c83004cdf617d7048782ebc3ede0aef0fd796794148a0c6f3ff48241c3a0e0b070bcd8296c3cb60b9b0f13879ec3db6536b2a7559bee18020a490bae8314cb4f669bb0b0a87854122a0c1f0e8f87c7c18820c3d0af787fbc79e21e610eb085d842ae60b730fb9853cc15e61d730bb9823cc39e616f32cf2829143c1617cb060d8282c2f160b4b0ae58266c3e16089b0e6582bac17de3af1175c9c86cccf608c90478852243b6209f920bd874948f766bbaa0bdc2d3c16a216d13e25904642c4a091d119c599ee3d6214890578874bab4f71e37059b8f3c42ae60b730fb9853cc3ae617730479873cc3c1617cb0ae587c2c11361ccb1d788bae4c0f60af104eb581ee14920c530a4487ac43b6208c904fc8275c124a47bb8f329eeee390a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61cebdf7c7be4182255ef3ac752fbe2c1243ef354b825cc12ad43efa49294cbc621a55eeb6f7c2984abde642f2a17557be2bca50af1600517be1802716f2dd7825042a8209310f98822c4296216c90f6482f5c3d6e0bb70ac087e04399262ef0bb28579412e60a730f3992ef2c5df5cef0fdb50bbe188a0c110bc4573be11f254ef05b69565c16ad54ef8f7c82564148a5ae905ab94dbc94ca0a5b0a938219c68be21c1329282984afe27ac7059b94554d3aa7c433029952ac2eaa1cf1218554dbe121a412f1e7899d3afadf16450fc4575be39b616db0f6d85e6c14b61e5b0f138599c10ce0a2710e08d992e2df0c010f2087c4411221c9104e48572410ae1e5704c085e04fc861ef92137569be39b61edb0bcd8796c2cce0a2714ba509be14621cdb056d87b6c2f36085b0f2d8721c148e166704438311c144e0a5314ba8555ce2aa166d2fd7d5a3c103a085d0f6987fd4106a47af8f4e8248c18195baf847c8294ccb5e14ed0e7685a3c183e2f7704ae87f1c2f360b9b18869e15acb5f72af0f228783c2b5e0b6f0a7799abc9d5e09772f57825cc2ddd5eafaacb9b69462194eaf8b049d824db1e4924b357c7be4d09e50af16008a5d4ab2e6d8eb957df4bc2eca15e504b9829cc3ce64f2eb657c599c3ace31690bcd8556c39b608bb274e562be2f361e5b05cd87b6cce5d50af8b338759c2f36155b0e6d822ec75914f2f8f7791cbaee5f1d191d7a85762ce5f7797060051cbe293e4b2f049f87784b3794b2f849f98c72e65f17a10f2c54cbe924a1ef918869ae3afa5f0a53221782984c85e712f0ba287d14121e0baf0fb782bbcf19e1eeeb897c30042eba7dcf2f17504be45de1cc315a9578be2eba762f0e9e950baec5f0c010bae950bc3dd209e90527828f4127a4265052d879ec3e4e1f230f7c883e42db20a450bc1550be3df26b8eb217d565ccded442fafe787d5c3bae0837055b856dc2f6e7fcf2acb9bbdaff9f1ef9338157f3ea59e16093b6795f3aef9f0c1110de55f3ee79e0b6d0a4f874fc3c9e093f0f7c94a3ae79f0c010bae9b694eb9e7dcf8f0a824543a3e1f1f21275d73ecb9e178f3ec75973e3df25b8ea2e7c5e9c10ce179b052d82e6c184e76093b525873e924a6ae51b189d82410a250310ee45db3e14a617450fa28243c175e1f6f057787bbce59f0b6d3c6754b3e14a670cf0ba287d14121e0baf0fb782bbc2aee1eef2acb9e33e3df20a4505f28e434c40570cfa32795d3cab2e16f704fb831dc2bee166d0fd6993daae9f474f35a759d3ef58e564ea3a7d6d3c3df2634eada7d455418ed6b4f8f7c85d74ea9e1d3d31a7dae3c869f310d0e708316cd4c60a5b22d25d53ec29e0a4f063b9ab94ef3a0a270f2d87b6c7592178d2a8e5853ed71e6c3504fb874fcdfba551ca727c78c452d2499cab27c2004f89e0b5ca327c30042eba1e15048a8747c3e3e0b772acb9093eeffa544ebe27c2434d0d27f533234906a42969544fb572966943b920ad104ce87fd2d09f1fc7051385e6c3cb61edb37e35013eef3a16d1257357e3effd2578f04838ae04ec11578fbff48241c3a0e7259058356e3eec126b8fa1e29f35456c60c1d0e6d8267453217d8f852791b92bb1f76093c2b5b63e12ee0b6d0b775d63e931e598f3ea39b65c16da155eacc7dc2a42a1a1496a4c7c30042eba468f04f4828f4127a0c7705b683044188a5cb6ab47c5d74c1060b74a347daa3c13ee0b6d0e9f5aa3ec41e0b6d0a4f94a3e1802175d052992fdcf9aa366d3ae88736c15b61edb0bcd8216c3cb60b9b0bad874ec3af60a070e438291c3c4e08e705ad872ec11f60807062385d9c160e4167388782574e66e1e9d04ce822f43da61dc906128214493ee1e8905c485ec417ca1d4110da87292e21f175d052982174103a0c1d3e7387b4c3b9217d90a528aa244ae227d50ac487a24117a17913b7b82f92c41f0c01052982ddc838e6bf728139f3546cda75d111368736c15b6179b042d82e6c3a761fbb05238239c39760c4720b396fdc3f5a1c9d19869a2748f2d5bf7a78b823b2d7ef7ee70afb52fdeec121d8904c482e6c18b6179b052d8736c29761fc70b9d8259ca3ee0ad10ae88772493ef0c1d3f91874a2a3ef0a530518821443b923ddd164c5bbde2f6e0b6d0eab5dbde4d623f19051259bde14c26af73d7bc7b9c16da0956b57bd13dc16da166d0fd685bdc16ee09f70a7b831dc16ae157736cb993de3df24f16a27bc2d742eba16ef383b8793c2f6e093f0a4f87edc3a7e1eef0eef857dc5d721e6d043687c6c11361cdf0bb9823cc3bd614eb0f7c96794188a30b30aaf878d42a6a16a30fec8d9b444da75d13e6a8736c15b616db0bcd8216c14b60b9b0bad82f6c3a761efb0e438291c3c4e08e70e5d82eec17f60c470f5385d9c3c7641672cab82f743afa08bd399b9f39c139e1eaf04cc921de122609fcb83bc30042eba0a530bdb93adc2a7a1d3d0f218250c2a860ad30b6987adc3fba163d0b7b879b410da1ef92cf2831142cbe7cd50e6d82b6c2db6179b042d8296c17361c8705238221cba62549b0f408534410c20a553a5b53ade1802175d365b827a429ae090f0b47828f4127a0c770f7c96794188a088f2e5bc9b24ba616cb78e9f8527cb16d74b78b18904649e961cdb04ce8d68ab16f0c013b9b85f5c2aee1ef92cf28311418de7fe904839fe5c160d77378fdb8777c2bee1e6d04368737cea6e7d5b0aaf5ccde14a6095d0f4e826743da61dc904289fc8cc1a57537852987be4188a30b30fec824343c6a15351b36889b4eba27cd50e6d82b6c2db61edb0bcd8216c14b61e5b05cd85d6c17b61d3b0f7d8721c148e1e2704738576c39760bbb05fd8311c3d4e1e3b05839059cb2ae4bd723eb8273c683a7ce705a982574133a1dc93f918e2642f6246d2a3ebdd55c3ae617cb060d9b75a97af179104288d0b43b9209f10bc4881643ae16dd785ae9dd5c17ba08eb0a7585dcc11e6166b0bb58266c11361eaf06298294c3c4a62d706099c0c43aa609d30e6187b4c17461e9d04ae8ddec183a14a50ee458b5e18a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0561b6904299e67350b68822943e4a0a5b045785b6c2e761f870f2382f1c12ce1fd10ee485ed43da60a9105e49968413a60a6d05af87e7469be1e550b0682f0c54b217a2ed20e010410019a41840087ffcf19e0be505368241c3a0e0b5f0bcd8296c3c4e1e7b1cde822bc17d20ac34a209c7e410e609910ba09a56469bdb4418bd9a5103a8830a59045e65106158674d8f220c7ffc3eca14e50e7282595f5020c5f302e854348f523cf117ca82c5410021fff0a7aa9604299e0ac34020dd36410e62eb936e285c6c29361d730e79878ac1156173505da874842cea1741195471e0618021fc50ee2b0e0414b60c5b0eed878ec3cf615271a2f94fe4656e096d0f40875c485ddc381860085cec1376210d0ee485e7415a217a92b18978c413e21f390ea082e6cfd52095ad2c0d9cd42da20a5b0a6d85b6c16f61fd10f14ac6042e72210d05919d4c3630308010b2882f64168275313b0c82f0c3a4228830b9a77a061802213f29e88f0bccb4208490ee4827c42d521d410bc89e7a34d030c5b6340c79ec2a4e50befd40c7c35c1027cd50e6d82b6c2db6179b042d8296c17361d3b0fdd8291c3c4e1ca70ad38201c188e1e7b1a2f8564c1802175d052987c8cb69239bd2a75942fc2c0608bd0f2c9a6843a32157d0a688218564020b53061285c8c2d261dc905ce82833c103c0812cf49f35381035b493e6a85d7414a61cdb056d85b6c2f36085b052d8789c100e0c470a5387a9c3cf6086710e08e6f41726160504be878cc53da7a7ee580c5d7414a61fff05309f51c18be4fbf0f86957fc18221ce10ef08c43417361f9b062d8596c12b66cc10bcd8216c14b61e5b0aad8291413b61dbb053d87fec120e08470ba385b1c114e16a70bd3821ec150e164705538539c2e76096705a38749cb17e792510e082f94e7fe57ff490082e4c3c661ed35500822f412460bb30bce8772410a20bc53d3f6a8062eba0c7d0f3e8778d64030a2514f69dffb24030a530f918264d180214930449828b42c5a17230f6982834184a2b00c600c5d7414a60b8d0fb6b20043da615330be2830943ce21ecd0fca822f411321603056c720062eba0a530f8985acc3d6608bd041a879643f2a0a0d056c857442cfa36e13bffc54a411e957ff8bae8294c3f2608530f1987b4cecfe5d04b9ffc31443f8a36e0b1ffc599c3ace179b0aad8241c117658bf05f2557fe12ca156505b285d942eba0c110e7087784621a0b9b0fcd8316c2cb6095b0bcd8216c14b61e5b0aad852ec3b760a7b042385b1c114e16a70bd385f6c10f616070b238531c154e173b05a38749cd98221c132bf8574418a208510ee4852941752290f35bf822f4bafe09e305c987ff414060a0cb5bfc5d743e4617dd0b7185b0c2e4647711cbc575fe2eba08bd044c82b643c062e70b2bfcdb84299221c1293f8729414a60b5304d987e4c1726767f04099e9fc299a3f4ebb3fc5d742fba097d0f2c82b62f4ff1f2304098570c3e9a174d047a549fe2eba0a530e52876cc136617f10fc982e4c3bc60be3045e876343eda0bd50556521fea97e1cf6b83fc736c3db6179b0f2d8599c160e6fbfbc9282f929f7f310d05cd87e6c18b6179b042d8296c39b609070bd387aec15f61da70b9d82dec12ce58bf2cdf855942eb244bf0ae891672b37f0a530fff992fc17b244bf0ae8821443b9275310f92825e43eb20c59059187b4cd57e7925061f5aafe14a61fff05f2878cc187e0b93042985a4c125a0a2d0bd45d2fe3ffe54bf8ec2822bac97f0c51225fc5b443e1a0a30ac5fc55a42cd21dc8a45fc7ffc148a0c3ea85fc2764fc3215d8a05fc7da4391a723f351f9663cfab60bef04af824dc111e0c6f0b2f8217c10de1c97349f829142abd7d3f90b68294aba7f0b6d32d08f80c4cb22c4134088296c3d520c5b25f05a4fe3df2155f04b9958fcd8b26b7105b687eb4db2e08f92d1f9341aac7f0a6106089b65cc1aa5a3f8ec285cbad47f0ae73ead854dae47f0c010fda9b07c130a603f04a0855043e6208b10f5b82edc3df21fb704b99c0fc907f0b6d2d745c0fe16ae503f8ec28275ac07f5ddf048b8243c175e6bdf0f77825cc621a0b9b0bcd8241c3df27fe8b5efdcf7c3ddd4bdfbb9785d72e7bf09730f7c9ffa4120e58af05835777e2eba0a532a6f854f43a7a1e4304a18550c15a608570b1e9fb7c3df221bd0ec2872bafdbf093f04b987be4621a1ce105cd87e6c18b6179b042d8296c39b608470fe382a1cd9be1f5f0fd69cc92d9bf09cd041a943c4565154df8bae8294caebe0b3d0b9e8534c3cae1d3f04b993d7c13ee7f5f8ec285ababebf277d18de891029ebf0b6d22e789df2aebf655f04b9829cc3ce6149f06008294c3bbe1ed304b38296c18b6755f0f8882244fc85755faaf78793c6219655f85299f17c29da1ced04cb85a3c183e095d0fe38309c144e179b052d8796c17361e270f3d9763c29ee0b850eef820bc43821ef91886990442bb17c5f86009fa7c2c124d9f0f2087c4411221c9104c085e043df20c1105188736c15b61edb0bcd8216c3cb61c8705238599c110e0c4705138a5d414a6086d0f3695a3c103a085d0f6991ebc106a4118a6cfda67ccb3e149f210f5967e16da49253c4f9d824c33d699f860085d7413d22d3d0f275867eef2208e530e75fa7e953e0c7705bb8279cb53e178d0f7c9ae3c943e15f6ad4fc7be4c41e434ea54fc76143df24f1f384f92494d5ca779d05138796c3db63ac93c4f8303c6219789f860085d743c2a091521275c27e180216410f2087c44112215572eb7828c29e3f1d2f338f8303cd23d671f86008294c3e2208910e48826042f0215570518859b43f5a1cdb056d85e6c10b61c8705238599c110e0c472fd75a47e838e4a1f0f575c47e12220ae70ef38585c3a2e1e970bcb8295ce43e160904ab825ccf43f1ef927ee90fe4943f1fad278b5c87e3dce421f0608957ba843f1ef93e0fd4a3c924a5b8eb60fc29248bde09110fa482b9c3bce16170e8b87a5c2f2e0a57047c9b7bc97de1ee73df792494ec1255ef35c78239415ca) (ReplayFast.packedGroup 6 0xf6118f56823db6c231c8d3ae89cc85eac1e6118b9d8741c3b8e0c2721d0877237423179f0ad68737b3423098d0522a0983542309ad0e9b72846849293e10446a098415ca921195dd8296c18b6dc10e108c2f8c14498211852287abbf823901106296f0462bca4f08ee08c561c4a3aab60f608c7b94fc61ac11862d938e56fc18c11fe7087b942bca2c010539879cc12ce0a5b062d830042ebac8110b0a87855b8c294e0e408ec045b8c266e538326c046621a75d0e808c5614179d901185858522c84621d730b798306c393625bceff0d2ba4c3519fe18be5830ac3ae61cf30fb58786ca011b7e185cd8fd547952179b04d499b038fc30c450f7c986a3f7c308373348858dbb7c315c51e5866f862e4a0b1d05546af8618a6343b69f062f8618a63d814d70b4f863c261d52c9f0c2a34dcc9e3e1a1708200347c30801045087e6307c31cf97ef0c5e9c18ce179b0f2d8789c12f650bee6f0c58ccf2098de1eaf0bd78614b60c5b6cf0757863a0e0c271ef08557414a67e051148876cc44e9d9e1be8298c1333c30c01062d879ec2b0e15272c24875051cc24e430f6c787862e760c272ff87078618a6dee10e518e0d535c1dee1840082d7418a60ba353708f6042d0a1d530e7e85e64116692e0d370c292418a60aa5049285495c5c208c8cd70c292418a61e651ec082b143aa608c9058e97ec325c31ca1061678b864c1e1d52d170c56d5c2c209b4c170cd05415b1fce1ee30b33842e1e098d56707b3867dba1630d670d100c3c9dcce1860085d759ec216150f0aa5386e4e215ef0f7c8584447b184e1850885ad447b21e8704c38561c3b0e0ae50b7c85e6c10b60a5b0f2d874ec2cce08db0b6d8309c7bc2093b0aae831242c5235b8e7b0e498415cad66104c6b9d83aec30c450522857dbcec3ba6153b0caeec4a3a0a5b062d8561d5ac2ab60cdb0c530c2d8a3e0ed5b0c300414a643c515b1826743d3a1ed3050e877243a76179b0fad8736c3c62163113ee9c3935ac30c012727b29849339f561852990f1456c62e7304ce87a74119e16d10f69858c4143a2f40ccb0c56d4136af1610610855f49449f1618600bf9842db208610ea0785861802f6610bae70586100208c11cb27f9862eba8e610ada826d42db217956730c780c11798e6192c785d73ecc316d533886d98615e24d3aeb30c29142f3d9661b48e9a813ccc31c8d6d30699862e9e1c9f057ca5683f4c31cc314596e986ebf26704ed30c5b44683a43c5168e858c394c30c1d04ba85e4452626d650b5a6498784c2179f5130c263504c1c2618e4694d0b04c31ef90b0894c145881dc6185ae8314c3ffe0c355b508298c2cc61e6304b18254c18ae165704db876dc189e1cef0b8f8277c2c7e1fdf0fb487be55b4209850bd28219577420a6176d0afe84c6e2153edfd0eae843dee3cf10b8482c242ae60b730a9f875cc2ee61fad0fd5859ac11be1d4d0b1a820b37743a3a175d0bb6859741eba18f7baae8616da153ee5d0c58242a7e166d0fd6872349e2e26b90f2f68e87db42fda10ec282abbfb431ef726fc99685734257e0f6d0c25cc2a7dada1847c9c865b342153efad0c2d0c2f45b5a1854491fe4390995a18f4692494f1c9a5a185b687eb43dee6e27046f6e686391a5d3eecd0c291544421ef744d082985e34189a1c8d0bc686391ab1a1b54b9adc3a3431e8d13b664686621a0b9b062d8256c2f360a5b0aad9b89c2f4e09670e938237c43821fad29f86da8616ba0c530fffa70843f06084306218590c2aa60b970fcb872dc2d6e0b8f0bb78547c2dbe0a3f046e8537417be1f69047cbb484424a1ccf4450829850942aa21057b8f3c42ae61e3f0eb9825cc1836d3210bd161286130a086512f48306c3ae615731e78b3c8415ed88a1db908261410ca15a512f48286c2ee61d8b0aa5b3c8415ee178505c2bbc863c725bd50b0c73c87ee42ee216b907dc8612e61e3edb90e5c843c7dd7218608bc8832e43080104b9a788415eed3210bd18306c2c361d730479855cc1616150b0a958ebc48c11d3218f0685434822e0a5f20279ae3b06430c1b0b0d875cc11e6157335217b4862d72ae210bd98269410ca16650f1fb4484148aee21057bbc48532421ef927ee9835332431e0d0bd18306c3ae6310512127c486d52e1e0d38ea7448614c29e21057b8f3c458c21ef9052287834822e6b70cf10c5915dc431ef951106b8864bd20c1b050d875cc2ee6154b7d10658862d4a17850ec2876e45fd21f98fd10c7be5f8423509057b8304554430c45711093c25e44337330f0685434f83e0a5ef110c25cd44430b6d0608b7a04b931fc218b5285695b8435bd51212670863ffe40bf0bef820fc2b2e1d97045b852dc131e096f0ab78587c15be08f90f7c87ffd9602c821061f6a0862c322c5ce410f9104148ad020f810c2124cb426402e810c7ffc12b29dc10fd482da4b17e1cf70e9d85cec3e76179b052d8796c14f61527339a8e6f4438208af0a67990443c4a1d85061787315a7823cf10ab98fc84434a1d730ed18bfd3a783e3c128aa87993c78317cb0415875cc11e6157305858542cdbd19dc1860087c8d9a82b2c10f069b2bcb69279253e6a8736c15b616db383f85e6c10b60a5b05cd87eec140e0a470f138729c188e14a70f53879ec10ce67351a2f88704418e39bd4b608534414b208611e4f85c8c394a0ba9050665b061802175d05298750469f21e591a16830841632160305c99e9fc7a621633047a6cb063ffef4c161608533c5c6e6734e160c7ffc7e4228611e788ebc4115e1d8531748782cce127a50fa60c7ffc39eea4c13c9287c34d95da4c18fffb7a0414da0b5f04008300416ba175d0fff87c34f9aa1cdb0b6d85e6c14b60b9b0f13879ecce6a54eb04578533c29323f211782a9d042eaa0b550b4082f74168214bd172e69d0616bad341175c85c6c3e361d730bb9878ac3bd61735044a8a28490ee0bdce9a0c2d74a0120c1b0b0d875cc11e615eb0a9585cd4112a3a0f14509eb839a831fff062f981742a1a47a91e78873dc29eab441058aa690414a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a050b5687eb5e0e2e7b10b318798c12c6156305578237d4b420af11e78872145aca0b72f838c2d7418a608430b2185d7c14be150d2e0b8d414174aefb14fd8c72344cb9efb184a58552c3ae617730ab982c2c12163cf1217279ec62d5a1fad6e308f7e43ed614eb0575a3a4488e21d73047985bcc3e5e1e0b0f8582bcc2b623af11e788e1941511fdb1840082e5c18ae0901060b8314c3b5adc610e818f7e411d614eb0bb9823cc2f1615cb044d85e643aa66a050fd682a5c3c26361cc4d8c200416ba1fff0474853a439d20ae90b748579c17ce1757046b8583c2a1e0a8f0f478563c3b1e1f8f0427873742c9e09735ae88540c148a08f90f7c87da5446284b16958b12c5e5630b6d7768abf43a563be31052d85b6c2e7609bb0b7d8301c3a0e0c2704b3a92c5c3a2087705b6ab745dda21f93489899a855261a4b1f9e8b12c7c3a20876c258f88c57c620a5b0b6d85cec137616fb06038741c184e09675058821dc16da4b70d058f9cc43d4a1da51d7882c2c2e161d730bb98252c2b9697310fd68523ccd2e080ecb98fbb45aba1e73184078314d826214c5529885ab43f5a148f0578ad4c43b921cd14e98875cc1396171b1186822143d6215250a448754c4c1a090ace98c782c12960a89053087f4415221638da98c2f24178a230d270885fdb4a63eed10f87a44c552620bc91186875cc1296e5d0d498f9844b9d2463941f09f2a584220852c898c294c184a15332202704c617ca08a50f92a78c37c630c5b1886acc433c630a530b9d82aec12ce1f670ee487b4c17920a1d1186875cc3c16094b0565941c43a660b43350285ab43f5a148f05788522439629fd10e94788c738621df6d118c78342a1a7b710f87859b416da4a1ece18c314c96e216ad05b687eb410ee148f77e88203c3c4a34950578822143ae615cb0ee58782c29561773047982a242e561f1b0ba5874d44a6aa5d10ea982ed4da0a1c8d2b8b87c3b3fa30a91049c7bf463d4a37a8d7e8c300414a645f106088296ccf5253d1182f884fc3c0e1dc706138312410923d7b0ea08ab1c13e20b5367487cf4614a60b6d22f8ab74410a60a5b04b3a8344114a080f0f698561413c617f6d6e8c5e9c2f360b9b10babf7836ba308f962e875747cba21f0ecae8c72342c61e5d18561878e34ba316230edc717463ed20a4550e885ab416da08770f7ca274593a31e8d5a48627463e1e7d470530872356342e1d18ec28203b43a3aed10f7cbbb443e1e1dad3ea382984c6e1eed18f4693f735da3ee21043b73b46151215b11c327db469dd2b6d18b56902fbada30b0b0f858522c3ae608f30b798306c29d61c9b1efc9f693d5a364111cde6ab463ffe1e7b1a2f8276418da08af0a4c82d7c15e226730b42827e412261db15d888320bd9a30af10f128f5c429118cd1f6c8acc43e9a31fc51086a15443b920b230bce8274509a31d7905bc85ea4167208590aec8302414f6179b05ed7c3463ffe0c11722085ab5a622a550d068c5cec3a0e096767889befb7ea345f17648b5a433ea3dc610b568291536a1cf518b338259c2ace1d670bcd8296c3cb6155b051d829ec18b61527045da354336a31fff44a882da526a2c5513c928259cca126ec0c9a8c7ffd4aa1e3518fff8c434438239bd598899044299e08af061787894398aeb10c6a8c7ffdcaa21cf76aa8c7614170a8190f2a8dd825c8a1a5518f5682d7b8aa30c11698861547e2a2210cfca8c7da43ffe1e9f05af82da5b8c215ad0e7b625463b5a1cf6f8a8c224de8a1b151fb28b8545e522ca10f0a8d22fda4a21ef931828296c2db6173b4f28c30042c621e310568853446531f65185cd8256c2f36155b053d87a1c3a4ed2516508922fc2eba8e6104da856d42daa08bd0abe87be42bb1d2518b72b894324a31cf9285f7894613ca63056128c296c2e7658befe28c5d751cc215b504da827642b2ace60e628c5b6c2e76b450fa28c7675c921b4518600858c4f6ca40a0f228c7ffd9e225e25061785614115db851c1c882acbb0a31d2d0b496614614a6b7910ba287d1560a209730f776c1463dde0b830522be44500a209e53c67601478f221e870ec382e1c2f361e5b0aad8789c18ce157b17e76de472f2209e53ab265e474f227fa5373269e462bca7564e3c8c3005c72215b504da85e6c3b2a0a7b0ea08218413b18b918b2e8779414b9b3918fe3b4e462f360b9b3e8278e4617361e27371270e4666120a88c1c8c2c741191fd91911487765de41dd918a9087e633b23a68176c8c296c2db6a110e6c8c3005abc2ac11052d878ec18f61e7b5340939941892f31104ec6e647c52217aeecc8c7235abc199918f4885a03d3231fc7061385e6c14b61e270b338219cda51919185ae82f74190665050fb5606463df2310d1cde88704c82215cef748c7dac46a614eae748e7c443b918e91857585bccd0e2487ceb48c85d5a6219691988687be45f9da691852d97395c3c186918f138549c3a4e179b052d8556c39b6173b04ad8c2d3e5231de50b7282794a60a5ce4f148c7da544c1a2919046a7444ce0a0a5b0ac38549ccc2240e4f648c91e41736095b0bcd8556ce8d1b49185229e87ba92308010b908af93c9230b2305d9692467bf27f5f1fe261247ba221d3f22cc825cc2f264e050bd387e9c10ce0a670bcd8216c14b6155b05cd874ec2b8e1d070a9d9d7a3be23572546f067c46394a4270f788c308c2a3a0ab2e788c29a412d21dc8fb88c7ffc2bb264110457830bc3c4a338ce388c2d74397a1ebd0e9c6ec4616ba1ebd055e82813d6239fe10f326ac461802b3111063bcc467a82732ed988c73e4ce69d311f18893a044381e311b76093a04b26253f0c188c7be469edfd1185cb8315ce151dd118f46b34433a23173b06138259cb529cd118f7c874fc12e60a452faf754462b6a09b504ec8576410c20c210ea07e4462eba0b9b04ad891ec2f36155b0f438749ccc2215b504da85654140608bcd088c5b447e521630c088c25cd5c221dad0afb778463ae62514cf08c759411ca78ced708c25cdd8224b20c708cb9cc9641) (ReplayFast.packedGroup 6 0x14c9719473ca7745297297994874bc707ed010cb94f1ca48b422fa9649471ca614a6e611052d8776c3c760c490424875c42be217c514347cca7ca5215037e7087235b051e329ad0287f6c3c763a8ec194f9f243a5dfd29eff0af4a62a061c8d66c8674a62eba0a53059e85cf43ac60b6342486d4a6293e72c546e485e7bca53e611052d8776c3c761e7b0433831242bb208530f02875c392530a530e6d828ec3b760a7b0fbd8241c3f8e16a70bd3831249cca1629051487ec418521e5d05f287f443a5a0c790b3c85e4cae421cd90519872e41131ba2984528224c153a42e91bbb8231c298e0ac70af885e6c10b61d5b048387f1c731e1e67061d8f1d3b853148b7e0885bcc39362eb8e614c200414928e91054487dc429e264e8f214c2ddc182226590aec87f643c0a0898ec14c5ab5abc20a5b0eed87f6c3e8e1cc705d3876b416ee0c111f01899646a7aefc90504883d439a2ece0f7e4d0ba42be21dc92398874ec9862179b6c2894a93cf931f690b6887234ec861fef49e48298418220b770ad682bc5b8c23df90fb59cb1c450993c98b189046439b6099d0f4e85e6c3a761dc905e496ac416dae7b105bb637263ffe84c904c285b943dca15650fb2829143f0ad7610bdb8255c2a7e1e3f061f858bd03921e0d0a868557cbdce95a16f6485ab5619181c9db64b7b25ed92b0c8ef64cebc43e1608f30a758f7e5b8c2f6c98b56ad8436d93310d046c85d6417361f9b062d85e6c10b60a5b0fbd82bec16f6a4c94a64859945d72b0c90b8d8226c2d5aba110eb9823cc411a0c1b0a7582f443ba23df904bc82de417b20bc37ad082ae32993c4c96b688ebc349930c656264f0bc5619184c98fffb2d242f6e09570a9f878fc187e1f695064623265802591d5e086c327b8c23df90575961c4b149a0c9c7a4857dc1822bc117b688540d4d020a5b0b6d85b452ba18f498ed6b71847bf21f6b0a7582bac3ae608f30b798782c3e160af31d788f3c5da921eaee5a4f35251693c2515f187cd2616ba0c530b318798c12c60aaf0ec2a968306931dad7b087f5263b0a0b850ae7775271d221eb122387b5263b0aced1243e735263ffebe31052d85b6c2e7609bb05bd85bec3a0e0c2704b387d9c39ce7925604482f7c3fbe1597045bab62439eefc490530876b5b8c217031efc87dac29d60aeb0eb9823cc2de61e0b0ac58252c3e16164b044d82bcc75e21dd95824830bd64920be50f92822bc3b921d8505e4a2e2364930c530529853142f8a1ed3047cbe985de41fc498fffa1e2412caa0490b56b71842a063df90fb5853ac15d61d73047985bcc3c160c1b0f858226c15e63af1175c8f3c5a0920bc50617ac126170a6de8e824fd34417b208f9444468126427ec7890ee4873453f1215034fa867e2614a6fde1042987e4c3c661ed3044985acc3d667531426882f638f131e293de061e263ffe0be50f92822bc3b921d8505e4876b51713dc611efc87dac29d60aeb0eb9823cc2de61e0b0f8582bcc70423af11e7891ac35b130c53052987ffc1822e68905f285894114a1f25045787b4c3b9209d305e4b3a242d5a0a6d6e3082d7c7bf208eb0a7585dcc11e60a0b0f4585e2c2b96166b04cd87c2c11369b711c1073a2618023c2f5fa8831241092335f1d4379a26180214c504b2b1e0417b208f971448f0bc1892084905148772439a209f10fe8a4a263b823b3ef144c314c14a61fff0b56b71847bf21f6b0a75875cc11e61ff304a58306c1536164b044d877645d728889061282f143da60c2f0599ba2263aa614e34db089fb311131fff1b5a9d4c43c1a0bc30fd182b0cc5c9c089dd788531412ca9909350285ab416da1fad3d7bb718415ee1ef70a818f7e43ed614eb0eb9823cc3fe6094b054d8592c11361dd9175c8200418a60a53047cbe424621a1ce10fcd8216c2fb60c0942848772417920c2505e287b4c2cee0b330ea995c44762a9b610e60856430a13099d17da7e427a3421f770561a7ec33213160964f8820041492ae090e9882cc4396e09b70a8087b5db32216ad6e308f7e58ae21f6b1a648decb5c136a050400829242d5a1fad6e308540c2e0684090a8885c44172e0c5704808305c152e3df9057887dac29d61ceb0eb9823cc39e61e0b0a558226c39962eb95a0482984151266510f52876c413f2c570da04f4684292e150d058a859d42b467d70c204c2d7418a6b9f150048598c3cc60963046fa968415e209351e78820b463e20b72d004c2d7418a60a534cf88210c148616430bafbbec415e2c7f142f887f4439a21dc90612a97c43da5c7f185308c434c0a6570b34ea82e6c2f360a7b0400823e4b7aa1e390a9cb49c42d020be90548875cc2eaa0ad905858526485ca0aa10485879442ee60a310e5587a35d4e20a5ed2f8f4684391a305cc2f8c2a4411f21538dcf8c52bc155e99f19efcb9ec43d628e90e4f8c314c14a617a50ec282e143b5adc610b818305c295e0aaf0ae78f7e42f8a1f6b0a7587b4c3ae608f305998562c1296164b044d877643aa61cc377906ebc614a60be50b12822943e4a1ed30ee48274c143a0bc941788540db8c2c2f18b569a81305e36a050b5682db43f5adc610b81a83c57ae217a50ad287614170a0c170a5782abc3dae1f2f0ae78f7e459f21f6b0a75897e416861d730479856c42b16094b0b25aa08341e30a490629b0dc4f5ee08f70f3b82bdc3dee3df90475853ac2ee608f3050587a2c2f1615cb0b358266c3e16089b0464a6dc63aa62eb90f788784c163a0ab3061685d5457ca61b10fd285a1386e31d57377b830444a7dbd7184008292411f2e9710e9882cc4396e09b70a8087b5d8ae2b6a10b5692dc38ae33df9047585dcc2f1615cb15f2899cbd2e30b5d0629bf6c558e20a61350285ab43f5adc610b81bf1c5cf62084305218590c2ebe14af2b8582bc5df6269d56938875cc161642e5048585dcc3956ea71052f87a3410a27e88f538c20042a1a0b150f9a859d42eaa9990e938c782c2b161c890544876c43b4aef20fe38c2d7418a616630f318258d2341ac7185ae8314da342)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0d98f5782bc522b27c431fe282a243c16090b0a85875cc2ee608f3058585a2c17161f4b04e585c6c2d96086b0415ad564139e86914730a76443f0a162f0ed8aaf84fb4a0a490629a7565c6b31e651ec08d874158a1d536a48a6f8411919d59862982a942a4abb110ea98730cd949b5598629a66643c4a1e6550f4b156616ba0c5316d2827e44a2a1f7d15b0856c417ba70310f4a82af5a2b357b50ea9645677b32b6610a81ad9642c5efe598fc2ad164580209670ab38296c3cb6152732088cbd36cb30a490629876c52f3214890f058242c2a161d730bb9823cc16160b8b04e585b2c1456086b0b4d820ad57c28c59055285494124abb110ea98232536c214e30af68f7b318b3e3e115f28d87368b30c010baea7644139e1e254bcc858bd60b20a5b062d879ec2a4e32f5642cc27642a321d19172e6c1662db6173b0f038741c184e16310f18b3e642b6225150eb985f2d1f321e64e7ccfb3451f3314c505f2856a497c61dc8cbccc314c3b62148976688782c2a1616c50eb9823cc3aa609cb04159c0c416ba1e2576688f6042d0ae3e1056287df473bdfd998ec287abb7b331eaf0ec282bc56cc2999904e7a1a451cc29d910fc2858bc3b6214890f058542c3ae608f30fb59f39333331e2560cc8b6841836161b0eb9823cc2a1614890ad8876c44a29c199862987daddd221d730be58306c3cca22c10fe98754b1d3308650b328bae5b8d2089b047987dcc8c22b6610f577ea662f3e1f69794c8bae4113608f30a75a2a667bf240bef94ceda847bf217030f7c87dac29d60aeb0eb9823cc2de61e0b0a558306c3e161f2b0579afea54932d4998a86a51a329333af11e78b42634933155f0f46ba26414c20c110afb8ebc56131e899b6578b00521323af11e78ac2663d5ed0998ec2b30a321337c1f0afb782663ed2a099f78cabc638133722570f08296c2b0e15274730a8b83de33161165086bc662f3efd19202487be4391aa71904c298c757751a719fd8ca304502228e10fd8cc540c7bf21f6b0475853ac15d61d730bb9823cc2de61e0b04a582d2c3e16089b0579bb463fa3317790fbc853e51b9209cef68cc7be458820a5b062d879ec2a4ef91967d4b5d8504223cf11d78ad6a3f2331ee51600a49442cce3cb904e76a4661802de190bae624662f660865175c8226c11e61f73530c824fc3a7e149f0fb4ab863bc331e7b0ac38549d32c1ae19eb0c85e7c3df28069640cb5d83ac33098d0f7c858454ec1a6198baeaf0642a7a0a450fb487be5e432159f640c85bdc182234f6f90cc30041706098d0b088910414b60c5b0f3d8561daa21bc198bae8294de0320b3d0eb182d8c3ed2c41904fb829143df24643640c82e7b883316451beb85e9c2f360b9b3b0487be50921a8198522b77a390333cf10ed694553e0330a4555f46c0663ffe17e70a6b8243c2d1e098f0bc78293d97d2c7e90f27825cc148aabe90b56855b416da1fad0b87831dd53d21c8ee3f4c26143c9e097355f482db418ee1d8506076afa63ed2e9e8e5f4f8fa43c9e0973052287da43df2bb68f1f4c5ab43c9e156d205f85c3bfbd3b869053b6f7a63ed2dde98f7c9c27d65d1ede9860087cc411625ae905ab7d7a63e1662713c58757a618021f3104589f5bc16adc5e98600b47a43df21f310458920fc16ade9e98f7cacba353d3dd491efc727a6126216e70b1b87da5a3d30a450f7cab1a3c3d36ed105cd687a717c23d811c78607a67e52b150ff74c28ec3c76179b052d8599c3a0e6fbee774c22eca7a2155b0eb39e493add31fff0f4fa7d44d981a6e98eb987d2b8dd30b5d4034acba413ba15dd4d74d70143b3e09595c34bcac5d8d21ef6d974c200416bac4e95db485f943fca0815060a828542a2e1fd70e87826bc3c3e08f92e02bbb4413de1def0a8694094bb89c4e984748283c2a1e5b0564d4763a791d2c2610b87826348805c8e9861ab43a417eeec697fb4743a770d29f69063b83045cb51c0e98ef3b92a43fcdff6985fbbcac414eddf6985c7b61a33ed31c8d6af08296c18b61e7b0a938219c1802175d4b4887ba413d29269056c7eda62b5a9868ddb4c30042ebaa8695d34858543c2a15150f9e8745c106e151f05c0830f43c7a89694608b35a43b5a15ef044697a95abc1cd6985bbb55a42bde088d4270755a618226a050e468296c7c0626590f568776c3e8e1cc705d38d4f5df921feec4b4c540c391ad5e11a0a8296c2f761587043382ad410a615ef1efc87dac29d60aeb0eb9823cc2de61e0b0f8582bcc3a5ee4296334c76b479e23af176a46e9a61802175d613087ba413d21c8d1570a89a42e1e82e14934c540c3b5a8c10d134c2e0d05c1c26984318318c3e8614c32904771a610ca5154ce34c2c947439ec698ed6a81a358d3c0694608bb88506921c8d104696dc328d30b157c3482ed4da0a222922827e1a62c464504dc34c5ae59691d869efd48733b30d345e5243e7a1a610ce9690d434c783c2b5e5c050bd7a81a43b5a233f5fa8825db40d38c116034c540c96e18069f7d48793d3f51bfa984e7b7ea612b28dc8cfd4c527d2cc1efa98f278527d9f53e661052987234878a75d115b1826743d3a1ed3050e854cc9ba1bba984ab85edc3c7e153f0b7785e7da75215f75e94b1f83a753d5a91efc87dac29d60aeb0eb9823cc2de61e0b0f8582bcc75e23cf10f57876156b538e116614756a71c228c10cad4c7ed530a1e5a985aeac6a42dba1edd05c78547c147e1e3f78d4b92a4133dc9a9840082a05fd51f1a9844697813635308015f5482a0411d2150f04279cb15fd5389b105876faa73a52cea90bf28743d2b4261c4e754f9aa43bce1d1739628256509921f16f354f1aa4391a46e4e354e92a5d552149f3962a998412b284c8f554c30042eba0a536a54878542a2a0c4105f787a34513a5825128e8f80ceffa3b110f698296c2c621fdb0e638734485d20a08ea54dcb154cc2e4a984acb352349531fb57e94830042eba16150f0a824542a2a083705c083104187a1e3d262c8256529c2b5294194b3ca43fde1ead6e308540dca52) (ReplayFast.packedGroup 6 0x1ef948fc7c217210a15c95c828225b210b80850aef85a7d810b156d73dc60217de0ae2f95edca6be42c220b9ef782c5ab42ada0b6d0fd68a1e42cda1faf7ca8a6c1414c2f5f90e469f5abf60bcb050bcf6ec1629ee1d6d73dc66c163ed21ef941fc6ac162c22d4f8e582c555c127e1ddf0e9f87bbd7b7216ad37928ebc43ed21ef90b08ad7e3ba0b17b30432a94143f6e15570bcfb04142d5a17ad3792b94171d321cded282f64143d921eb70f1bae4162ada9804ec82f4414112ec1050b5682db450f21f690e469045ba20b156d60828572410ae9804e082f8be5a5f28918ff02c7ffc2fbe083f0ecb822dc296e098f0ab78587c15be0c3f740285ecc10ca1665175c85c6c3ae61e0b6e02a0814186aca058b0887ffd55f216ad06369150c16be42e55b30822bb040b1fff0f4f876b56d41dc058fff873dc2c8a0b695c0287a7d6d4216ad6a02c30443df23c2f182fb3ba5e042f0d105f26e016186a176d4c02c584579f1e8058fffb5ba4186ad0050e7b85db587f1d0059d7887be42c221fff5b7c85ab418da0b5f43fc85b94b17e1d3b0b9d87cec2f360a5b0f2d829ec18b615276aa8b8d430ff374bf4dfc7efe6291a9e5115c08e2e337f31fff245f82b0c18c60c1b0eb985c6d19a214cf045782bc53331c3f98508adbe307f3f9f90b048ebc5b8c2b5f90ab6825cdebf21c8d37437d7e63b0a0b2edafcc5e7d64721d3f0bd682635fb3289f9686c7e7e753f215f73792874fc3adaf298d4fcc55b4c3f22878c4fcd184506426a116134747e62ada093ec8fcc25cde431e1f9c0fca87e63bbe097327f4607e735f20c3530fc87235f5f21eef04b997e3c2aee15ad25b46dbe63ffe17df041f855bc15bed6e9061aaabe3f5f3ff796688825cd8dd19af9f3dcaf3e4173daaf98fff85f7c107e0adf6a7c87a7ba5f31edf0aefb9ee3c5f31fff0ab787dbc15ded878fe7cc2915e171bcf9852987ffda9f21cd30f2b82edc107e098d0fb4b3443a9f31fff0a46b63e43c8a1e1705ebb03e412ddb8f98522b86e3b1f31fff787c8595c3b6e1cef607c87f7be1f31fff77bc87e5c2d6e176f05efb03e6ee4aa6915c3c7fde62aae17b7785c77de6186ebde9044f7bde63df20c010fffb85e43e2208910a48827243b2e09810bc0ae5e42dca1ee50ab2aade4b4de0c30d5bcc30c439b60adb0b6d87b6c2f36085b052d8796c3f761e270b338221c3cf615870513855751cc215b504da85d74fa7e1df50b6a8595489ca1e590abe85b6372f3a9794f3c8296c2db60c30d4bcc30c439b616db0bcd8296c3c4eec79513c785e63ffea8795f3c852dc2ade81e8df3ce91e42d92ce78cf3cc79ec2b0e15277e28739e63ed21fb704b9829142eba43251f4a8296c184e09671ef085574170632d904da856d4682a17a704ec857642f361e030abe9990b44f38e610bae8521c2b0e32f50ada855f42ca9ec798bae879ec2b0e15274730826d42b6a09d905cab398348f3d879555cb7c443dcac098dc3cc316dc0f1d8798eeb8583c3b5ee7b8d43cc7ffc15ce16170acba56a5557277254908781e62b0e152779dc701e62e761f3b7fdcc296c3cb61527197aa3984c821afb98578826b546718fb9862d831ec3cf61527558865ee79d121dc8f3dce0ee42d3ec3b90446a72e43f8e0c270bcd8296c17361e270ac3bcee71cc2a9190ada82b9533c217953fa870ee6131aeab8c1dcef6e543721faededcc72353b71ddb98a81b22e33b731f69785c825cca685cdb98f09bbc431b730c010bae87ffc2c2a1e1505d78307c2c3e1f694a707e6e612e6f018dcdcc769475e20b0b0b85875cc2ee60acb0bf58572d5db2c4d90641786e612e6bde8d0dcfcae54d72beb96b5cb7ae37d73176f415c77ae71972aeb90446b2ae35d73088d7b5c93094fa09f6b9ab92aa065c131d6b98b72829143ddeef18d35cc294c29da1ced0fb4826354972fcb90b2e7aae767229cb8d55cc5b95957309e57af0b32e3e5731cef04efa0ae3a5732c0104469c893c5730c5b0a93a39858d0182b98fb4bbc63f9731fc71d75a3983b9731cf90e67672e614a614ed0e76a2e4399731de52e72632e614a6f4b98ba287d143ed294b98f77b92e612e678ced25cc5844131a1ef945c887f1c184e179b052d82e6d5231c8b9c85c85ab5e1731d3f0a4f824fdc13190b98fb487be55c721d3f0a4f824fc2f3eb23904e782bc596721ea50ed28ebc41616170b0f85bd7a43ae6177304798782c1596178b0ae5853ac2c22b8d8e59ce8ce52672162ef99cc20042ae62f8d16d264ce63f0a16114ec868ce610020a490629876c429121e0b04858542c3ae61773047982c2c2d160b8b04e587dac2e360a8b0b65828ac10d6169b04158aa1557c29e39055285494124aaed90ea98232536c215ed0a71b6f84169a0ac104ca678e61492e35906296b8e63c4a87d94b1cac8e56c731db10e62bb3432c738239641c798e63ed608eb0e7582bac3ae617730e7985bcc3c1615cb0e6582bcde47309f96c1c6c8e63a7e149f049f85e7c39be17ad504c608e62e361f1b044d875cc2ee608f30f058572c3ee614cb04fc874fc293e093f0bcfa82642f5ad83905788737bb07308010a44899cc2b6231a4e41cc74fc293e093f0bcf858bd413217ad04c68737c15e2dfd90530bf963bfb33fc505448782c1216150b0eb985dcc11e61f4b04e5821ac1056c5590f3261f6616ba0c530ed28ebc418d25e71058585c2c3e16148b7af4875cc2ee608f30b79874fc293e093f0bcf8782c15960c1b054d85e2c2b9614cb0e4d85845413217ad04c68737dc5b20af104d1b136417baaed90b17827e43f0a2b6113399c0c429321d5304ec9a7e414f61e7b0aaf85e6c14b60b9b66286bb663b62bb10e76cff665a1b21ea50ed28ebc41616170b0f858522c3ae61773047985bcc3c160acb060d82a6c2f1615cb0a758726c3d5ee2d985ae8314c14a60af13ed28540d71b2c4d905ee872f4157a1fa3051192cbc3aa62bcd1b368274c6e31c4d985ae87df412261684dc6cc2d74139e9d910fc2858bc3b6266515d88949c518b1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x973507285f457ccab2e8d072e039412beabe8c072c7be5c3f1ff658e4fb70a48f52ae84cfb2c7ffc3d1ea6a504c682c3b1ecb97650bab8583c3b1eb964cbb2e1d94106e0baf0e8fae5930ecb0a530fffa8d95794a16d30bef824fc3ed2e3650f7c829143b5a9365bbe785bdbc6cbad450acf68d9798ca92656eb2823a43bce9ea4eeb2c294c3ffeb9650ba287d142c1e1daf05d7855bc15de1eef5e5287da412e616ad3c676e5963ffed8650fb4ac5942fca150f0f8fa7194293db165cf328213c163e1d3f5e52825cc2d5afe65e688af996148a80a51886679961002f6650b8087c0538ca0956fb32c2d75b4ca1ddd044f825cde03216ad05b6855b4822e1d76ed32f299593528c457cdcbc2e394cb0c355932bc997034a164ed932f05142d5abca4c932c20043ffe088106408775c116e15b70bdba7197794a09730b56bc06398cb1fff0f06bf44528ca1c8d045b6519748ca08e94f52691963ffef8650e46855bbf0cb1c8d0fffb6196107e1e8f050f8587dadd2bca5061ab9a9360cb16116ed274197bb220800c832c55b43a7de0658fffaf3e42d5abfa50fb4855bb7f4b1fff77d287da4116defa58fffa3e943ed2096ec7d2c7ffc3ed21597050f873dd274a08af0ec2b4e94185e0c3f6dd2c7ffc18dafea505afabee415e2f3a58f12ace97678afdc4e9d2f01e4b17d93a58fff821945d720c3f063682d7d7b4bb3c5045777697eb4a1d6d5cd2b169579f2081f74d27d69613ee14f705bb875dc13ce0b576b52716962b9209e70eb6af3e3734b1717051b87c7ddd49e9a58aefa3a93534b0c530f1282bc44a2ab5a10f32856c43c26d158d0d2c76bd810a1eeec0d2c30d57209fea5fca2ba2942d5ad4f8cf52c743d6031eea5c6dc875b416edcea5ee14bf8131d4b1fff0f9baec1415bdd6a5e04287bbd9289e6a58b56a60134d4b0c3544d871a962eba09730ab6a0a94167a93251beb7aa962ebac94504b9855b5054a0b3d1beb827dd79f217a715c099a43054b854560427f2963c220b56de52c7ffdd14a0c356c52a3294817e14b6c652c7ffda94a40bf045b752963ffeb019205f85f7c107e156f0b0f82b7dadd1d8a58fff902fc2b2de8a58fffa82943bce1d170f4b8565c2f2e1f175c828255b414b09597f92702963e3e9684c052f87a46fadff258fffbdc9412621f570eeb820dc2e6eda85045b7dc962eba0a530fffac065028aa325059e8758c16c608d30a6982edc107e1d3f05c18291412e6156d05c9a4c9779f2d3910bd368c9618021fff6322bb4942a8214b70f5bb5213da4b1fff7a928587c3a3e9684fa92c314c3ffead4558e2830fc3ddef0b90fb482634de4a17ad0b0887be564721eaf676c82bc4c63aac250f528769475e2c5c5058585c2c3e16088b0a458273c3ae617730479873cc2de6ce450ff98782c129609ab054d8572c133614eb0f258726c3f0a1dd90b17876c4cca282250e86b36e4d3d227ed0ea96089618a69b6172e88754d82c2ec258f09b8f83584b0c5359e2baf14139ece450fc2858bc3b6214890f058242c2a161d730bb9823cc18160b0b0b4582e2c149609cb053587a6c1016154b0b6585a6c1056161b55f0877651f8a0aa50a92ba2231f8b0a490629872143cca3d8148a282b143aa6c1e10464b36e537c2e3e105a87af162d721e2549e2bf7143f0a162ed9e2c5c6d6cc27910c9e2c30042ebafdc50b17a391560b1fdc585248314c3b62ecd10a4485b14158a1e0b0ea9875cc3c260a23058587a6d70a1c5c59d7882c2c2e16148b0eb985dcc2de609ab060d8266c3936aac4d8e2c7ffc148a980544a2855b418da156f05af858443df2e2c50fd487a9475e20b0b0b858522c3ae617730b79826ac1836099b0e4db3914299e28610457aab163ffeb2c50e8682b0cf1b5b2c586298588d9b7224b8f162c7ffdf98a14cf45a4a3343f98b1fff0457829243ffe0af10f12ad8e5cc729f456862b0115818a1e130511b36e415662ac5058e934ec119299990585875cc2f9609ab53a287433a18b1e65766885f2c2b62de10e062c314d808a09c51562934ec3aa59f458f4d8266c2b361d730bb9823cc3c160b7304658772de471a745862987ffc1586bd45045782bc43c4ae6390f32b0114138a2ac5269d93b6c3aa614890511856c417462429799c6f5163ffe1db10e62bb344115dad45852987ffc2da617df049f825cc2ada0a450fb487be5e43185458ab6a36e3f28b1fff056fb02143bbd99458fffa2514187ec945b792bc2e3128b1fff4c02ae0142ada1cf6c8a2c314c29c617f918ca705171b72e7b8c0a2c7ffc3d3e15ef0acf85a7c3c6e0b9f7e2273917db22e2b8c722c296c18b61e7b0a938cbd51cc2c858d322c215d2f09c6458fff87cdc183e0adf0f6f8577c3bbeb2456e30b0213148b09677fdc8559b648b40bf0acf87ebc2d3e1f694608872351889fc45c1dca31143c1a1e8d0e4fb70a48f52ac84c622c5ab5288a1d6f205f85ebb288b08f96e30858dc2bde1faf0b878267c3e2eb7850b0487da42f1ad045054f87eb5f531d04584e6bea6412e6f5f939fd7011618a61eb10ae2852243c161d730fa58272c2e3609f969f08ad836f0b28797d4c75e163ddefa98cbc2c30043ffe16410f20824443e22089104e485b9c3c2e1d970fcb8595c3cae83850b56a8e14186a40bed1c2c225d870b156d0aab60e179b0a17790fb487234fc86155705229c27b9b0bb5850f06ae3e42aadb585d2c28725c2aae1e8d5c7c696163f6adc2923d4ab214186a61f90aab825cc3ed21dad78c262616391ab8f8f8c2c279c2c8a1ef948c2c3044f3d1e1858529bd2e5830bf9b97fbc606162e2e0a3705d78307c3e3ef9b90a4f6ba174d0a1717051b8747c3e3e15ef4b42e36e42ada149ed342eb214126216e70eeb85cddb50b0ab70adb858dc56b6bcf9414285edc12e6098d0fb4a8a455422fce0e142c223571f182858eab85da5f7c20c5b052d8259da571ac85ee82b92143d921eb75a42c78dda90b98054a42c55b43f6de4858529bec1412e6f085056985b4c10ae159f0ab687da5f9f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b561ca8f7e4110617030fb5853adaec21d730479852ac18361f2b044d8bae5c36a149f435a82ddbc36bfd3504b9bbad43c1a150d70dc87da416dae6b4f75ac7da5e0321ef905b6ae1a414ee1c8d4a34b9ad769221f76d35ac75dc113e86b584b982db5e031bab5840082d742c12c8b50bf287f94102a0c15050aa1e54113e09730522b92d5896a0a61059a87da43df2c9d10ef7b8e542cca3af1392282c2c77026d04f25ac5ab4391adf78e25ac7da4391ab4910ef7b8e542a1a3af11ebc87cd3916bc3951efc8220c2e061d030fb5823ac29d60aeb0eb985dcc11e616f30f798782c3916158b04a5878ac18360a9b050587a2c2f160b4b0b3585dac16361f0b0b258226c15e63af1175c8f3c5066a149f04b9bc0642d5ad0990e9760cd73a6afd35ffbc87da42d5af298ce9ac25cdea6a1dad040088fc41491f53584c285a942b4a0b850ec2a44d34a6b08010524b38d4cca2a1350ad887ac417321681046485d543e6a0aa106268d013226b1dad0bc6ae8d3426b08010524999442b621eb10b408232412a21755501a738d6100215090e78897e42d0214950b4887cd5b7c21dcd057187533746b1f69780c87be43f5ab8690f978723410020c53521a8542439e208f151f0897e42d02149504a78e8a42d2209c16df0820e43aa6fd91134087e8c121a1d50d21ac2004149266510ad887ac42d0208c90baaa80d412a214a90be693c5c189a1f4f0a8687cd3406b0c534df082aa43aa61d130e8e8a934189a084d052687cd413460c32dbeac200414920c810a98874c42e62c3950bdb8f7e412e61f6b0475853ac3ae617730479829143c161fab0b358226d4baaf019062985ab43f5a66510e9b824d43a6a094d041685f343a9a1f330ee98db034bab6ef70e46b86e30babfa155cea7e7562adac284dceaea7542fca15ef41528527b53abf7950a81b815413de83b90b56a41542c12d66104ac87da56daa08650b328bae5af0a1fad054fb71a56cc20b2edb6ac2d7418a6d78504b987eb4153ef5f9059782bc43df2d5550b12a13543b4a3af1058585c2c3e16148b0eb985dcc11e616f3056582a6c2b9614cb0e4db136523221cbd576c827e4390a1e130ea99a7e593a21c9ec26af63542f9eb3a557dc7635617f2cf550ba78229418a60a5359e2af8c414b609670f698274c3aa61e136faa829853b21df55b488ad6843c16a6e904fc73d5616bad0c559e2b4d54d2221e0b04858542c3ae61773047987d2c1396086b0415827e589b29191055e85af55349d3558629bf5543ae61f4b04e5827e4f775fd5584008782c291215b11cb28548418a609c51a52bb0943aa5d555840082d7418a686550f528769475e20c69058585c2c3e16148b0eb985dcc11e616f30ff98782c12960acb054d8572c29961c9b626ca4644397aaed904fc872143c261d5334fcb1c442b2215b10ba0999430cabda550be7bce955f71da5585fcae15417ca14c50ee282f15f0aa174f5f188296c2e7609bb05bd85bec3b920bd90e68a142412f20859060482f6c2fb6083b0bcd8216c3cb60a7b0fcd8249da0a9f8558f12b431370ab09070e8382c1c2f360a5b0f2d82e6c3c4e1e7b682acc435d5a19055943c85e7bc0abd79541dcb02142d5a17ad5832b94159f2a9ae56edc87abb9f2b09856edca0843ef2bc39504f7b5e56113e09730ab6af3e43ed2ba60c3cac27bc113e0973780c85ab416da1d770fb4b2744391a0a45354b87e95c72b1def0a869e093872bfd9576ca60e563ddef0b8fecac3004148215c905f3a9913db2b0c010fffbb8542f6608650b328bae42e36089b0e4d875cc11e616f30f0587dcc2916b6950aa0824c43d920ae7046b852dc3d6e0bb70fdb87da53d2a16ad0ab6b718502899e95d74aaac143c6dae95ee3087be4148a1dad76f46da57b62a0c3544d8b71842d5ae8950fb4b2a55252a17b704ab87bbc3bbef0b8e54ac294c15a616d30bcb82add12319295fe4a8585c3a2e1e97052bb47a3f92b0a53664aad25429a61cd30adba2463992b083705d78307d4c31b495f24a8775c2e6ec9e8f24ac294d712aa6190a76873b57bc9b895852985d143e8ae4b8f44ac7ffc2fbe083f0acb822dc2ade161f056f830fd8e2a0b650a7285b9413ca58bf05b498ffc3a76173b0e7b85e6c14b615ad0bd38549cda520b5ee38ac7ffd040a1cf70b22b5013b62b1fff618a85f7c2b2e08b70f47855bc2c3e0adf0f4f830fd940a9944e18ac7da5da2a150f05478763d3a2bf26505877b4574a2a16170e8b87a5c2f2e0a5704ab87c5c2ada9a10d28ac5d75322a153d055b8567da20a093ecc8af0455c22a16ad40a2b19142ada17ad0f77b94159289e115e08287c7d8289c1158eeb85cdc2b6e17b70b1b855b599c1ee15840087ffd642a088104988775c106e1737045b82adc2b6eea157d0ac58dc131a17b70ab6ae3e3d42b0c356e3085edc2d5a097364f46c85618021fff500a855042d921ec9046b852dc3d6e0bb70fb4ad214186a40bf0fdb85ab412e61dad05abb57a42c8a0a3b0f1d854ec2f360a5b0aad8569c184e0a670e46875742aba71550529b378446f9a0158bae8294c3ffefbe50a9e82b4c2da61d8f0bef87da5c6ca0c35205fb9f94130aa7e4f3f2c76b58fc9a7e58e46a3d938fcb1c8d0f7ca4d93f7cb0a530fffb979429da1ced0f4b82a3c183e0adf0aef87da52bca0c35205f8777c2d5a09735ef2c79743f8e0c270bcd8296c17361e270f3d8219c148a9690caf2fe5142d3de5e58fffb73951eca098578f28583c3d1e084f535282c3c3ed2fee50b277c797e5ca1f6977728585c14aedee50f8b8255dfdcb09730ab6b77a3bdcb0c35388f9663bddcbbae540a2b52942d5a81850529b1b942e8a1f450577a52e38dcbf0b904b9bf995a3d1bae5861ab029535cbaae50577a869355cbeaa50ec2b1a943d5df2e58fff820fc2ade161f6b74830d43ffe0c3f4c0285db490fddce58fff87835fa22a36504c2a7d9509ca083f0ab78587dadd2168d67528317b09cb1f6904c687a35fecad4a50b56a0615e1ca0aef70c27c397e172) (ReplayFast.packedGroup 6 0xb694c16790b63ffe842d0608a60b3085b1fff541682d7c14da982d8e7ba5264115da82d84e687f652b9ad5cd1c5c85e6c17361d3b0fdd87bec148e1e270ad3b52642eba1fff062fa7945f5029bcd056d85b6c10b60a5b0efc82fec3cf609d91a7c92f7da8819bcdfd40830042eba9e51056d85b6ce0fe085b052d82eec188e14a70f53879ec10ce15d904eca5b043d0214d1052c82184cdd60898eae6c7ffdf39995cd8fff9e4942cce179b1c5cbe7363c1a9469317276737b09aa9cd052ba8133539b89cd0577a8133139baccd6e66830d5299a1fad7766827dc15eee7f578c685de43ef2d7617ef47bb3616ba0c5304ac82915759a084306218590c147e08dd0a6eabed43ef2b674dd66f8b35a59ac8b5592285de43ef23df95c34b7524119dd2cd8a6fb75251531e2cd8bd287e95cfeac3950a6f882154921dccd847cb9fd520ca0b9ed666c2db43ada94cd04cf82e7c11f2b9d4ca66c74fdfa32e7f4d266c7ffc3f061797048f858fc2fbeef4d0b7b823e5872a9f4d1efc87dac29d60aeb0eb9823cc2de61e0b0f8582bcd29321caecfa6f47e42b3def4d85b6824fb5e9b0a530fffaae35569a0ad30b698215c3d6e091f0b1f85f7db31a16f70bb4b5d8418228310d5a6c7ffdba9a1f370b478207c15be09df4106b66342ef214f70fb48311543f1dd4dd6a6a75363a1e0c4f43866b53618021fff64a685504159216c9061b852dc3b6e0bb76cc6a65343c6efca55e7c665363f6ed76104b9adfd3929b1fff592687f7c107e1d970ab78287c2c3ed98d0e7b82da4d9821645060887be59dd2c64d0bb287395fdd2a0d106248212414b68fb8e326c300468be3c2f052d83124109216db4bdc85aa413e292893cf46c93618021f697a26879043e2208910b2b8795d189a16090aab87be5aec2097348c2631371b1a09e6fa26c25643df2f84d0bf282ebc2a3e171f0f8fb0613f09bb98d4c26b6136163ea04ccc26c294d209a17450fa285dbc39de0aef725ca0e53209b804d6026a813611f2e7f4e026c298d9319804d8bae8294d2f1a0a630eb182d8c147eff7904b9af99509228d8d04fb65e37cfea1f797dc685b3d09921d9efdc6e6e353d1a88c96c7466e37fa3209736c746ae3610021fff0f808244415ce1de70b0b8745c3d2e15970bcb8295dcfea17790fbc87f9d731adfa90f8b636363ffed98d058b830dc3a1e081f050f8247c163e08f968ba6e636186a9804ecc6f7a350e1ac98d052287edb931bd18d05228555be31b14f90441b0e53a31b0a450eef8527cd982be8d0fb782bbd1971be8d8f1fbfde3bd1b08f9674667a36173e1f694464a01a39d1b0b5d062987ffd0e1aea8d6d4687e0c10860c430b2187e5c2d6efb0ced46f0e542a06aa8cf546c7b7d0419aa8d860087ffd851a1541056485b24296e1eb705dbbd833851b1fff4e4685f7c127e097365866723614a61fff7386b2c342f6615e504b9859cc18e6083f0ecb855bc2c3e1ed30b338259c2ace179b052d8796c14f60c5b0a93adc34186a3df9044187dac29d61d730479ae1a42f961f0b0a678ebc59ea2310d7b886dc363ffeaaf93e8287a7bce1b1fff061f8555d0729870d85c7ac063f61b176f0a8f828fc11ba14dd5b3a82f7b961b175d0529b94342a7a1f8305698215c3d6ec39556a28567c7bf21f6b0a7582bac3ae608f30b798782c3e160af36334872bbca1b175d052987ffd041a810d059e8734c3cae0bb7041f8df5c2f4e179b05cd874ec57821ef9188687234bebd810d860087ffdac1a1541056485b24296e16b761cabd837581a98050f1b758363ffea20d05ef8587d872ae20d1efc87dac29d60aeb0eb9823cc2de61e0b0f8582bcc3ffec6690457788363ffeec0cd106f9fd413928984c106c7ffc132e1f37056f8577dcfe9ec0dcc0287a7b581b3df90fdb87dac29d61ceb0575825cc148a1d730479873cc2de61e0b0f8585eac15e6b7f51e788ebc5201a16ad4a4c8275b201b1f690e46940fc10020a497db485634166ee9910eae85bb43b5a530761c8921f36feb0b570bb482db58bd1e7f58529a2bd429da1ced0f4b85cdc151e081f060f85b7c13bec3954af285c0c3a0608831efc8777c3ed608eb0a7582bac12e60a450eb985dcc11e616f30f058722c3c561fab048d82a6c3be61e8b0bc5859ac2ed60b1b0f858226c15e62eb96d7ab07d429ee176905b6b7bd43cb9c1f59e788ebc5adeab6f56f7ac7f1c184e179b052d82e6c3c4e1e7b74346dbd63ed21e5ceb7ac5ab43f5a949958248757d30d216a50ad2a94d3b5eb1e0d0a868217c3ed27fe53c2b62bd61002e2f505408543d25eba6a54e8a78bd616ba0c5367ba827742cc61e6304b18315c136e1cef0b8fabdd43b3e153f04b9ae3d43dee176905b6859153c22c6e8dc7ac29143ed21ef94d7485ab43f5adc61046fbcd2479e209350e9a855cc16e61d730bb987eac2cd61d4d0484820b35eeba6750a9f73dd610020a4968ba87c042a221d11058885c442c2e1d1705cb82405872acb750f8bbe75412adcb75861a8740c7bf2088304ab87dac11d614eb04b9875cc2ee608f30522852ac2f160b4b044dac5d42c121f690f7cb03a5f2ea0aa31d0e8ee241771f97586298723569221497058a859d4da0a08a34e348754b62eb7af7780c745d616ba0c5367da85b7410860c430b21872dc2ede151f046e853756cea0af7435a878fb6ceb1609633a8267c3c7ea6758ab6a86e38ceb0c350f1f825cc3ed2ca750f068543569220a5ee53ac2565e032afb50b5687eb42ebea4751e78ab1d43f460c1b3e21875cc17161d4b4b106b1d6134a0ba5043285995df6269110f05875cdb841a4758ab982dcc3ee61d730bb9823cc3c16158b04a58306c2f160b4b0f858d4152c423af104d282e9485ca1db9683282bc429121db177906bed7b972df68e7dac294d9b6a17450fa28775c3b5e0baf61cab76d57b6a3df90f7787dac29d60aeb0eb9823cc2de61e0b0f8582bcc75e23cf10fb4b92e42d5ad09904976f6d7434a1faeeedac55dc2ed21eef04b99cb3b9b6b85d5061aadf55756a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x156d0522ae6432f5baf4d0b56a1eb43bce9d4cc3d6c30043ffec6ad052087904122209c90ae482c5c3b2e1f97042b8595c3cae978561c28225de31a17030e818f7e42aae1f6b0475853ac15d60b6d0fd6875cc2ee608f30b798279c2d2e1e0b0e45878ac3f56091b054d877cc3d16178b0b3585dac16361f0b044d82bcdba923af14a4c8bae479e216a50ad282e154a6a1e0d0a868725c3df21f69338f71ab618021fff6156855042d921ec90573830dc296e16b70f5b876dc176e94850f1bab034817dc2adde5687b7c11f2820cde56c7ffd995a161f0e8f87c7d4099ccad8fffa9335295a0a63502687f7b295b1fff6ce682f7c107e15970ab78287c3ffe0959731687a7c917e1ef90fff830fc3ffe0c6d05c185db416be1cf70fff85845ec5ace2d0fbcb0e55f65a17b33c92a2914115efd4906178789415e2b9b95b1c7ecb63ffede2d2a5fb54b43d4a1da51d7882c2c2e161f0b0a45875cc2ee608f30b798252c159617eb05a58572c29961c9b55688296c2db6173b7dfc754b77c5a0c537f168789415e2dba54fa2b4315808a2b8905248288c3c260ab3058e823242e161f0b0bb9823cc2b9614cb39e87f8b63ffe08aedf16c7ffd7b49de2d8fff821942ccabda5175c738b63ffe8cd10a677d8b63ffe1fa97032a2d24fd81e62d8fff830d4d9820a450f7cae1a4299e1f7961ca8540c2e063df90fb5823ac29d60aeb0eb985dcc11e616f30f058252c29560c1b05a587c2c3e56089b05798bae5c85a) (ReplayFast.packedGroup 2 0x16ef04b9b3eb42e0608831efc87dac15d61d730b7987fcc3c16158b04a582b2c3c560af30fb4bc0643df216ad0fd6859b416da0a6f04bb8f3c55f5ae86d0ee7ac1b43c1a150d2d4b7a1b610021db1332887fe439e251a0d836c200417f21e2f0578999442b6216190b4085d543e6a0b150ac888c635f5b1d850f1773eb76da2f018c7d6c30d42dde)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa16d049885d242dce1f57045b82adc2b6ea04cd0b6c292418a61fff4bd687914128a1d45050b8785c17ae1e0f04d7856bc3cde096f0eb782dbc11de14ef04a4a3eb42f5e) (ReplayFast.packedGroup 0 0x20043ffe996d0540823a4141e150f054787a3c3b1e92f4ccb6c29243ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 120, 145, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h120, h145, h155, h169, h182, h193, h207]
      rfl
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
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b72 b77 b84 b91 b96 b103
