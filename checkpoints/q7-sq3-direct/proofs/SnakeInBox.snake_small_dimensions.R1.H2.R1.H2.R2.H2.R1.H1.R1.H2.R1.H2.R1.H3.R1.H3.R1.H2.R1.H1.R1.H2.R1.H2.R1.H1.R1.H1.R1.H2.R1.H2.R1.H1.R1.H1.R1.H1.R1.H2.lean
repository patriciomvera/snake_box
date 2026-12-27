import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 31337759301641)))) (.fork (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 103915996881045))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136616439954784637960077444)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 119311307415701)))) (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 122609976533143) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946225)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4456871) (leaf 4473255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38656098346)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 45639508545)))) (.fork (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 47116083781))) (.fork (leaf 5817021) (.fork (leaf 5833407) (leaf 48458424905))))) (.fork (.fork (.fork (leaf 48592659017) (leaf 5997267)) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x149e8fff2ef7a13141cbe074c03bc83c1d0f0c07890b725895824aa293d1ffe5de34232024dc0e580e9703af21d801d8e20ccb12b04954294219191ffe5d9e450f814440a240734073583a9c1dec0f5607ab81ec81ecc87b407b503db81ede5da307ada1ee919ac05286ed2217e82a0a850e06ab2355d1ab6866c066d819c419de0d1e0338013100a50c9d344ef8169416ae05b103d823b59237e5da802003569cbb5207a2447b827e943a0846e225f840cab4605288527a14200f44c2cf1e3742d493a70561029421ee916be050e81b35b7d42d2976691cbd6c62080284964527a3ffcbad8841104478251c0e700740474303a1c0e8c50b56850839d9b5aa05fc05fb054150e908d5646aba1ab11ab685b105ab819b019b60cde03388396d1cf68672067781a080d2c06a2067301a001a0e06a5033e019c087b291c5b7050401424b23ffcba9c84140234011a408d404a102510395c1d5c0ebe43b081d880ec80765282001d651d9c85b105ab81d290eb8b9034527a17e8b1c89505452f43d98527b75290fbc2966b1d70a4f47ff9750d0f8487c503e404f3ac4ac293d1ffe5bab2e9e218841f8cba91b12b0fff2dfa01f841f8e0e7f07b381f040a508fff04db172981f349700166583ffc0fc88fff05ad0301c0b6407d843b82293d088c527e1190a2768aa60d18e0527a3ffcb9685d18428403d39a4701e4a149e852847ff973a114ae0a5b08e2a25ec19ec8cf7433e233ed0cd80cdb066f019c41a340d5f06bb034781af4068c035d108511b0c06ce036c8379c0e484238053db73dcad0a3d3a092c85ce432323ffc11ee4d53260f17340804a8c9642f083298557a1d1520d48fa6a8ad172d8743c0a4f429421919191c8fff2e62228fc11ee527a28b9945edab4e51262861829edb9a00c964653019490f248526ab550495430a018d40cc285c1049d233dd0cf88cdb066f034780d188b42092c852847ff83d3986dcc2ad06c3029ed0dca06e8029201388094ad5980f25052847ffdcae8527a14a11ffe0530053305271a3700f4e61b730ab41b0c07241d0f15a1453dc293d0a508fff0f6c2143823f00f3b44ed154c10bf405fc05fb054151aac8d5743562356d0cd80cdb066f019c40ce40cef034101a580d440ce603400341c0d1206a5033e034380ce05c7c44c30e4210ee086d9658a8361886dc3d3a1ffe5c6a422205c190ee08d7e436132c541afe0d8607a7237380db206e5039201388593450c50f250496429423ffcb8a207d845ad81dc1962a0f4e463d90db9855a0d86212601b640e482c9a064335a1414f68a3704f7013d0094a848470d90a4f427097119238a4b1508df93471747cc3d40295030dab5ac3ffc0ee08a4f429423ffc1e7689da2a98217e817ec2cd146ab2355d0d5889860222019b019b60cde034b034dc0d620d07034481a781af4067c068701a680d70149c07ff81e490a509ca82e0c214d80a702c9a60f7a1c951b0c06c403710389c7d681382092a8496429436fe90b085c0042a31569c13340a362ad525a4114f684b106c3012e4127486e5037408c8116dc04e20272a226e05943ffc7ce40fa64453822fd08ad5fde1ffe253b07d3216180a8c445d7cd90a4f6d5c8293db5200a4f6df621ee450ed6256149e85286dd716ef50ac25bad466b02d5cb7c20ee7146458958527a14a10b9c8646428716f4d0c0c0c0e030401f940ba005d103cf2276abf04293db7925bcb2b783447513b4150561ec879c87dbb0f665a04293d173c8c8e452f0297cb12ad530431281898189c0fb74a90beb1addd16255a5223e7e149e84ec04ed03cd90a5084c402c5011180f401700078d348ea892416c40fd21d78b12b0fff030281d081f0e07e603f127370149e877254850293daa60db7e6d6a817f017ec150547e7b67201aac8d5743562356d16ae066c066d833780ce207da4339033bc0d0406960351033980d000d070352819f00ce043d9658a846fc0a540509ad894f060f9d052845cf232391ffe5a972d93a1770177406050328019441d0e076207c381f980fc4da8303b92261cb6ca07ce42228293d521549c6080084954527a14a10c8cdad50c9d83f3d08880cd604ef94d3d0b08058903ea2a59caa60ca5f21f7017e817ec150546ab2355d0d588d5a46ada19b019b60cde066f819c40d4406b1068381a241af4067c068701a840ce00f3e430a830f909c20c17064b229182d2489d6494f01164081889ae449d2105811be4d5f058b81f69909e9e8b46bd052847ff96c651d760f0607bf83ee91f7c58eb6d41813b01dbea4d2050dce87ad8b23be80f15686a08028496429423ffcb5fc84140250012841d5c0ebe43b201d94b506074a44c396c100eb2d2139c3305284767264ec19ac58994276498c829423ffcb5a80fc607e381d001ece07c103e116a0c0ee089860f6c22878088809df243296b910a6c05382436107bd0928892746c3073666c9c1005092c9e444f320775c1b0c04944493a1b3886325ad644b7011f887949fca9b1e125ab504293e08028496429421310b5868826044b811300e8c0e8e2d62212200e9091f80c9d8335a83ad6a3872dc14a113be5abb429f03d680f880f8f03e4506b8527b6add1f1c20fab12b0496464736ab9144e051407b581ee00f723e69aa5f1700029422e79191cdaa0431081894189c07e52702a3358a64a3e9d2d470ee78527b625513b40531052f03cfc0a509d78466b47e78527a3ffc111e0e57072f039fd0e84074511cb58958527a3ffcb5068738075703be81efe07c147c383e3841f55fd62e016a0213b60bfbaa610a4f429423ffcb4ac84ec04ed169c90e600e9a077b83c180f088f0f078b499d879f014a11ffe5a6b475d83ee909893a1e1ffe079e079da3a7c1cce05286d3023d680f9007ca466b49a0824b214a1191cd52f466b1695d144e051403dccd7a83d049d782e7219191ffe5a1a2d24169290c0a06060607018201d0c0761b3fd553042fd5a4783ef58eb8200a12591ffe5a3a420a011a008d2046a0250012841d7c876203b2d93b87ff968d10fc48fcf42942335ad0cc14a1191c8fff2d0eb68650a780cd603348333c1f8e074007b381f080ca48e46439221c951afe0d86036201b800d840e276f230fff03f221d22a97c3c3a4e8c1005092c8fff2ceb21610b41084140234011a408d404a00250812881d7c876103b101d96c9ec17390c8c8fff2cee163acb3f086060607018201d0c0f6b03e201f940ba005d12bf007e1824b23ffcaa6085fa2cf8225180e808e8e9c0f0fff2cef03f1c1ece07c22c87a5415159c0d5643562356d0cd80cde0338833bc0cf8067008e2d924ac4aa161ac7342e79191c85dc032803a1c0b0d4d3a173c8c8e47ff965fd0bb806050328019441d0e076203f1354c10bf459c348e2a19f119bc06ac0a82d34ea8a881f392a0a85fc05fb02fec1aac8d5743562356d0cd80cdb066f019c40ce40cef034101a580d440ce603400341c0d1206a5033e019c0237e59914527a14a113be058903ea319700fb4c7bf4295014201e9e8c7b0322238f90e428d7f0362035f81b8c170604dfaf9ac79f414a1098809df142101911b30e47c803ed231ec8d5a3d3e149e852a0284814201e9e8c7b02d415ad43ed42e79191c8fff2c75965251776062606270327c1d1c076503f283f1d39aed530471f21c851afe06c406bf036bc1bb60dc6084e16538b2c6856115984e19829423e7d2a0a8d5646aba356d0cd80cdb03388277c2e0c0cef034b01a240ce03e4d08df81f598cb80fb7672847bf88e2a19f119bc06ac0a82d8e68200a12591ffe5939420a011a008d2046a0250012841d7c87612a98217e8b1c84f600eb30fff2c8701f840e800f6703e1154c10bf4590f4a82a35590d588d5b4336033780ce20cef033e019c0238a11bf029423ffc13be591623e401f61b23846ad1e9d3b11063d85c180c888e3e5f3f07218527a3ffc0a100f4e5d8885c188498f3061fff6396080284966c4aa2098112e044c04a303a18a16ad0874200215842a0a8d5646ad2356d9c0e866c066f819c4930c8589034b01a880d420670062781cf1237e465c058b816a00a8c0568606c059087ff839f81d760fba47dfd895a9138f9fa7b00f9a8527a14a10ac205fc05fb02fec2a0a8ece46ab2355d0d588d5a46ada33580a1c066c066d8337819be06710339033bc0d0406960351033980d000d070352819f00d4206702c4ca46fc238a58bb42d282d5c962a43d42b63075c8294362d90b0804c404efd8ae82942131013be58ae6039816240eb8c65c1d6d0a4f6c52214200ea2d85a1c20236181bce0724247f49908200212558f900b1703ae3014c17368b6b02d40c92c81febb320a50874a44c3816c647bc12590a508c8e6c2522d9c0b68073e075d01e081efe07c007dd83ef8aa60d3e842fe02fd817f6150543f0235591aae86ac46ada33580a1c066c066d833780ce20672067781a080d2c06a2067301a001a0e06a5033e019c00b0c5866076fa261c0b625862172f11bf08e296148b0b8870e470fa35fc1b0c0d7e038948448294213105cbc2e790e1c8e1f46bf836180e24072020cbbcbb8527a169416ae4b1521ea03ebd89bc852aad6b04006c22a205c0ef85228a8ef052842e721919b03885d4031103118188e064803a203b180f700f8f02e9160781f3c87e8466b160b81dcc898702d88287a4c3c14a10a1c052842620277c909a85a505ab8edb91f6c85fa2c1095a361f3446fd0ac80565904707e845afcd21820021255afea8409022481128112c0e6a03a081010aa60d80c039d23a3d16be058a9c0f0a4f429422fd82a0a8bfb0747a355d19ac0cdb02870341c0d12069e24d022d5c1ccc8e7a6bfba30d82e9e91fd09d50615055785818294217390c8cd79345d381818181c0608075f83dac0f8805d002e895f800ee2898707e7233580b620a1e1e8d47b8abee03e6d1f9c8b5f9aa1052842b083f3919ac04c402c3014a1136c050e24e9a1e7913be05a505ab8e9dd0fb285fa2bdc046fcaf840c3e4358abfc50cd80d0603443a3e8527a14b00a600a66186d085c119de866c0aae21525f364293d19ae8cda4337219c10cd80cdb066f019c419de06b1068381a240cf80d5b0a8fae8f8238a052c16a5a13a50868529344d3026fd13ee08f7037021b85091c8d7f0360823580dd206ec02788a7561e4412590a508c8e6bb42289c0a280ea603d603d68aa6085fa2bb735dbd2a0a8f7646ab21ab11ab6850e066b019b019bc06710677819f00ce011c508df814a109883e6944ef8169414f6cb1321568f46a92207ae829423b5d130e052847bb233599e5c14a1ac8a85612b3815c8cae5055304a82a2fec17ec0d5646aba1ab11ab6866c066d833780ce2069603588341c0d12069e06bd034380d3406b8033805270ae9087ca6b928edaab61214a119ac0586297b15cd093a68b5702d883b790ed48aaf0200215a10a8c05491f39010310c2a04580b030528421a0934893a689df05ab816c41dbc876a4c9e2162488ba1dba0a50876c43e4a33580b63274e08008a4f429421739ade0853e053f029fc0a8005412aa3a17e80f928cd6028715c14adfe843405670131013be570607bd354c914cc11c555f1233d9209aaca20b12c8820b4a056605a7938090f7cc85e80e749d345ab81ef9092a858602b421a591a5c866c066d833d80d482b6e46a30c87d5b8c293d0a50d53042fd0541517f605fc05fb035591aae86ac46ada19b019b60cde0338819c819de0682034b01a8819cc0680068381a240d4a067c068701ae00ce011c50a4e046fcad8687ca466b1274d0b4a0b57258990f501efcc4de42950161ab5ad5afc9c0aa4d202d2cb3f829423358ad7252f602002474c24ac293d141c052a0284569d820021255ad4e21d06b4e011b811b404d50206224e9156c0568421722c6ca8ac1001122c08f60a812103109980549020f215a1166cb1fea5ed5a520800849550e8211b811b4040c449d222b8a3ac14a1098849d344ef82d5cad0607a6615690db91b0c06d9071b81c901cac5565429435604647559d5122c3cf80a8121298332e0f2e615690db91b0c06d9071b81c901cad436e0800849550e8211b811b508f20800849542942205808ca0466046781d58aa6087664a82a33581aac8d574356219b019b60cde0287033bc0d4406a5035c1592993a6864642d282d5c43a08eb742b201594163c8b3a42ce21641197e06542109052843a4acdc8130e220690b9563743ab01d610a508766466b02d7c0a1c4e19564021b0944ae0d86036cc871ab1a21ef1a4281f2a0a50d54e42fd155881eee4d7c42d29558dac54850e0fa1052844db01310149e85286b0ca19940a600a660a4e342d916ae09df07cbb16d178b852920f490a4f4294217390c8cd0b6466b02d5c1f2ed58f2acf01e9111ee16172ad4a28f80a6855d4452d8471519ec8cf7433e233e919f6866c066d8337819be06710677834680d4406b106bb034780d3c066e034601a801a6c06ba260f100950bc405e105e31315809e01b10427f218d4192caabd07cb216241e6c840044d38185408188c3e4237087410b2084340d33016646ed68456252104f2079b21739a2f6d0c328dc156f442e08cef433c219e50cd80cdb066f034580d1c0d460693813c0983c402542f102f1a926c10d0ab6c866c067b0855d096255aa0f210cef03488123908dc1586421301e410a34aac36ad5232981b0c745613350ae60a50a0f743792379d0de88d7f06c301b101afc071203714026aacd8585c862c1e420a508a6a0292d5978229133c86473564caae6d590714b0c8e61b7355f51b0c9042149e85284647214200f4889df215690db91b0c06d9071b81c901cac556642928194918b45573421e05c191afc8d7f0370038f8190c8501063d0e8704ddc2e7984980c864280831e80a00050204dfa1b811afe0ddb038904acdb1bc14a114f68a37a1b714cc0fa1555026be340a80b4a0b56294b214a19f9a04c402c515548a7784d6302942277c088d3156141c4d637adf4f6045af87c98294354c11eee87c945af816280988f65a1eee87c942942335893a685a505ab816c40f7c876c429421310aa700f7a458719438527a16246646853002c3059883ccc3de9161cb206aa5d54a61eed34360802849642088251c1cbf44c6080284964527a14a11ffe544f433281998199c05300533052711adc8d6f435c21ae90cd80cdb066f019c419de06b1034001a780d4a06b6033701ab019f654f6420a0119009440e5703a603af90ec40765076721310a9fa85a505af8edba89cd53ec9fee1d660a50bb6e44ef814380b5126320a50d4a042b090f1476dc85a52a6021310a9d054e303b303a3c1eec07e09a1b0c8e4328019440e84076094bf54e15973be4f86473536ca9b08c9e064f83b1e52fc1d581eb407c0942b54d5475303aea43c412590a508c8e6a621285516ce05b405cba1c391c3e8d7f06c3035f80e2406e2039001439f72c1259191c8a27028a3e69829423ffc0fc40fc7073f81d781ece07c207dd01f91a94a8a6b0537814e814ee390844c30e4741b5e86d943b8235fc1b0c0b4f071f0389c4ade1f620a508fff27ba01dc1143d3da60a508fff2a3e81f881f8e0e7f03af03c1c1ece07c207dd03e690fc8d14267b02169416b409b603ec264dca37009df02230301c1e9cd28627c9b0ab4714a8d86036701b64743c0a7b60d6ad53829421310a8ec877c03c101e18a6083beea8da8e6a073781cf80e8407450747a1ce916bef65e173cd46742ee01d800f9ccfb81f9f545a2a2e21694a272d13005af82d580f9407e907bb13f3689fd3ecd0f9144ea1d4c0756075d03b1c0ecc875845af81628a08652952701bc9f820023ffca876840a023203a980eac0eba03af21d801d8e543f03ac216280ecc8b5f9c0f052842b08edb9a5301d9a08028496429423ffca84a84140250812880e980ebe43b101d940988504442b08e40d1d9c85a5066b016a00e948a1e91ef052845cf232391ffe540442ee019400ca2074203c301f890988534e42942158472068fcf42d2814380b50052843b93503413bf4d3e0b08058903ea299d88808269c02942277c08893c16092c8528464723ffca7ce8b6702da01e080f800fba47df81310a7d085611c81a1f810b4a0cd605cba1c391c3e8d7f06c3035f80e2406e20390064ddf72d45143e64293d0a508fff29c714d91141c0a5f29ec21de81e0e8789291403bed098853cf1e2f052869d821310a79a8e6a03a28b5640e748e8f466b02d7e4c754ef8a272d20942d2941a8092c8c8e69e12289c0a2807b99a5905286686a3358a64d21e60ac251f529dd21ee69224293d0a50d22042841489c0f5487e904ef81118a4752d421ffe0fc7073f83d9c0f84486142b08293d0a508fff03f233d810b4a05b205ad01dc10fb0850807a72277c088c0c072075348b0a50c4da62948036180d9c539007d3306b6436c16144d393d461ffe05841f2794d35141c536829c083f1c1ece07c22430a1620a4783e9a0a5084c402c501624a6d6d20942d2941a8a6ee87b9a0e905286686a3358a6e288be2992c80ca9b781f5a4d0414a18808269c04efce8987cb310104d39418e1ffe0f0769140162877dd4d811d2c077a03c35337a9ae21d581eb407c5a66f0528464723ffca69ad212432881f891f9e84c429a72277c0a1c05a819fd8772a8a887cea97a94c04a69084c5072f523f824b214a1191c8fff299ba289c0a28077a03d603d681ece87b907bb3484909880cd602d2b3c887ff94b710a5084c42997214f80ef807c8297c07ca829434c890f120f8e03f4b484919ac05a51f24214a10a1c51f42e0d0400698b2102008123e4f69092cb9d0ac252952821839e9169c396a0a5085ce6985a17580f928cd624e9a16940b620b5f197e076c829434c188818510e26aa4d0d82b094c0da4863c5ea27485a5a4250400429423ffc08140816075301d791d8e07666909233580b4b274e08008fff02c20f93ca5d6840a074b83a980ebc858aa53f52e94262d23f87ff94b810ef407ac07ad03d9d0f72521242d2d074829434b7509894b561ffe0fc7078381f040f844861690921586914c10010a5085ce42c501624881852bc2909214f814fc0a7f02a0015041f1c07c947bba2b3d19ac069644ef814387468066c1640a48803b6414a10b4a52b747c7135503e4c14a19a1a8cd6283514ab0a5408b9e464721894189c49de1dcf0528695023e7d0fac8b4f1e6b9101013be050e2742ab93990e05c1a90f335de08008528440b01d581d8e07666883a33580b4b21e2088d497a16ac3ed89c3340e6080142cf0f210b5f0fd306f246f3a1bd11afe0d860362035f80dc40d9e0b9a08c7829423ffca50484c41f8f052847ff949f909883eea0a508fff2899213107b3c293d1ffe0b5a292121f619b2a88f7051f946e28dac32391ffe5269464723ffc0c9c0f6f292f0fc7a932219401ed407e242d85003a93121eca917c3ffc9c3285b002d907e4a92ca16c0a4a2525529274e1987738396c0e9452140ee9049644a38396d0b6138660e720eaf03e4523e87dfd22f8527a1919147e08f70adb2ebd114ce846e031acbf0a8150f7682b0cfc7a8a2947fd0b4b383e1df527469abc85b01db54404134e4fb18294214f2893c14a109dc0a360b7d903a91b0c06e503740379e14dc3ffc1d7650081f750528429e103bd64d416967b0415861e2c14a1173c8cd605af94851177651d739af052845cf344fd19ac0b5f290a22eec39ae8ee7670ca38f92076867ea28d40aa111c1d2a1ffe51ff42b094804a418b9031d7d0fff2904ae40c3af43ffc93a2390303f103f1c1ece07c207dd486187ff8e40c73fc3ffca3ec8e5e073781cf81cfe8742039d33f1c747c26da8f9c1f2282ed21c0e6bc3ffca3d68464074b83a980eac0eba282b075e829422e79191c8fff24e8944e5a3aa8bbb0312818980c9c0c9e03b283f1d0fd28c0702870335816be0c86670cb064c71f410051ffe513028e7210501d7c8762a0830fff28e521f090f8b41760a508fff28a8946980fc88f762686a93480b142cc845ab0111813be4cc36621332640a50850ca36d0d6e5e2e2172a8920796824aa293d0c8c88de2102212390a300a2f0677a32590cd80635030a033d80d7906ba149e852847ff8301c0a1c4f60689f22d7c16b40f6703ec2111813be5193425e0295c12f60f3b47ffd17487ff83ceda2b4390828c6b449964d414a11ffe518007a7303a9855a0d8603670e87814f6c1ad07d32161679ec293d11ee0a3f28b2145d8149e8a67610221a4908dcf6961ffe50c328b48792835e235e91af6866c066d8337819de0cda068b8347e66243ffc39501c5907d321855f21c293d0c8c88de2102212390a300cef4336035b80d79441a1ffe0daf436ca35fc1b0c06e0071385ba9740c26fe0a508c8e47ff819440fc48fcf466b02d7c0a1c04c404efc9f685afcd5e87ff83ee9a0541f821ffe513e03f22b322686c3ffc9ec0cf6205af8770a6af4d7e87ff83e690f7807ce03e601d641f3f44569b4ce4221d0f42d61ffe0ebb03e003ee90fbc0fbf03f03447576dd40aa200e872466d207258294228d8133416ea46c3138ad2c8c5806149eb90303de01f380f98077e039d08f589af8d10e42c2016241f2cc404134e504982d2944290f6839031eb70a4f68822276a882cedb83ac5357c64b4edb879b414a176dc075803de01eb80efc0f9b039d142dd09880b1a287b03e5d16af2d1e0b304b47424b2293d0a508c8e466b0c871141c050803d22277c86dc8d86036c8379c1c360e1f071b81c901cac50db449d828dc14f685250c978652824b214a1173c8c8e4617012950a480a7b428e019490b8a0c77033221859175e0be705f704438190c84f4027b0faec503c12599e3814a2149e8646446d01464091c8cef4336034580d1c0d6e02780f414889c53325a3c3dda5a3c1005092c8fff020902098111e08970226025180e580e6b03a023a180e8c0e8e285021694a144856172070e7645af874882943423909d804c42849216281cecb90343a4233580a1c27f24222016a072dcbffc0a50874842873749a844a16100b0c0e7642234e00a8421421839e53fe073b41d210b13381e0a508571220209a70a09285611555a1d2119ac04c402d4014a11cb68a1e08fc011113f9412590a508c8e68362289c0a280f76466b4d79829433552702c14a10e720eaf07ad01f000f904d540f95505b439c83abc0f8a07c803de3357916be1f2aa0928464039603a981d740760076381d6138024e1960c321d990a508cd602c5013107d923d947953049667f3940fd094407622820875982d80111670cd3d8116be3b3a0a508c8e6804a3358a0648650032883a1c0f9c8b5f026205c0013bf3bea092cd02d44a3839d916bf3fe2a0528fbf03e622d7e6bf540909c5e4d78671c211187cfc14a10b4a0b5f05ab853311f3e07ae20e683e5d238a4fe902870277ca00c970646bf21b151afe06c6037901c5421104f3d4527a14200f48c2cb0f214ff60fa10edf42d84d7e82942131013bf3cea0a50ce2f27fda1dc9130e044502c505c02713d35e19c3284451dcf0e8e02234e0f829421d201f9e07e003f483dd89af085a5166424714098809df02234f198527a142a784c293d0a5c05300533052711adc8d6f43360336c19de0680034f01a940d6c4fcc076701d201f9e07e003f481f411eec4fb342d282d585990cb620fb9049667e3212880ec4075945afcf608200212559f700e7627d9a169416ae14cc5c8483e5d5a96bc5c18da0c7702064125916be4fb344a383a1e7b0538bc9c63297e149e8fff03f103f1c0e80075e075f01e101ece07c207dd01f919ebe866502980299829388d6e46b7a19b019b60cef034001a780d4a06b627b933dd10ac20446020021255092c852847ff938d90b4a0b5a1c8481f615a96bc5c0c9b8277c180e0f4e615690db91b0c06d91c840e87814f685240252a1298127484790247220bc636810321ffe48b01f35052847ff81dc1143c098627b103e69752085a502220277c3bae1e4124328e85483e829ee0ac205b202234e1987ff921850ac24f5903b8216ca79dc471423f0044607ff938fd0b4a0b5a03ec214a19e9c853a83cd0a4f47ff93cf9141c050807a730db9180e4da606c310ab40dca06e803920b26885361e4a9e122ff25e5e2ff18222ce3f829433c4d238a3b6e278ca2d7c19ac0b5707cf83cd91f2ebd4946b3233780cf24f2827848f2f16a5c1259149e8528428401e9186dc8d86036c81b940dd004e203c830c59146c099a85a107d06661a1fa416ac058a27864f0aa78701dd1599087e902d84b3f85af8aaaca6641f410fd32e3e9884a1661d3b0858e2f1c2d7c7e7c2e79191cce3f6744a2edc0ca00651064d13be00f9ccd0d42942335a4fb4293d0a5085611555b381519ac4ecc452f814a814b405a821f70bfc9583006b14359235990cd80cdb066f015180d1006a906b581af00d3806902767210010c8c8f3e430a936000818ce8d064b31da08e109d0f23c90237c089cfd0209e409b6142d05a8024aa1259149e877261f70bfc94a6843f5058d01ac50d64866c066d815180b4c0cee0344034581abc06bc068d81a700d5c0d7703ed23cf90c2a4e9b07a7a31ec090409274e74a369d0dac893b0253035fc0d881d0d049d235f81b8c0c8742910f3d8881289ea137504004527a191913ee0a3f26c0010319d1a0c9651acb1d0c08e247084e87a30e860b816d87794475a0ad305286742a1f8119aca0ba0a508b9e4647338e10ac22aab67231381519ac465a431281898189c1cd75f4e838f90e428ee746bf81b10238a0b4f06bf036bc1bb60dc607dbabfc987ea06b143592359d0cd80cdb066f81a180d10069c034a139400f408495424b214a10c2a3d6503d4b02d8127484a60252a14900908141208028a4f4295014200f5287a0430a8f3d81374be060a0b0496429423239144e051403dc8f9a07bb43ffc0fc40fc707b383ee890c285619c6d4d7e670c8f9f87ff81f881f8e0fba27078f9a83ef03efe6bf43ffc1ece87b603dccd7e8200a12590d9c06d93095052843b92277c1e4ec1b746d3a1b551afe0d8603670231d118c961a0229328a864723ffc9c1e8c9f074701d941f8e852842c501311f2443ffc9b584e00450f83a9c1ecc8f6e03dd214a10a1d378e0e9007669a1b3d940e930eae24c787c98527a47e09bea89da0eb82399c0a508798026203a7c2e00fa2e0802849666f12225c0898081b0b80137a99bb28d86036704618230a36690d9c8d7f06c301c489b6b36f29aa214a21ffe4ddc075f03d9c2e004d8e3db1049666bf212866eb41b881bee0e27837b05284262014a11d9c8cd6029421438173cacb64aee836181c3e072408a222e69180e130342b722b792b4c0e3e44dfa13811afe05f902f62ffb9e3082e791bdc0df70b7522b790bd8155a173c86e206fb8389c78c2056e456f226fd0aa0f18a1ffe4da942c50ebea6d083ffc0b141f920db286da46c301b101c4f03a208028496429433669112e089a02873ede87ff9365d0b143d9e0b1419379b1d08f705a74d058361036fc0dc40e277cef43d2094b052846038277c90ca390825f40b268191cba1e17fbb09300c8a8644462d1f49822c0269c4ebd35f19aa01f329af0cd500f5d0528426233c8a6a8014a149a44d65453b014f0200e8e46439221c951afe0d86036201b801b9c06c2071381b982e0d35860a50850c9ac505fa9a1f161790b904e214ea0790831abe848200a2e791ffe0542054303d680f8007c2429421311e4b4335a4e9d3158983c17fa19ad263e9a564d4a56aa816289a3485719a914d48669105288b800fb55092c852846472289c0a2a0516024f024fc0c982d5502620162813be2b3146c301b280d9806ce037401c64118c88c74200a22dd1034288108ab3e691eed049642942323916ce05b40262016289a32cd1f172d0b0f832307b807df4d1d838726e15e30d34282944bb3111b454a6834e3d7e0a50844602c50277c832c870e470fa35fc1b0c0d7e94cd4d0942d281fa40f940fcf95f3050c7dab05284262047e099b61e86080084954527a191911bc048e4677a19e10cf2866c066d8337819ec0cff068301a381aac0d6e067f0346c0d2a0d4606bb8349c2a563d0a266f214a40a420520262b032591274bc7705b7818a47a248592441b8a9b824aa293d9812191a149e8a3f264513315998688f7046f10811091c8a2f028c033bd0cf0867943360336c19bc0cf606b70346c1a4e3d0a3cad4cbd994d04f0995507e903e503f3c0fa087dc45ab4af886b7235bd0d70866c066d8337819de0d1e033701a3009e007e903e503f3c0fa0caf845ab132a911ee1f720800848e4d88211b8aafc1fa40f940fcf03e832be116ac058a03ee223dc993084340294226da5f5cf4d4803c293d2ab2091f4677a19e10cf2866c066d833781a2c068e06a30349c97f8299e149e852842e72191914b611c544bd8917419ec8cf7433e233ed0cd80cdb066f019c40fd207ca07e781f411a3406b106bb034780d1806ba022312be116ac058a03ee3309111ee061c260f02eb998ac04f002860444d3620a2d104d303259137eaabd037021b891f5c8d7f06c3035fa0db42379f3d412590f54bd6f2075236180d9c06d906f38385c1c360e1f039202319118e900725caa24ec095c192f81db0a4f65c79306d14ae11c5467b233dd0cf88cfb43360336c19bc06710358834780d5806ba261201ea97ade40ea46c301b380db20de7070b8386c1c3e07240803c28982e7223dc32bc87a1660f056705d7417390bdc063613fd4ba4447b92fbc2ab2091f4677a19e10cf2866c066d8337819ec0d160347035b81a8c0d27260107a18533a40e42ea28a2f064b2faf47a2024ea149e864665bc228fc14cec86f02e7219192ac884f00adb217b82226846e05d728b44153405e2171b0c96829432e2978b805fa028612f89200e87244392a36180d880e2710a716ea8200a293d173c87a1451f92ed497a88d86036101b881c4e16ea44dfa267984041259149e8528436601b381bce08c6422b12f0508dc15864adb210980cd806920533a28b814f684b9116f04954247233bd0cf2866c066f033d80d0c068806938c7f433028f06149e8646446f0123984088cef433ca14600cd80cde064b2349c45a20a4f451f908112072fa720f54bd6f2075236180d9c06d906f38385c1c3e072404632231d200e4b9542290796824b214a1094a8524025d10a0053dc293d141c050803d5303c2152c293d0a50cb7e453b0401d0e48b4a206c303eb90d843d5021f3bcbc8527b2d490a1008f71e2e01e85149e8a3f25b6043690d628d664336033780cf2048e423702378adb4293d0c8c8d565ff1a19b00d2406b10533a41f8195c325a149e85284332814c014cc149c62da21ae108680cde0337085980988058a04ef8f1700f54bd6f2123103a91b0c06ce06f38385c1c360e1f0392428983e829348967e949c435c233780d58150572070a4f42942191975208bfb0a82a2fd813be0d5646aba1ab11ab6866c066d833780ce20cef03588341c0d120d7a033e034380d70067003d0b2c49161c0615061f2305c09c20c96452305a49253c09ae658a81dd10b5807dc5168be8388e2846fc95f4293e1f5c85890527a14a196088434022205c190ee886c248e2836180e48100795fb0a4f42942d288200e193c48e2846fc0a1842ce03d5214221fe49348149ecad3657a214ca579d297c95b68a0e257708bf47a9912f6149e852844470b2010ee88d7e4361214201afe0d8603d5237380de406d9037281c900f2c90070277429ba56aab2010d8a86c6038a8f1865324f6750bf529920fa09d78252f814a1959089df0b8321b091b0c07240803ca6782942277c0b0c0a4f6556841791b0c06c2036401b540dc406f903840389c94fa8a0e052f91211200ead4a1a5101dd11f5c8508254921ea90bf4f54694be0a4f4294216241f5cca7d45070297c13be44844803a39191c8e87244392a35fc0d820d860362036380dc006f8070781b081c4e4a9242fd37908527a99d84d3843f51ea0af40985a606b143ba219b0237e0b4f1ecfa14201abc0d6b2058818e40f428615204bc0bd82942277c94f03d415f13ca698294217e894d48a760803a39190e48872546bf836180d8806e00713929a0270414a10a1912127d681e5a0a1912f60802ca39173d052842c50277c0802ca3d173d04014527a14a1173c86650333033380a60149c46b7235bd0d7086ba43360336c19bc0671035881ad80cdc06ac067d928541f9e07e903e51289009884a3642fd054140fa089df02c50111820bc8d86036101b881bee0e2778e30528651801f4113be44bd64ef993b82c5047e0897a8446082f236180d840df7207e0f63d7adec87b0f43052842c20131023f04a1c650eb03e9e9a416183e8416180fa09c5a46c301b081bee40fc7a690b9e64f6a2edc0bb805284287014a1098809df24fb01f392a0a390364ef81dc90888191c42c201624163407d442d301f691e7cc87b031c03d3d8e108c7b024101298e74c1005180e058a02230415d1b0c06c20371037ddf20414a1173c8c8e64e9a2eec0c4a0c4e0262127781dce850e04ef8bfe81f3e91bf93a90528450f0735d1c7c8d7f06bf09245f4ec14a10988156e901905a85c130528428749a08200a14a1173c8fff02640132409940730074d03bdc1e0c0784478783c58103e499e42fd126c40f188cd60287126e0795409bb5f5ac87182d282d7c0b620b5703bf21da190f41e06141c078c4527a14a119ac49a042d882d5c0ed0850803bc2277c137686e046bf8376c1c8cd9260a5084c491794994933524d203c62335a4cac1e310a508cd602870934813bf1fba0b4a078c45af8e40c3bf455dc8a24934823f0374990190401424b211a008d227e70e953cc290b90a4f64ae213b013b40531052f0934892c2440c079f8399c0a50c9784757495d873301005092c9937203991f9d08d00469023501d840eb2875c43a72e1b40b12074a475b22d3c62f085fa0322aa755219838fe0a508e6b075383db80a1d20320a50c951473583a9c0ef20f5607b7013100a1c052844efc4dd8200214a18818494842048223c1cae0744243a073a82002293d0a5085ce64712283814be4935453f029fc0a800541039c01d541d5c0f8603e3013100b12b20691de0528648f23a181cec84c404ef89fc908880e5b648fa541517ec0d5743562336c19bc0d070344834381cce861589bf05a876dd0528648c21d840988485c44ef0f268527a934880e648f9647ba14200802849642942162490f289df0234011a408d4075c475b21d45169e384058bc236180bf40de7039201915709c0e3f5c2fa1b040dd8c3420a50875991b90401424b214a190f289df0234011a470da1d2a0a5085ce432321888188c0c47032401d181d8c076402e90131013bf21360a50c8db43a301d900988193704efc85c8200214a10b9cc8c8453f029fc0a800541039c01d541d5c0f860403820380988058907bd214388fe8293e0a50c8c3474301d8490e83e6e0a50c8781269122ec0eb20e7602870277e40641005092c8528644d2226813be050e13f9211101cb6c8af02d43a9082fd054150c8a8d564356238fd0cd80cde036081ac40d700dcf0a4e0399d0a508615061f218240e648a3604cd09cf8200a1259149e8528643ca11a008d2058904ef814381d6cb86d203989fc90e94875c421a02d3c64ea950546ab21ab11ab6a3884336033780ce2097b0677819f00ce1137a0c2b1c2687b2541690e614a20a508464039601d610988050e04efc569884e480c91570d7e9e84240e48de4e87853dc14a11b4e86d546bf836181c8c0de772150db6517821b180e4cb26a1ffe0f9a60f41ed88294214e9f69c17390c8cc4bd6406217500baa062206230311c0c90074407630174a426c2a5c16dc1646561c0f9e642101f550b123b5450cb0b24c1b0c06e203903ee58587010011e7ec39d0773216a07a8285fa122fb01cc1f6c8aaf030a92099238a8cf6467ba19f10cd80cdb066f01a580d4a066e059d246fc11ec149d0ad10546240da46fd19ae8cda43360336c0d4406a5059d212282c8415a10d2c869843360337c19ae0cf6068301a180d1006a4033d02ce94f8e44df092104004527a17398fe447ee429f029f814fe054002a0839b80eaa0efa07ab03e18100e080e107d0293d561c42d807bba3de9161c2c3645333ee2826281de40ef82b0e88190a4f63dc227680a620a5e03cd03cbc8fc80eee216c0f37a3f00f0650efc858a5eab0561058701e781ccc0eee074f11f55882885fa122fb1f1e3e9c3bb8873a1daa2a0a8d5643562356d0cd80cde0338833bc0cf8067023e022d3e26f446fd0ce0867106ad854147a828b4f077743c98200216a00a8c3ef5448fa15a108dc923a08028b9e626e919690a840a8602a202ef81cde075603e201038082005da23d1a161079988d8606fb8161859a81ef28dc83d4163ce216a00f78a3f1022323c6876d31e600f78a3f1792346ef42b8910104d38044423c8079a82db02dba38441001149e9a5121fa818548e78473d451f91c250d6286b243360336c0d100d3b0354835ac1adc069c0a4e11da00b4c054607bf31dbd16fc1ef7460b816d88eac056942ac91d68206412590b428e0e46bf8369c0e1c1e473a8f47550200212550b4c054623a911d580ad28559020631d6916dc093a422cbe8a8577215d1089c057e7d150ac78e970c16060b87171049417390c8c8fff065f831b9170c85f181690400424aa2c1977ea04590206224e916dcef2a78ee2092431a071712e4a0c1646b5473a1e8f0c66239cb101e35841255149e8c8e47a3a28fc8d608598063b015188dfa065246530b0d48e10892e05b711c250d6286b243360336c19dc06880347034fc1abc0d6e068d835181ad40b170a4e07bdd8e26056942ac1025915f4419a08008a4f5f2981031105e3bca42c8a305818ac8a0f461d3c600b9d0495449d275a908b2149c46b7a1ae519b60cdf03448343df35412591c8c8e474393235fc0d8206c606d381c380e3c0db6024a2249d83507306092c8f7b42c48ed515e8e0d8608cb81b5408880927569c88c682fd11aa8799895a606c3036fc1bee072002b6019110c8a87bc4633054151aac8d5743562356d0cd80cdb066f019c419de06960352819f00ce00400464731acd0b5011bf235683d1d18f60c77062d03df90ca48aaf0723215a11afe0549038701031173488f605bf0b3b876d30fd98d5e05a61efd0c7b02221f3e82d4046fc238b0f5e0800858911f8a3ded17ec05fc0a82a2fec1aac8d574356235691ab6866c066d8337819be0671067781a580d4406b1035a0341c0d120d7a033e034380d7006a10338052700a8c4660058b83df988004678076d246fc238a05a821ea015a10ab2040c42370c9250b2085b618ad04964527a1110880e0f47633121e69134c0a3f04dfa1b810dc48d7f06c303c7d1b5e0ddf0707039182e0a8a4e44b7a7db8527af9683cd41698155e0568622e879a855782d3cbb241005173cc5ed42640132409940e5e07870207c176c45f342c2118bc0f02c6491ea0a169a2fc517e40b12058a077fa1df90a8c0bf60a82a1698155e0d5646aba1ab10cd80cdb066f01a580d620d070344835e81a1c06b802b42527088ba3bba0b300b1a230e22e1c18ec45f71ea0b18107fbe876842b081110137486e046bf837bc1c0c0e0e055f94dea3018f5058c08076863061183d0b88044404dd310243a5486e046bf9d2b8222118198c1026ea0888460644dd22cfc11fe22f10dc504441f1589ba82d445f88647217e8137686e046e3235fc0d880e46039088c9032942fec0b141dfa0bf406444390a8c8c4ddc44cd8bdc077e5e55a17ea20a4301de55d15a48bd4858460272b0e039d01d601f36439d076da26da2efc30fd0c408c16060ba48d9809b0b6080e60f9647cbb1760169cf5060bf42c9622978293d0b9c9e445178079043cc80d86070b838dc0e480e56079b316c80c2a45b422cc01e910a1008f7051f8bfc4187c8c162012a17b817b609fe4347234790cd80cdb0677833dd6a74293d0a60b826092a8a4f42e723cd90c2a45922012a17b817b6459522cc01e910a100a3f047b8ef352ea284b10347234790cd80cdb0677833dc238a134a1275052861a88f3bc53dc293d0a5810e029390a4f42e721780182c05e222bb81e910a1008f722c322998631c5272187c86b14359235991ace866c066d8337819be0cf606b7035dc0cf2069408e2c56f82942323986a2110e053da19110c8a8cb629d30a4f4284023dc7a02848e45173cdf820021255149e864642b0816181634451322a5a22587c9e85fc0a82a35591aae86ac4733219b019b60cde069b81a240d7042d8073ba151856500c96491302918ba7d15107a82ba4c22a2b01cc2e1e917a0b50f6820bf442d82297814a1191c9e444f20836181c2e0e1f0392109300c888645462d01949198c0662053da2e5d146e82560a508c8e4b83210f01afc86c0436121b1576220d7f0360836180d8c06e00379038f81b7c06f0039201c540c8886455c92829ed198c0a4e432921968e8dc293d0b9c8646430303038181e0741075f913e0873a077162702ffcc0bf442d8122fa3e9d80e6054603eca2abc0ad08d2f586d233780a600d662a3f0434227a90e743b8c1255237ec4e0466ba33690cdc8565216c090810cd80cdb066f03e9d80e60d37034f019f00ae887d9500882db849d50f79ea0c1385d1f4b57176641cd00ea40ef607ab81ed0561c0f5b6267a10d04a6e0ed642d4046fd2a40f5060b0c44ca42d4079b983d43b5a7a8285fa0a82b0b6048be8d5647af312f90cd80546034b3e6c84d38f2fa03987b0a244a1e300f740a4f43e483c5c1d1e07ca07e701fa03aee448c03e8312350b080589022f03eb90a50864646473035d2a0a970646ab21ab11afc86c243d0a19b019bc0d7f06c3018540d6206b806e701b940e48149c0271030f90c120c1703cb23259139c865e2dc72e967999058a1598247e5e6641e301e2e441303e501f241d1e076607e701fa00f7407d042c3075e0889e07745f2ca26d80bf40bf60a82b03951aac8d574356216240cd80cdb066f03eb90d2c06b1068381a241af40d0e035c01518293840d503ee27ea0155e056843d0a1001149e8646430a830f9182e04e1064b25a49148c0b7f0214019850c6a26ba88320400424aa293d0c8cc41445fb017f017f6150546ab2355d0d588d5b43d0a19b019b60cde0338819c80d04069203588341c0d12067c068701ae00ce011c508df91079332c8615061f2305c09c20c965d1f0291814cea3d5494f028bc0952094f020621330151e107a79988d86036101b882fe81e5a293886b8466f01ab02a0a05a87a8305611f6aa1005173c8542054308fc499cc1001102e43c51df70482063d9ccd824106cec0904622219f6bd66433881ae8a4e431d84f96864451570e0e8200212557dea891f423c011e93e24ddd876d435590d58866c066f01ac40d70149c5fe50d6e435c219b019bc06b1035605415e81414203d54293d0b9c8646431103118188e07a842843af282d290f6d0910ffce0ee2c1ea7dbf3ef5446d23888527a142085acbb32149e85094ff10401424b2775c83d404944493a7271095878aa084279c6808e1e720b9c8f2603ca0bae8200214a10b9c8fff026281318131c098f03970397c1d2c074c03bd01df00f040f0743c281e180f100789040301018174c0f17466b10c4d0bf4050e0b728293d0a5096dd0262016188736c39d0767a14201ddec2cf1dd505b1216c432d83bb2293d86d285a502d882d5c1d9e878061b610e281dde8a3f047b827e91a3e8cde03451227824aa12590a508c8e61b7236180db206dc039210da90a680525029201949094a8ca6025302dec2df896a6049d219b008f20cef024722358096084521dd506c20b8338a58527a295c92a50c5877550b600c2a432d0767b0d2c1ddebb11215685c1845e01e4446c301c9086a24352463b819111c7c872146bf81b100e240dc67aa317051dd504964294214940a4804a551ee3fb08527a28fc2ba69227492a019b00d12868a434901ac419b60cde06b78347c293809fb461f2299d18cc06090517019111dd48e3e471fa35fc0d82099a03720373dff0c1005191ca4694222036184d7222f00f20879900de20e17070f81251124e9c7a218c810553976847e064bbf2d8200a8b0109005b3a0a508a3608b2beba8527a5b948614852c0a4e235bd19b6068909138776829429348136c050e02c310be90b4a0b5703c025b7432888571217e02abd983c10d00b12cc120a50c2d744ef90b601dfc85a8193aa10d045e01e444f20879901b0c06de070f81c9085d019440f0107764200a293d0c2a173a4775219b00d1004ea4274a1158147c0a3f1d7d28c987c0a3bbe0b12bac274983b3e123e846e2ad905a5720710075ed1a9260392440f427250ab6165c17e8855a0796424b214a1146c099a053da14908572970646bf21b091afe0d8606e701b640dca04a54271011499d54125909c096fb037021b85094a8d7f0360811480dc80dcf027133aa83792379d1afe0d8606bf01c480dc417067aa340ea46c301b380db20de7070b8386c1c3e0724084e4289824b214a1191c8a3604cd029ed81da852402710129509ca84e442561096d0cb209f65e30a6e146ebc12590a508c8e6133228dc0a3804a54329217140b143ed5422302319116c08c742e6216b816ac209560db306c10af006c04362a35fc0d8206c6037001be80df007151e3082b6d137e84d80ac104964294229ed81da85240252a2dec0b143ed542e622d5904c41259191c899a0272213950958065904fb2375d0dd88d7f0360835f80dc22c802e690e3e4390a35fc0d88071206e3288386d7a1b651afe0d86037d038f81c4e423d207507aa85afa16f849d210310b8008af096d0a4f47ff8299814ae0a5f08e2a33d919ee867c467d219b019b60cde066f834681abe06b10344834780d1806ac0687854141f34c21446c301b38842a0f3b42e721854187c85e12012a17b8839c161210043ffc0dc41e445c52826fd16b40f4e44d301f6111ee1b1044ff213c10c6c08de1f3d05fe8527a23dc147e11bb091d049647ff8231d095c058507d3306c11afe06e0071f0c5916ce013821ffe04441cd1216947ce9074e0a5086d906f381c907d04e42a48d2bec27dcd3b6e42d2c1e39c84236bd83b81b660a50993720eaa14f059348e464392235fc1b0c06e003610389c1ffe170674110fff20e9016983ec507101ffe05a803b821111f3a414a10988052847ff83e690fb089861db722d3c3b8414a11ffe24d207cd2261876dc85a80ee10b9e5e3082b790adc89bf454f3c629f1d0927836701b640802849644632b4e0fdc4231965187ee281e21986092c852845350149023967ee2167e31fe092c852860cf2129083428cd6831f052842620277e09bd066d0a508a775a5541991676ad188294214f16954b1e8322414a1172c8a7a0b950d7f06bf2c80a07c103c968c414a1830a8eaf07ad011187d26bcb0453d04cdd6a2422383a4c12590a508c8e609a2289c0a28051503aa03bdc093c093f03260326c09882d5502942277c0a50ad0e209c229d856628d86036601b381c360e1f0fdc2231908a2414946bf81b801bae06fa038e1056d0b74054e05cb22b697c8222de82960ed7424a2249d2d5cb6631c0e81b157058063203630796509f087151d0e2f184aaf41220703b04fe08028d7e0389104e9082abc6106fd210c00d8c0dc7137f0d9f06eb81c7008ec063209f30d7e03892c8b8294214305066914756630401429422e79824284c8026483a68088c4127453d014e814ee175d5a892d0646c301b880a5089df028609ba8200a12590a508446207f22078127c04c402942277c8228871249a70e269e30904310df48df746bf836181b2c06ce26750b9e456f215b9153c0bbf42fc85c00137e86e246c301b3822888578118f11f5123f052842622d189a510401de3a414a10988b5320a50ac94453d0b5111b0c06c259010a775a3905c11275100743922361a075414a1191c9cca03610b201ea845ba978c2853a085026ba0802bccc5ea1836180daa0dbf03710389c5a22849444dfaf545f3acfb547adc11b89accf5050b5102fe0a508774605fa17e82a0a89df02220355d0d588cdb066f01a241a1c3e671688a125111fe04810200a125908e808e623f9052844efa7ef82e72f8a1137485e004d302eb955762f9a149e852247990615022c9c5583048aee820022f680ab0061202b4a2a3c0818c0a702130e8704dd4293d5fe4ac180358a35990cd80cde0344035581abc06792049214a80a1007aa5e7b07a184cd079682e722eb9557695b10d5904004200a1739173c840c421301564082a856942a282a38175c8bda030902efd157e04d004dd2269817cc8c66203d0246911ad01d6080088ee02150169116fc2c1a084a84500f2d0400424ab011d102c0464049b03a980eb0c05e43892389d0e2a8d7f06c301b180de40e3e039201b147dcc3f860e93052848440277c80988e464392235fc1b0c06e0071f01b09f72c1c391c3e8d7f06c301c481c8c07204adf3ec112b7a1c850d880dc6804d0401424b2fbd11b0c06cc036701b640dca06e803788379c1c3e0719039201ca07fb48e3e471fa1c850e448d7f036081b100d8c0d7e038901bb01b8c0dae2010a17e87de411f80b83288382e722eb90bfcab241aad049646472f93c80348a27028a01d519e44293d80244007427602768211017061f59993e8200a125908d00469075701d840ec80759449301d290b50e40e0a50c000484405c1813be193e5f5a07948200217397fe88a7e053f815000a820f5607c30293d0b1217067dd53ff27a833ee71f3733dc1ff4a14a113be17060c9f242207d6805a80ed305284b830277c327c90881f5a079086ab2698c356414a113bc6af61ffe3d4142d4a3539498c7ede0a508c8e5f858feb00f5c3ec112b7afb980e248e26438a235fc0d8206c406cf8375c1bd60705037c0383c1bac07041fc1816307f5e065242c48277c2e0c3fb045ff84c2908028496463d8190009e23f2d449d8171041363f4467913f0f0c8b0c76032222ffdf99c10010b9c8c8e5fb8a29f814fe054002a0839b81eac07ac07c301f187d823ee603b6216a07f200652463b02e1c0c888c8745cba17e8189e0b6b15608acf8527a14a1194c058904ef85c181ef4abb10a4e083e95f1416a07a8285fa7e25040146472fdcc0ca4ab3f431602dd8595eacab4643a18080b3c0596459722bbc108e155218ec1c9e7e373f1242fd042210c040bff0389238990e28871546bf81b040d8806c606cf8375c1bd60705037c0383c1bac0704036281005092c852846472162413be17061db72a0cc3cfa3f2b02c60fccc0ca484e21f9d8444009e23f2d449d8171041360a7b44b781689157e881a7c85064644aba84b00cfc907e24690496464721964196c065a0e8d81295471cfb8608028c7605c381685168c8866157f04965f4484a5824b23239185c3f1b03292b2f8567e8b760643a17105956859e0252a307d0b2c84523f650c7605c38321d172ebe5645930737d0b428907157f06444322a31d80a508c8e44ef8a0ccff3c1005092c84680234812841d5c076103b201d654ade871246bf8369c6be0074a42d40fbe50bf4fbda191c86445e81864582c4b88f9f760d5b871381c81f78411a008d4a75a173c908803222b1e4322c19c4470abb3259028f7a45332c4382d407718b713e74829425c1813be773a14aeb1d20ed285a80f211e6d1f3707324294213b813340a3616ad96ea8294213102e1eacc20a5084c47777109c46d7a1b651b6c8d7f06c301b181c7c0e27039324718b878f92d56600d8606fb8389c42ceb4f629ac0d7e4362a35fc0d8c9e8a080088562b353eb91bb73eb70a510d7f037009bb851b0266957bc41c43704f4cc5cf42e797a663c6a149e85fa0a82a32191aac8d5b4aaca38f91c7e866c0338814201afe06c10677819c00f528d7e06ed81bb1be94fa6c3cac28bcf2b473591bae86ec46bf81b041afc0daf036a2c8d8200a2e790a840a8603e001f141ef6bd240f792cd8799f3e88092b0a4e47790cf6034301a207cd424ea184e0b7f0cc304964294212f8098012961afe06c4038903719bc841739178e05e213cf04014e58241b1a4acf9bd3cfa42220b9c864646078adf8f7a879f4466e91c6155e15a20c2af3da09c2f4360a508cd667910a4f46d3a1b591afe06c406bf01c481b8c09bf5ea881e85134c07aa430abd4a82942286c13be8c9e092c86d9070fbe4c820021160085012007a37074103a2258582c4be4889468b97836c8387c0e48b77623f007e94294233580a1cdf020b0a909a08ec13e61576171a15bc856e44dfa138110ce0424082b04945f1a05ab91b348d7f06d7ac8d824b235f90d848d7f06c3036680db208c65e9b08c78493a37190d881b5a2360ce220a508536029c029d80a781007466b019a87b463da407232391d0e4887254393235fc0d820d86036201b181b3406e006e7038bc1b760e270373036d87b9885c81f02013882ddc1da6133c0485082b0495424b2293d7b3e87ba05a781fa01f9c0589143a83eb979ae31a41eb30bfc9237e06b14359235991ace866c066d8337819be0cee034301a201aac069c033c81a507bb0bdd703d5213880f428522049d21298094a848403cb225dd1174273a7bacbd650f43049543d0a1854219c8458022c848f111f6093a446b891a9a5102319118e8456044d81dd1092a8a4f432323ffc0f740b4f03f403f381f5c87a148e42f598583006150358a1ac90cd80cdb034301a200d520d6e034e043390a440a46049d23259170c05b8060b82c190ac42bba0cd856da37fc14a20a508cd61ea29fa882d30ede83e822d3c3ee4f66d7b2e1fa27b32bd971f9d3d9343dd216280a50850e76e30b4e1d6f3d4c1e820f63d0b0af62e0a508fae42870b329587415c40a50bd8543b32143844aeac3a23f00a4f5eb4a276821e810f017f921ac50d648d6743360336c19be06860344035580d3806941eb5ac6907aca3d6c429421438142e1eaa0b14f33e32763d1c5633052843d0a14395884f48c32341001092a8a4f42e721854147e0a67427084a7813ac84e942062116409a8093a45d72255809520c1602a60aee91d184e083710389c2dd4bc6147470528453b3d25851f90738310241f8182c0c173e7b0528453b232e83612a8c9e8c414a179528a76029e0401d19ac0668033501c911b0c06c27a6304ac320934a202c28fae84cd8133904741005173cbd2b42a102a1876dcf25a7a50bb6e16aa2cf18b830edb80fa0858a59b10b0f59f70cf6467da8c100cd80671035881ae8c9fc9f81193c1854275414a109dc3c9a092c8d7e4b18248e91afe04b83de30a4f428c91ad8527a291c0b8212da149e8615029109d68323270b1e82c191920723cb9431a8c968587ad18863b1fe78baa05ce824aa293d0c8c8a6742900148412748c9642dc20998200210b04d741001080289a604d78275d082a84584645052845cf23239185c0534028e028dc58f8865245c78555518ee06644390a185917dc78b2092a8a4f51780ef355fee84b1051f048f849d4335d0cdc86704d0b219b019bc067103589a5c9e66236180d84f2f61bce0e1f08a222e69092c852846472ac8122e68cc72dab04ee0f2906454322218b818b453a65900acc6634ac75a1c4e0720212504954527a191914ce9039051783259127485c14709040145cf21508150c0ada0f7915a613772cc60a513b6e1e4fa1df90a50ad5404ef871691b0c06e20b8014f29e4e21d5876e61d6208028b9e5dba8f1e10a840a8611f881ef10a5089df02231339824b214a1088a0ada499ca1be91bec8df7437e214e413bc0d7f0360836180d880daf072301b240d9c0e1f08a221b581734849444ad94a58b803c5b8527a305c0a3073f20802b3a85de3aea8856f215b978d8842402f62c828200af1a009bc8867082b0b9e5e3082b790adc84de42a8817e45dfc75305cf41879182c0bae426a10e5847bb18e8527aef0878ac89da1ddd8f369dde2f0e908683c3b07ad83e6c787a3c4c07cb21625809c11102e0c8edb46bf21b151afe06c617f9238f80e2a2ff1084403e5d0c88863c5949044417048edb82c521768527aefe90ccc0cce0296014b814cc3c315ddd8f5b83232efec192c8d6e46b7a1ae10d7286ba43360336c19bc0cdf0338833bc0cfc0d37035881a240d3c06ac0687833ec783011f815870f368200212550a50bb991809a277c74981e4442c2016241db68d8607cb2387c0c2a061e460b01e4109c21205094f0275924788459049d247012e20841905732b3c9ddd8f9b82942277c561c0f5b07cdbbf282002213808522c1a092ab0135d2608bc00b080589076da3e595fe4b1a4134e01ac50d648d6643360336c19bc0cf6067f01a701a8c0d6a033c8ef350962093a48e021001149e88da05b701239109e040c420c8ef2963705c42092c84a542532454820021064105c2bba16f4057802288465c5a582b6a149e8a5e0298014a814b43bba03e821629db8c293d0a50864646472ee641eb60f9b1809aee5d0b1209df1d260313c1f2c8edb57f9214200d6286b243d2219b019b63b11062d035b81aee17061c52a36180e480652432f05d1064b4162823f09256149e852847ad83e6c6026858402c48277c74980f96476dabfc90a1006b143d2219b076220d6e0b830e2951b0c07241dbe8321d0e429b14221d064646472319818f60c7707cba194945fce4121f1e0f9e42c505c000a5089df02232b338294217390c8c8fff02b08ea410c42062206230311c0c480648032481d100e8c0ec603b201e280f700f8f07df01f980ba40fc642620277dda9c16256834293d76008a0e052f014c0766884341d808ed1076903b031dcd11bf466ba19b00d62ebee76620ee648dfa1230122e0cd7466d21fa10cd80cdb05ab81a880d4a0fb642c822b1859d4ec7976600ee642d887e883f422d5c1f6c858605578100115ac86964697219b019b60cd703520351816748916047b0542c2c84293d76023b05428401fa10f50bb110b83090810b08058903eaaeaa9d7dc35f90d8486c546bf836180d8c0e3e039201c542110064550ae8644877321110411a3a4c42973afd0a5105285d490ebf119ac1fa275dc1fa223903cfe092c8528453da5b50094a85c412ef091f557404fe82d882d5c1dccb2b01f6d052844db0143874680ee65d5a210d0237e8436021c0335d19b4866e43360336c19bc067e068381a241a3c067c068704714092c8a4f429423cfd2e7486150296014b80f2884e10e54013a513ac899a051b05bec134c09ae422b0116413749113447b822fd212286e2424503ed91136045206c30255d16ae04a545b59d1b8527aea801e7ebaa142c2016240faabaaa08e42299941e410010d628d6643360337819ae0d2f056bab8c8a4eccc8d21045c191afc86c24362a35fc1b0c06c61958038f80e48071507db2422016ae91c6149e89da1e7f0a4f4294217390c8c8fff1d18a18140c0c0c0e0304019280e820e86075f81d841e1c0f6b03e203eec0fca05d002e881f8509882d5a1d38879e8358a35990cd80cde066baff68527ae9290cca052c0298029981f9cba580c9b8e9300ee2ba5a1d2f814a113be242057580a875714416100c3c86b143360546caae4cc8d0b08b8b60a5084341d2701dc5237e90f444ef814380b0832fc48410528450f014a113bee8d2252886b14336034180d1005284793227781f9cba3a03b8a47c5149e852a028501421d1c414a1143ce8da09d2929e135d0528466b016c40888393951cd052847ff8e40c0fc40fc7073f81d000ebc0ebe03c203d981ece07c207dd075c013be0fff1c940e8603f2414a11ffe732e08028b9e44cf82679682c14a17344050e742504964493a82357ab43ffc136c3a055c84236bd0db28d7f06c301b801c4e193e4e582e7403c94e75d0ae2058607ff8e7f51e7690bb08dfb80a87ff81dc173d68665164d23ced34a2380a48e4218540d62866c034c82b7c354e8aaf03ec22d6cf7ac10011ffe393945ad81f6134a20aaf16afa2b3d0a9228794214021381e768a4f430a8e611199c10e54911172687ff83e995d568b0e134e046fc73981dc2173caac34267013645dfc293d0a508fff061706944735c8665029b0b2695fe4b911072321c910d628d7f06c303ced0cd806e003808389c714a061503440c529162c0f4e44d302319147e5cd6092c852847ff81518159e8aaf03ec22d6c6790a2f010468cd7d18fc12590a508fff0537029bc0a7005341cc603e995d568b0e134e046fc0ee085460d2882b3d155e07d845ad88bc03bae9656149e85711cbaa14c01ffe05860d2883ced1ffe380a485d81854239091bf0358a1dc10cd83939434c82d6c15be07d845579aa7820023ffc725684881c96a161034a238e71c9ca2d6c0fb0ad5f455782b3d0a900549143ca10980850084e1ca201e49092c8a4f429423ffc185c08a7051d0ab0d46408d86036c838dc1cac17054252a12e80cc88f3b4308018592176177d4872a2f680a5806b14336129d8527a3ffc3f72aac346c305c1518ee0f4e479da1854147e64b2080284964f3208bc03bae208d0493a129508fc096e020aa11453f943ffc4a761e4a1ffe077058ac33b387ff810d070143cee173c8c8e432221915196c215d03292e455595c14a11c8c872646bf81b180de40db61c840a7b85cf22ebc17ae04da1377052846cd236791afe06c4072301bd0593429ee6010293e092c85284260825f8252c329864b414a1098838cd42c2016244b0a2aab1c4783dec0fac075a077f83d7c0fa807d207af01cf071e08cd61f5d052847d721438149eb8dd136c814a134a238e6719f34826bd326de1c6a010010b9c8ad6456bace650ab0083a5d9b0a4f4294229780a601a5104ef89a2466bcb8d248dfa42ec79bc2b590ab02abf356b076e44efa68982942e234711e338518bc03dec0fac075a077f83d7c0fa807d207af01cf00a18052844ef83eb919ac38a014d9890810b620b5719af29b68648e8a4f4298014200f4ab8a546c301b380db20e1f0392023195bba04565be106c203710389c3960a153327d0a4f421a011102e0caa1d19af235f90d84ae2846bf8361814bc070e036c81c905bba2d5f0fa30e5718bc0eb68200a1259149e852842b88d8b5141c0a5e02980b56470748827020a0119008d0046902350128409440ea703b101d9413be386207672293d0a508cd61c3681d290a10386c0ea305b14fcf384046c30379c0e48384e1c2fa1808133e30d0553104e0821a0111070761d2a0a508b9e45dfa1c491c4c8d7f03608375c0ddc38520282229ed0a3853a60a508c8e429a01494f2f414a1191c84d8063d02ffc0a0a8ddb46bf81b801c7c09bb46432316809ec4ac6173c8dda06ef0389c61a0c34a0b0cdd66092cb808450f81cd81d4c0ef707ad01ed80f72093f1c16a10d070141e6270383dda173c8d7e436021b151afe06c1036301b801bae06ee038a8e074177e84d8144109bf9a4b8b9e8200a14a119ac11f81419a1bc91bce86f446bf836180d880d96038901b881b3c08c6445ba10c0e584161834a2dfda0a508b9e46472dfad0bb80bba032803a1c0ec00f6a1bfa8277c323885860d288dfdc237edc7e21763cfa336ccfaa08680fcf4294233582e0c86c246c30b57c0fb48b575975052845cf232396f788bbb02ef032781d1c0ec707b781fa519ac37be0773a277c6faa84340b83235f91afe0e3e16afae4e9be022d5c6f883ede080084015be481055084c09af02062141508dc8ed20800841618a70103111ec87420b0c2d5f48dfa42ec3d046569323a415e0b6233db32b505285bd3a14f019ac0668033501f2808028496464721f800ca4872446c301b086f54889702262fff9bd421e30b834d265a51412590a508c8e5bc7a2d9c0b680e7e078301f000b98870e470fa1c411afe0d860362035f80e2406e203f02422013be170610a704e08200a12590a50b77542440dde108240826044b81130113409df0222011891b348d9b4367235fc0d820d8603890373c0dc4dc9a0a5089df0222192a9bb483b580ed00eda072d8ddb5086833835c61052844ef992a82942277d84ac293d0a1011f81ba08dd245a0cac9306c301b886eb0875607ab83d1d29848586021a06945b8fc16186ea4078c03dd01d982e0c6aea5d608e97077b053c934a20434056b2156067d43bba08028496420902098112e044c03a42d71023141005092cb725420902098112e044c044d01cb01cd6074842312161834a20b5706cd2366d0d9c8e7b46bf81b041b0c151343890373c0dc4043414ea07329b8e81ee80ecc05860d28866546732854915af0b5e05ab8db206e268ef603c0a3bad5abe88a7021a362f9b812daa06e0a84400b832dac11afc86c045bd035fc0d82070e070d082602e6494ec617a33806d61049642942dbc86dee970646bf21b091afe0d86037901b64955c12594a7630bd19c00da3c252c1259127636e9184aa94ec12dc30bd1b620490db4bc14a1191c8434022005c191afc86c04361235fc0d820d8606cd01b800de40e3e0377038d80e540724053da14706cde065242e28db380f442d5f0f4d0b9e4617031dc0cc8850645f7061687ab83d1d2984b6a11efd049642942dac06d1e36a04252a12e012dc30954b83235f90d848d7f06c3036680dc006f2071f059a46cde29ee08028528429a0daa02b90843c184aa10c18b6412590a508524025c81e880f4cb095421a2d5f824b214a16d1e04a55b4ba35fc0de40a7b428e369286bf036e81c8c328a0b8312d486cd01b801c7cda0e0a508daf436ca35fc1b0c06e00379038f80d840e27053da5c19b39c100522fc8c8e436021b090d8a86c106c301b181b760724038a819490b8a0977422e0c591327c9088186610198200a32396cc60415436021b090d820d86036901c90090cb6610ca50401442f918f8200a1259185c04b804b70231910bc0415436021b150d8206c60369038d80e54071504872422018ee0c864332213d80c2c84d81377052846472d8dd6c800a07463b819490a38124c2a8b05284647214d00a4a052403292121918b414e00da305284282a28190c820642029a026ed54c413e2118e920729e52d590200a12590a50b5a61abca209c082804640234011a408d404a1025103a9c0ec407651b0b229d8200e8e4646bf8375d4eb43b396c2688a70e9d35f45b00847e00a50850e1ae209f9c118e874a421a015c10b0c0dfb46ff235fc0d88070e0392b5cb82d882d5c0e94875c59aea13b00ae0858606fda35fc1b3408c7421a357382942d6d813be35ba6bdd0528450f09268294216180a1c35e71ae208c78527a276d9f2414a10a1c044403a52d74c1736b5cb42dd039190e488d7f06c30375c1bd60dff0717838f867600af754eab3ac870f2387d0d820d86037601bd80e4029d56b330c8e45cda2e690b78065245c38d5cc3ae436690d9c8d9e46bf836180d880712072301c800e205d7e0b620b5703a52c3bc3ae4293d086811f80463a36690d9c8d7f06c301c480dc407201ad42d07913b43a7e0a50850e3b9d0401424b214a108240826044b811301134072c073583a1c1d1c09df6b270700038c0ceb00af88af742dd33b08231236691b368d7f036081c481b9e073245cf2d5ec177e8bda02c30399d149e852844ed0694421e833ea48df810d01cb68a1b51bd0c1a026704e68527ad39d09d809da029881e69ab94c368a89c3bb81e740f3e024b232396a5e355b5ab12289c0a2c078e4b832229c1afc8d7f06e7133c8b83211100ed487a003d0a3a781e5eb5c20f3007a019498b8d0671c10071a9603c69092c852845cf23239114e08c759d4236691b3686ce46bf81b041b0c0daf0372037ec0e240db706e781c000dc405701a7ea16f016f405ba10dc013880ca484a542930d4012364287345dfa29b88dc410d06a5687a0174e052883d0012590a508b9e46472d3b81e34879804538ca4c5c68338e19d42231d1b348d9b4367235fc0d820d8606d781b901bf6071206db8373c0e0006e20271015c069fa85bc05bd016e8437006524252a14986a00a87344cd846c814dc4a3a651432a00b2e8b668200a12590a508c8e457b217310af88c1b032921714094a8a3a02582211c164ece021e3488a70463a36691afe0e4603cc10079a6d21ec869b607e05a6f014a15abe0faf45abb4dc82942d07813bebac639b614a269608a1f077b03d5c1ed40f6f1a652d33c1dacb4cc19aeae30824409245670eb24e0a508cd60f7505285a63214f06944401e0a50b4c0076b2ce1c143621b60a51040159ae8b24c5a0ca19606c301b880f7491f817542cea116f4045108cb810556298231a0a50b48f453b014f019ac066803350d26108680f761a4c8d28d0f94d28a1f9ed26a092c8e464393249b51afe06c606cd036d974fc1fa4803c3c3d678c1d99a4a4267c2dd613820864136a0b0c1a51056b2156067d41e86092c8c8e5a0ea10d0683c34814513814501dee0f5a03db01ee467903dda68f8173a68ee87c503e40bd1c232ed1ea2bdca70168d7052844ef845dc463c14a10b9cb46743b00277c0b0c1a5107e7a1438323891bf536f019c1342c8671030915228200a2e79685634544264013241e2c05d905db0b4191b0c06e20717014a1185c09df0a79213790a1c18120a50b44c48fc0415d1b0c072003f4a1438e6bcb24c5a0ca19606c301b880a5089df0200a32395d50975b19d42ce380b780b7a022882e690ca49197020aa2e1c118c842602180115862940a4f43ee21e850b0c1e5c430a8333898b41001092a8528423281198119e0e97076381008080a092f02c3014311544cd759b84d0491d2e0ea603ab01d801d8e07665a0a2cd759b9414a113bebe366794848819ea0cf78681634064787b38982c30694415ac855819f5079a82942161834a22d5f056b2156067d411f819fd23f3d143c044432390528422205d6c20aeb38e06c302e691736872002de0cfb50fd28a1e39af0c8e432922e1c3ce417390c2a10f40d5aa9b202cda52720b9c85860d2889c0415aca47c337f05b102d6327692489ca0871f21c811afe0d8606bf0387c4922b34e092c8c8e4513814501dee0f5a03db01ee41eec85b1679133c359d98ed782942277c0a1c0a7b4b842ff799cb8cf0166bace0e0b9cb3b24a4e235b90d70866c066f01a580cdc06ac02c302b594d9066fe5d8cce660a5089df674d040145cf210803f68155621d2119922830528451d04e48463a4a1d754414a10b0c1a51056b21560356a8afb057f09bec0ee40ee703b40be343ba410016726173a080085ce476d2bb180b0c1a51186709b784bd02b5a0e1c871046bf81b101b3cca3a1e2cb54a2e5813821dac85b10f75258545870e7796af83b7916ae1dd2114c08c746cd2366d1afe06c106fd81bd80e00057005cf22de8114c2f9f2677076642d88749821a014a166d085b1076f81d281dae09df327907ba03b303b380fc0077442942277c14360586397d0526094b31780edd049543232122066468511051301cd00ea40ea703bc83bd81eac0f5703d901ed01ed40f6e07b783d6d0f74852845ab81ec10b0c0aaf1999210d0237e8cd743372277c5ab0050e0336033781ebc8696034d0c255159e8adf022b015213a442b590d2c8d2f43360337819ae068806b303cbd08008a4f430a84721253c0a664713040042e72cbf1102e04c50263026380e5c074c03be01e080f0a078603c401e241df68586078ba14a116ae07804ca222abc13be050e02b88cc1108680ad64cdaa18543bb4c25508ac0776430a813a9262c868948ea149c82e72191965d48ba70303030380e820ebf07cda3f3916ae07d942c3018790d62aff143360335c8dfccb990e88258542c3073a8294217390c8cb2a242ea018840c440c46062383b180ec8078a03dc03e3c1f7c07e607cf21fa116ae0fb65958210d0086c043808dfa335d19b489df0287019b019b60696035101a940b0c0aaf059d22b3d166e847902450151816fc10d7458fa1f55094c0b6b129d8c2550b98b0bd0387235fd945410015c5e32a70206223d8156c0b3a43522c324352c11b80a92059051b0a48843514c9ac65101f42080284964294232391afc0daf06dd03918651404154252a1949120e43620e12870a46bf836180d9c08c64463a1144114c04014bbb049687e781e301eec327e421b010e00ecc07c902002c55c20641d980f9207ca076701fa40fc0327442d50b57c3ee415c5755cb82464e22eab1f5d057108fc0ba540a50850c02c31a9c82002125516bc0b571923a205808c80465023302338119e0e97075301d581d74076007638101409300758514a83add64a6058643ab0528421a0277c0b0c0aaf0d2882b3d0a906dd208dc236002370152458f410010b9cb21c429f029f814fe054002a083ab81df407ac07bf83e1c1f1c0f7743df2c8d1238ab23019ed322e5913252711adc866c034b1201824aa15a90d2c869843360337c19ec067a565d0528421a0277c0a1c321d07bd294ec78f4236816de2c7a161caf8e6258843408fc010050a50b20143aa03bdc1eb407b603dc81eb95ab0050e07afaa0cd0de48de7437a235fc1b0c06c406bf01c480dc40d9e1897b14a98ff0c7e562b01ef262b01d66149e86464533a14649204c52062ee3158020021255149e8f9747cb226d80b0a31a418d28c7590a5c149c46b7235bd0d74866c066d819c419de0680034f01a940d6c0cfb18da05619105c082f0247211e412748b6e26930400424aa293d5fe4ac180358a1ac91acc866c066d8337819ec0cff0352035ac0d380d4606b5019e4636815864417020bc0832048e423c824e916dc212c4577216490a320a2f060b0c56820021255149e884f0427010a4091c88da049d21700096c8b3b45832291c0c2431be11eec682149e8a6608e2a53ad7f941001092ab18e0a4e0bfc90d628d6643360337819ec06790247211b811b408de0ac3224e9085070be0800849546b7235bd0d7086ba43360336c19bc06710677834780d180cfb0247211b811b408de0ac3224e909e004282b970b0e5557052858ac01f381f3e077e02870c575612a84014218022d8092cb16446bf836bc0e2404a558a522298bb2c36680dc008c744dd226fd114c0bff20330401584aa94ec615c30bd082b11bf466ba19b90ce0866c066f019c40d6206b806adb14b846b0267827d410c18a54161966bc14a10a1c72c20802849642942323916ce05b4078301f781f7e07cc42e621c391c3e871046bf836180d882d580287035f80e2406e206cf01f49396088c64463a10c0932c1005092c8c8e58850c3c916ce05b405b503aec1e0c07c003e623ebd0b98ae0917178c35061b4070e470f254291afe06c10587035f80e0007d25876a1098156c041542b5211440a8a2bda0802852843aa03bdc1eb407ae43d8abab15c5e2e0908fc0c3b5084c050e1419a1bc90de88d7f0362035f81b3c04154b8301144463cc3ad0f9c87da586a0c368bb0c10015d781032604211f818712c38c0eb8078107db83df9860cc37020043e7c0f7804005862a1d650eb8ae2f1867040c834b21a610cd80cdf067b019e96a5c293d2ab48e22177e84d84751099f031704fa82c30694571942e790bf004f6190d066c066d833bc19eeb52e6182877e57142b82585f4b82460eeae2842b8ae8882288231d1b348d9b4367235fc0d820d8606fd81c480e0007180371015c060fe64fa092c852845cf235f90d8086c546bf81b040d8c0d9a037001bc81c7c0d97038a8231d116e90880c9f22298097209bf453da13d85f1e406608028b9e4463294ec1b348d9b4367235fc0d820d8606bf037ec0e240700038c01b880ae010880c9f226fd60fe166a082b040146170114423440424057b22bdd0b78307a08008401429423e5d5fe22e2f028701031084c2ff207cb2c13060340570079b21854187686091828810552e0c04510463259811b348d9b4367216f016f40d7f03608361830068712038001c600dc411ab327d0d7e46bf8366808c488a70f210f36430a830ed0c122f8e424b22e79191c9706422e011001afc86c0436121b151afe06c106c301b180dc00deb06ff838f81b2e0dbe037f01c900e2a08b742b804220097404b9057ba59a40aaa85ec05eb01949175e09bb4643231dc26d410585d8c2feb07cba3e595c122ff15fe50dfb437f235fc1b0c0d9a036105c18463414a113be050e122fa42211c4e871546c301b1820bc86c52e0d0a660a4e235b90d70866c066f033bc0d08066e563f0528429e0401d508a118a0e242efe191c8c9f02232b1c97af8528867b019e40d0a11c5563f058541fd06b146b3219b019bc0cf6033cad4b824b214a1191c857117a3233585fa08b6702da039f81d760f0603e001f781f7e07cc42e622d7c0e1c8e1f46bf836181afc071206fb8acc042ceb2220802849642942bed908240826044b81130128c0e870747039d95f8409df08c5052846cd21b391b3c8d7f06c301b100e240e46039001c400a1c553e0a50af8803d701f381f3e077e03ac81ef023f0050e17c725c191afc86c246bf836181b340dce038701b640dca2f9517ce85cc82aaa17a42be412590a5084e203c82229c08c484ba123084a5824b214a10b780b7a0252a83d8e8ac17e0643494ec3c84b41959260d860b8301438f22414a1173c8c8e45af8bd405ef68bba032881d8813be052842230143969b41005092c852857b4a209c0942076504ef811180a1c0c070f222577415bc8d860367045110af07ee2092c852846472bd79144e0514077b81ee423f02d5502871e4282942bd65088c193704efab1c9649886585eaabd4a12de12960a50ad54028715af95980859d68241005173c8542054303abc1eb407c503e40b359683422988a8c1d200f9405285793a14f00cd0066a03f001005092c8c8e43e823f3c1eec0ece03c601fa40ca48e46439221c991afe0d860363036680d840db6020aaacc03f70ae9d118d07e007e783dd81d9c07e908fc01005092a84964527a14a10c8c8c8e43c6011b85c1207d043d0abbbd088c05bc05bd0b471171c07964e2ca36691afe0d7e06d7836e81c8c04154252a1949096208b6032f0149812ee88ee0483087410f548cef433ca28fc0cd80cde067b035b81a4e11c5049d232590a32299e08028528575522d58088c07dc43cb245d438b28d9a46cda1b391afe06c106c3035f81bf60700020aabb50123c88f703d52285c135e17744300232b833ca33781acc061502b8030ed0c1215f2175c8d564356219b019bc0cef033e121f82002293d5d788a660a4e235b90cd80cef034b0471c2484ba6d238a8cf6433e233ed0cd80cde033881ac40d5806ba5d5d050e505d21960844245f82c3065751c6c3d7d161cac2259261706024b22e6d243c870e4388235fc0d880daf06cf02319118e88b62397050e5c6b040042c30873434a2170d15af0d864f7707a14b318ba385d202e855ce90a4f44bd136982cc05c191afcac9346bf81c245b34b9305cac2e76446d01001092a858610e686944123e8ad657190156021ae840c4d5aa259c15f69e8209208586439b04004248233bd0cf08679433d219b019b60cde066f8335c1a7e0d5606a301ac01acc0698020622c5c5cba10be061da6d8c306410010a90056a51b0a215c10b606282e4d0a4f44bd025ec238a90d7467b219b00d2cb8ca1f6e8b5732b50a4f571f225ec238a8cf6433e219b019bc0cef034b01a880d50066e03502e3d82c3151b832323ffc08dc0549048f254e8162e54c6195e164a4a763c6a1c8c8d7f2e93058602ac8ad696499706866bab8b03374b59830f419b019bc0cef033e2d4b8527ab885161c283c5555a29980a6285f21f4e0eff03eb0b8244db4052847d7233585bf68daf436ca35fc1b0c0d9a036105c18118c845602c3069444df68ad6457d81560d5ac1001092a8a4f4533052711adc86b8435d219b019bc06710677819b819f6474e1f5caded536d011005bc804964463a227c094a84b109b48f37879ba1f450c2a4c5a08028a4f47d72b7591b0c06c2020aa10984db2b76a1b348d9e46bf81b101c8c071016ea21259191c8b572e290f3742c3048a90a9248f20d9c0de75b9f07d156de2293d12f623885b2f0a4f43c8ab6d90a6211c5433e233780d582dbb4b83214a10d8a86c6038a814382110245f45ab8b6603e8c55656cbc417916ae058603e8a6944a89c1005092c852842870b6b02e0c04154463a2319116c57e6092c852846bf21b151afe06c6037001c542110245f45ab81f452ab22d980463a23192c0284e0425c8271853dcb6540b0c1a512a150a4f4294227680a622d7407d723bfc0fac0cd6028705c190d808d874362a16180d8206c403630546c1c1e0704038a81630211026d8522fa19b016ae0cd7067b01f455a9691b54cd307a156b883bb8b8341e8059268b5703ce2b5ad42e433da5a96867a466f81a600b0c544e0d628d6643360337819ae0cf6033ca7dc82c302abc34a22b5a4f8e247e500a139213b41e7a0b0c96160ae20b0e12c2aaab822307ae8223077e82c28fa68200a14a1173c84c9254d0f9756a58edb9649ab3088e2a1708294229d8200e92b54493a5f1072341259191c86d9070f8427116ce05b40b95040145cf22b79435015ba12dc4f56114c045120130c070def010050d8406e206fb826fd0adc8ade44339d718463210c420ac12590a508c8e568e22d9c0b682d201676a2e5914ecb41e0a508a7a029d0b41c2e5414a15a30853a167a109c829422e7959e4ad04453b01800180c865e0a508987050d892786d3a1b591afe06c406bf01c480df8b22e5664387e0e48b3d6465a1056596aac930803a39190e488d7f06c301be81c4eb22215b486fa46fba35fc1b0c0e460803ac7886d7ab30436ccb24d66ec32391dee0f06078b1cd0824b2323916ce05b4078301f781f7e07d245cba2c3c0e1c8e1f46bf836181afc071259b32cd8163c286581b0c0df759172cc50a51195d342d0d8606fb8301c2b642e6d16f465621ffe0f0703e081dc12a0a05b21f3504ee0f2505284277079183ba216c03e8413b8775c14f0200e8e464392235fc1b0c06fa56590b9e46472316c0c585396092c86d9070f886785cdc37dd0ccc2c3c432c2c785649836181beeb222191c86454322218b097fc1259191c8b8702e201949094a862c2e910d7e436121b1539208d7f06c301b181c7c0724038aa4708294232390cd20ccf0ca505a805a70f97964021b0924748d86036c81c90437045120a508a1a45a50b9e56400753008028b9e456f215b9153c0a9f10d48bbf961b0f7a95930401824aa12a8129c2c7a092c86d94b1b0c7a2a91063c2a9106d9070f81c904924451258d2843416352471519ec866c034b011181eee85a80ad104440ed905285621a17e813be0a4f561c2471512f60cf6467ba33e919f6866c066d8337c0ce20674069b819d80d12069e068781ae809c2089e0575a2ba9182e0c2f05b587af50b028b7e0cd122e5d244e8e1f44d31bd68527ab0dc587091c544bd833d919f6866c033881ac40d74ac8e584e1db22ab614a2585cb0b20c8c8d37434e219b019b60d6e035910fe8294213b878f4b0440ed884441613a16c43e4c1005092c87c95234a9ae43c8222f006c30249d092886ce070b8387c38f41c943ce30646469da1a790cd80cdb0358835bd5954acd41eeeabf84a4e235b91ade86ba43360336c0ce20696069b81a7819f605a8024aa2b3d0c340c370575a15d10954093a457fa25a82c0c12550c8c85a803e4aaf8d08680568434b234b90cd80cdb067b034ec1adc069c06a30aca057000c96449d21708f5ecada457c02b9f0f7d0b570f222790445e01e6406c301bc41c3e049543232aec4192c865e06138af050cd80cf6069d87af50b028b7e02e101158172e893a53f922dac5700889b06a3a4aa4575412590ce80696069b81a88159eab80123022dac1e3c8b974b82a1710149c84a551ee239586b7235bd0cd80cdb033a01a581a6e06a2034f02b3d5700246045b582e5d16fc0aff42c0230bd5a1412550c8c993655b7219b01a6e06a203588adf9185e2b8015c40325916fe1ebd434f234f919b60cde067b81a98127484790b39049546b7a1ae919b60671034f033ec402224ea11b40b6e163d04954323215d1187c8b6e0613832591ade86ba466d819c40d4a0cfb049d211e40b8016720c8c8d3b06b70325916fe7af6092a8a4f43232305c56968b5703df2aca10b6c0d37434e234e90cd80cdb066f033d80d480d2606970351c0ad0858e458f219540918048a046d0299d0b38896b12752b2f061f21ac50d64866c066d834ec0d3805814575a115811369fca191c8e1f0392166f82c0a2bfd08ac0b7e119022e5d1136933a0b1424960f93105e46c3037dd596485d0200c18543ccc124127a2247e4a445baa0c742efe187e9b620c410c1702db0574843f0221c20ac19b06afc19190c40a2ec356f235d22e7216604dbaac3426e41fa532b49bdf0e410528476d01dc81dce077443b401d280988058a492d0eee03d0a162924ac1001123e849042160107020641001149e85ce557ca29f814fe0f56056ba1a590cd80d6e0a4e083e80c8caada25192ad943bcaae78200a2e790d8406e20713864f9211009bb44d781360082a8bbf441f020fc0c5c44ee233633be55c4949c46b7219b00d2c9ee60c8c8546056ba1a590cd80d6e0b72848b536c466d6149e8fff155581d781ecc2acc454702b5d0d2c866c06b7052703adcaa56558e8a4f4333033380a64aae2149e8fff1351275b933b41b082e0c96760b1c919a1a5d0afe057da79f82db018a032c417390ab0176241fd040042e721919192ca69c06b721ae10cd80cde034b01ab015aea7be15ad04954323226d854388a1f0288828981cd60752075383bd81eae0f6a07b781268191e052842620277c54622a61154a07ba8547122f8527a14a10b9c850e153ca11101dac8546056ba1a591a5e866c066f035581acc2a814298030fd245e56de149e85ce552382eb90c240c3f45330546d5184293d54b8a6a2434b234bd0cd80cde06ab03598546c8530053303cbd08008696434c219b019be0cd70344019e8123e9264471316020dd90528421a01ee90a1c2a5b14730ed688dfa10d808700cd7466d219c10cd80cdb0338819d00d2c0d370358819d80d120d5b1522a1518159e9205460b053d030f4173908b42a3d454702eb90c24274842b9061e82e722b3d0ab00bae460b0187915f69ed20c408c3f460b042f8797c5358803c83e4527c10010b9c8fff135121a590d30866c066f8335c1a7606a906ab019e808188bae448fa23d808540b86420127c92e0d0400424aa293d0a50a9ef42320119408cc08cf039603a5c1d4c0756075d01d801d8e040202028a7dd0910229502620277c419821d5533b010d038288a8e0567a1d990a508cd6028708a5916ae0aaf1d6f052843a4a261c1436052844ef8111051cc1d9a0a50a871421a0a27013be0401424b2293d0a5084c414e9a11a008d2046a14eea46fd4d3885325365052843a52286c092486d4436081bb00e9c9cc40a5129680a510a4f54db214c82938a69c06b7235bd0d7091bf03360336c19bc0696069b81ac40d3c06ac020021739335c0bae42ac01848159e861e4547815c850f2884e49a10528428602c694c6c2d792104293d0b9c864648dfa10d808700cd7466d219b90ce0a69c43360336c19bc067104ed019d00d2c0d370358819d80d3c06b806ad8a28d151c0ac605d72184818748c170573815c8192ca6ac457fa170822d4100151a6848814b2a1518279e26760567a10a450f2882f0417017390c8ca0fe4557815600d6286b24cb3819b019b60686069f835580d380d46027082c5c175c8590460b043fd0c50057e064b28b143cd428d8b774a428527c276879d410010a5085ce546f0a5290f1894f2466b016c40a8c0dc6436201c8446b82676107f22b3d0d62842902ac019b050f28d56041701060175c8c1652130400424aa293d0a508646547e0a3b91f9e8cd602d88151852360acf421482abc5232a87943ed235591aae86ac46ad21058105e066c066d8337819be1e8b035101ac41af4067c035c01a8441fc8b17052b01641163c8c4f032a02db8190e8c96449d231993e64293d521499da08008a4f42e7210a4155e0558143ca1f69175c8416041701060182c1e8b1484a276879f4191941fc86b2466d81a700d5c0aee42f2a195016dc0c4f0eb523198643c14a1191c8c9e03f4a33580b62195a471f21c891afe06c606bf036bc1b5c8b4a0a50a8e603f00a39d0a7022dc42e498fa90968a4f8294233580b6224694f2088bc03cc8282e4f6f0401424b214a108240897022603a1c1d1c0748466b016c53f94a2bc0a8c0a4f546682b3d519099da08008429143ca20bc105ca31e13b41daa149e85ce43b5227682cc40558107f21ac50d64866c066d81a181a7e0d56034e0351809c20b1705d721641182c10ff4314015f8ba1446fd08700cd74338219b00ce20674034b034dc0d620d5b02a302b3d0b9c855805d7230584f688afb18750496429423239144e0514039b01d501dee0f5a03db01ee4098809df07bb233580a1c0a7b43792379d0de88d7f06c301b100e2406e24661214e327d05f4140f0b9e46170266809ca860e543aa17a04ff41b860800843a4ac1840c84ed079886170809c3074266c08a01392149e852853dd213b013b40531052f0934850888a760334033580cd40f76141e01005092c8c8e542a211a008d204a203b101d940e9486524222039193672124a0ee8844403f003f3c0e9007e90c9e21724191c86524723235fc0dc014f203e522dc892a8d9a829421431412c38f90e408d7f06c3035f82e0c415e0a8c0ad7434b21a610cd80cdf066b833d80cf49f72092c852846472289c0a2829ee092c8c8e45b3816d01cfc0f0603e001f781f7ea042092c8c8e535121a590d30866c066f8335c19ec067a1403a2d9c0b680e7e075d83c180f8007de07df81f8150120b9743872387d1afe0d8606bf05c18f22416c44fb83b7e50080f3e4fe90d860dd10b9e4647218940c4c0c4e03f4a1e554fec0c87471fa1b040dd8735a123ea7ed092105b113ee0ee783cc0399d3f8422fd22a879124fd21e860ee88444464f0400424aa11b011b647d246b80e9f4fcb04440eeb892693ee09f740f34076a4222091a53cc822f04f7105b10ed527c3123f0495424b21919191c85a245a3a1710170e0c660252a1949094c0ca6049d23259184e73f618ec0b870b4306c24a6b27a882002125511ec475e23aa1032080084954248223682a3647d2151e0bae455b840c836117068d28a6a282a30ad78f20836181c2e0e1f4f5f0495460b0419921fe84aa113d0401424b25b884d72208d0493a71e90d5c35f90d8a8d7f0363038f80e2a99e21c7c07154adf26dd4e910a4f4294217390b1227764298014c829388d6e46b7a1ae10cd80cdb066f01a581a6e06b1034f019b80d5824d005d729e104dbc26c84cd703ad937ec1001092a852842320119408cc08cf020101014125e075a50d221d99143c9d664e1e8400424aa9d5508c8046502330233c08040405049781d694eb4866c135c22a384ec48d2e466d833a844f42b5d159e8434055783add2e0022aa45ab8766833a089e822208aa90b58263d1d6f2747135c219b00d2c06b113a409d344db49c0a0800a6a24417010310ab26c464d9c173a08008495432329c744e408c16054709cb50d2c8d2e4697a19b019b60cde06b7033a80d3806ae06b3015d1187484aa061382279192c8836334b0400424aa9a89159e882e02ac8103119ae866c033a034dc113c84aa0ae90eb6136d0694537fc1001149e8a0e052f069444dba26de1364220b8081885590567a2a381d6c9c1a4d8a075a075b09b6834a226ff450709c154dbc26890edd26b8433601ac429e630fe4dba15ee4d910528537d81db914369a26092a85ce432329b784d70866c067781a480d620620461fa1848184e0bae43562356d19bc0671033e01ae00ce011c5064b246fc0920891f465705c6c11b424ea4db69e3143051a6588dfa6c88527a276879bc33bc0d2c091f456b2544c11dc156c055701f4531101e9619b48670466d819c40d3c0d5b4d6b0400456ba66f856b41005092ca6b4134a2119008d00469135801d29088804924767216c4eebc17391a760d5612680bae829429ac50a1c1d9a32768a4f5333a14c414bc98860b9c8cd7466d219c10cd80cdb0338834dc0d3c0d5b4d15040042e722b5d15ac8a8e0547a6448d32a305c0c8c866e4f3a2685919bc0611356d265a02e7283f90d6286b243360336c1a760d56034e093411cc41005092c84440d54216c448d2a2f00f208775c3cc8208d0493a3618094a8e17070f811f92c742d78211091be0b9c8646434b234bd336a866c066f035581adc0d66031023058182e65be080091bf403505ce507f298540d628d664336033781a760d5606978934015ae8a8e175d0a4f44ed014c414bc26331329a1d99310c1d984ca084440ee92642532421a590cd80d3b12d1a9340182e96324c8ca63f0ed526435046877482aca5e8909c076a83ba298f0464e85ac03ee2151907ac12550d2c8d2e43360336c19ec069c049d215192cbc12591d3c25e7131081da90b622469504688bc03c821dd706c301295124e8e17070f811f838f479c64c2a25ef5302a1a591a5e866c066f0968d1acc0c1712c62184861d41739237e8cd7466d219c10cd80cdb033881a580d3c0d5b12d4a2a38158c0bae430905818200212554bde8696469721a610cd80cdb066f8335c19ec0d3b034e019e812748490446b812a00818857642ac818642c0c10010b9c8ad7456b22a38151e120f02ac107082e7210d02e0c8440022f022ec1afc86c24362a1fa91fac8d7f06c301b181fbc8deb037281bf80e2a0fdf4271015c0211007f047ed21fb90fe28ffe03f921ff81fcc8ffb07fd03fdc0ff407f807f7096d00fe80fe707eba13850d0c8d0e4336033780d2c06ac056ba2b59151c66fe1fd48feb03fb23fbd0ff28ff643fe03f6d16bc0aa702a307ec856ba96994b2c46fe15ae8acf42ac25938323234ec1adc0c9642e10309c2c1410050d8406e2071381055133664fa16dc2baa209a335e411a1c15124f05ce48dfa2b180ce09e7315d71c7a082b1d4b094b05ce434b234b90cd80cdb06ab01a7100ec1001092a8a4f47ff8203c0810040904478112008920896024e0395c1cbc0e6a073781cf81cfe874203a281264472c95ba211091c6149e852842e7293484a3c254e43328199829388e8f46b7235bd0d70850e03360336c19bc0d37034f01aa80d5809df12a9a162449a20e7752850bae87ff892580e74a0235010253d929c894e90b4a2548039d22d7c747c5c000a50a52b0e5f22d5c1cf48aaf0c9b039dd0b12253b0e630731473ba72a0b46c5c01296c14a109dc1cc63cc822f00eeba2d28347234790cd80cdb03588355c1ade657a0a50a52a466b0e8f8747a14a113be1e4446c3041794946a4c4499b0b9e50fba30180bd82b7a086824ef128485c190d848d8603920401c1d1e8528428705c190d8a86c6038a842202aec85891251a39dd182c93360a5085ce4332852711d1e8d6e46b7a1ae10a1c066c066d833781a6e069e035605c19088c06c5439d21b180e2a10880abb2162449a223981cef05a51270a52711d1e8d6e435c22d7c16ae066c066f01ce91cf486960356150a926b23a3d0c8c8b5f05ab81ce90a90122d4d520182845bc325a1d1e85ce45af82d5d25ac1310294448c90c2405580b030b6b15d505890919239dd21fe8a8e069ba75d90cd80d6e29390c160398a57b01cee858904538231d1b348d9e46bf81b101c8c0710080384a1c5cdc1ce91cf4a4ac061fa1848175c8d56433601a588d6417390d628d664336033781aac0d2f05d72156856b417390b121232473ba9269182e06204358a6dd91d1475444744824e1b0c06c249230b5f10bb057744334415e43702e6a08028877043f8415842d040c824aa293d0b9c864645d72184417be09b7434221a150cd80cde06b70349c192c851002888a678200235591ab6866c033881a100d2c067004dba2b593948555a0c88a46d0c8b06445233864585cf2323918ec063c42b306c20b711e4485cf2323918b6062c05dfa18e8329428e899e441dc200455d82e0c9082092a8a4f46ab21ab10cd80cde0349019f0238a490a149e8c8e52092325c483e0f5b07cd83bec0eb0073a07bb83e7847ac052852102161048801e424294228e83c841005092c85284647228f80a680cc6079b21854484c85fa0322238f90e40872146bf836180d880d960367072bd1b8c095e045fa22dd086026fe092a90f0061fa24e90d62845922af1e4520bd058a024b214a12bba219946c30379c1c360e1f08a222e6912be0b8741f123ca42c2240f83921fe78919016280b120f5b07cd83bec0eb00f9647bb83e7847ee85fa11de279043cc81e4451ee036180c8886f1070d88ad50b8c8c7b149d0c8e4f22236180e480652465323f082c507bc82942323947789e410f32079110a680d86037281ba00e4823d70329275a918cc23dc0643a19640f208452213b0e3e4390a35fc0d880712474f0a4f44ed0f36824aa355d0d588cdb066f01a240cf80d0e049d2138408b2275a46ba8d86039008ecd08028b9e42a102a1826d41ef2092a8cf6067f824e908f012da0a508c8e4f20829ed0a3c0652472328bb8392423b90e8414a1191c975b032922dec0a3c0b9b470f21b041c9e1e6a29ab0c7a0a0b0dc6084408da5327ca153137f05ce4358a1ac90cd80cdb069d835580d38058142ac02eb9182c43fe13b4399a0bf40644463d88da91b0c0e1b02e322b5822909ce8527a14c4238a94eb187f151b08190d5b4a94a19c40ce046fe0cc2a381490406bc8200212550cc28d7a46bda1af919b60cde03388336819ee0d17068f81a0412748478025b227f91234a2b7442b013c111b610320dc48b360a508c8e471f235fc1bbe0e46032921479113c1641092096e61a8d0c4f0c8b16d7191d0a4f44ed0eee831505e5824b214a145f68c660e2e26d044670893b051b823983a1a04944643a19111b4e86d4436aa313c180e0d7f0360836180f9c9057437481bb00a900589027881f5113de8c1604cb05e58e7a9ce9871f21c891afe06c606bf036bc1b5c7282327c9088429d1ef5200f06c549590bbf85cf21b881c4e173b1375208d46011ca8022808bf862d064583620dc6820b040c87ff8f3b8e5408bf864723ffc0fb09e7d0f7a8775c211006524493a120446249c43062b864585cf279f445ea863c177f05ce518502eb909a88c220b9c8b9f4599040044ff22f9910b423ea19eca2be433603058b6e447e045b8852e184e79a20a5084ee0f2d1d0f0200213c0456e89fb421608fa8f3e8120421101c430c890d86456b0daf436ca35fc1b0c8b3e0800849542e7229fc0a8007550613830fd0d62866c067b034ec127485c215ff0400516404958803a39190e48872646bf836180d8c0da70361036d8459212520c6a1f7209e08ade0dc00e3e07139dce8527a5c94145e85f639b4125a0892089611618e7a883f24888ba14309c16fe20940b051dd71156892782e7233d90cf8866c066f01ac40d586582149e852109fd0496464721b641c3e07240252a4ab05cbc35fc71f4125911fc119236c30a4f5066014a1173ca294114a88a590a7810074e0a239190e4885e006bf836180dc00e2705dfa46c113343a6e44c08a3243a2293e0a509bfe113001d9944c8a28b11360527044ae70520a8c04964527a173944ae1c1450468775c199c149c4493a35b91ade86b843360336c19bc06a2035401a940d581ade45d72313c0ab010980252a23f811fe07504d9b0eb782e7235b90d70866c066f01a580d5819bf159f052843ac2301c440c895a0b9c8b9f02f0026d84388220e510d8889844988846440c14a2411a1dd70493a10054138954706bf879c50dc00432137f052842c48277c0eb48c160cb382a380c4086b246b32336c19bc0d46069782b3d155e0eb743b3279140a508c8e43788379c1c3e0724058f216410b6c0b6b062784211172e9110032f017100ca4851c05270a7b821a086d11acc8cde033c834bc43a00749444701d610a902b5e149e85300a4e286911adc848803360339c0d2c221002c5075882a4010e856bc87a444088d8603710389c0e4005285102a13b874dc77383b341b641c3e072408a222e6916d621b803ad23058152c0b1e43512536c6a341005173c86c20371037dc1c4e0bbf4b19a18000adc855e02fc81055084826fa0802843410f081d61110e087e020aa56383b3487552dc486c2491d236180db2072408a2286e00a90075a50c4122f8527a1d2543a0a1cd429821a48527a246d14be247a19de8679433d219b019bc0cdf06ab035980d30767a0b0821c04223016183ac416180eb0a1ba46c3037dc43321d9a0a5089df38b5049650c58c8e84ef8823507a430fd0c409081060b01d69161e07584d520309c8424129508fc10560abc105615740abb05dfa154420ac293d14cc149c46b724820ba848670200c2e6916f4497e087c0886082b0d86071381c810b7c2efd092c8c8e43892389d1afe0d86038701b640e48114445cd22de80b781145094b05284a4e21d991adc8a1e033601a88163c859045b58313c8a9c18a84f3c19190c940741075f84a5129d647160802958e043d0110420ac19b019de11c02a5d0b9e50b3871610c8a856e456f22fbc17ac2efe2a942e7a080084350437840c82002356d2ab28671021a821bcaaec2e79191c8c7a063b82efd18ae194a092a8f5b03ac01ce849d41005173c84d804d7873085dfc2e79133c099f411d20cb109c2161022e68d86036101b5409288927509e012590a50979c053da5954b7ec125912de04a54be20daf8200a12590ecc07ba03f403c5c0f92212f5092a0ef8527a7ea03aee731e092a86b14359219b019b60cf6067f12fe8200a1259191c9e7d0f7a8707c41f68da7436aa35fc1b0c0daf06dd038380e520e1f08b9a129511fe05c40b3d82e5d12ee8b7603292841c116c08ba020aa23a9081c2e790c7c066442fb05a485cf22efd154c66020c240558160d0620461fa305cea8c41ec200c27683ccc2768797c826053dc29ed146c1e42155e2b3e0b1211734ccfa4ad5232e72f641c88d7f06d381251124e88ff0240812950db28d8603611030824b236bc1b7404a54200a2e7911fe05c40493a73a51b4e8d7f06f7838181c1c0e3b02c60168917de20cf42188abf8294225dd21f0825e13b43a7a0b14117346c301b081b4c06d506f701be41bee04944493a82d108028496447506554082a84a54433036bd15b48d7f02ca174a8200a12594156a0a6020aa11f8094a918e44f596ea905301005173c841544331f738200a2068108e1633056d2158111fe04820e4425c44b0b473e024b438580e1c825a182e19623902323a0a4831fa172e9c6e191d16ec1a771d51187f0646464b235b9357e659e3c982efe092c8a4f449d87eed0a641fed1001280900ecc07ba03f403f381e2e0e8f03e4881800fa0a074436aa36181bce058a0294274c03a7e29ee0802849645cf21251124e847204ad8239c0b14158108a2210551b0c086606fb8389c3ef0856e456d22a7893041584353885284fd4279f43dea1f43058d080ac14f688e6024a2369d0da886d5436b235fc0d820d860362035f80dd20db7037601bd80e0c0e3a072781b381b8c0b9e501b280f9179c72fe08028b9e431922efd3e4c1e4c420aa17d0f6ac10050a508c8e427ca27d909e2899e028001494082a9ed50ca5049644ad0257c095c8066173c85e602f504e09007a01c82c121605155e2e1a0b9c8612030c043fc5d7423983c6a12522cc21032092886d4436aa1b041b0c0db7070f85b5025841700155e2bfe092c8528464721c491c4c9e7d06bf81b041b4e06f2038703868390a12521ffe07e4429422398146e049446d3a1b510daa8dae46bf81b041b0c06c6037481c481c8c06ec06f381c883b8c29ee1ffe05840fde01f913fa21fe61f350c5a0ca51dd84200a12590a50847204ad8256809581e41053da78a50e24871546bf81b181b4e06fa03628249d082a8866377d0496429423ffc161c1fb547d3236690d9c8d9e4453035fc1b0c06c4038901b540de8049442390256c12b41e2914f71d303f010528451b9fad87ff879282c408c786a7265b46a7c1610eb6c2f58179e191608028589045fa1551103422de3cd89e360fad87b613f4c07dc42d307d0824b214a13f3c895b024a21b551b0c0de73ef50496429422e79191c8c2e0fc122c3c3ef20a7b4379237991bce8dea46bf81b041b0c06c6037201c301b9e0718036a81c4409288b97425601719192e7dc20a509d373ef5052842c2074dc14f69d3f0c378494853da7db8b66c2e7922888d8606f7037dc0adc8ada45e785568271058743cb412591b4e86d4436aa74fd1afe06c106c302c3c0dc8070c06e781c601c3e1cc60e57a257809c41da40f2d052847ff879f43dea1f25424087d0c14f687e44fa4211c8092886d44360836dc191c9f3a4f9303318329432393d681eed432922decf784379d3d648d86023901b5424a413684dfc1919192c92262ddb1f304f5a211c809288da7436aa35fc1b0c0d9603671ef6864723ffc0ca49eed4239012510da886c106db81f9116f653aa0a508c8e4493a369d0da886d546bf81b041b0c0e060707036dc1bce0e1f053da28f83db09d3f42c207c1c3e1a06524f76a2decf7fc3239192e0cc70e57a2d1916ee1632191c8c66066301949194c0b7b05cba2df8f7f411c8a7541ee81f9c07e80527a1e8513b406150eaa0646844f9e6b87232714d1afe048106d389278200a1204167e799e08028c8e4f488249d1b4e86d4436aa35fc0d820d8606bf039181b6e06ec037b01c181c9e06ce020aa19493dae0fff0fc91d3f42c50100516f61ece02582239c3d088431117f049645cf212b03d881e84455f02efd0c600cbb42f509f68f5f818c4165e8cbb42bc855488db8317c597c10010b9c8646453f815001eac0f8603e305d1857fc3239198c7abe080286f248320de78200a14a1191c9e910493a369d0daa8d7f06c3035f81c0c0e0e03670379c0e040e1f020aa29ed198e0b4642d22163108620abb0f4aa2ddc5cbc30b8117e88c644530b168200a1204082a8d7e46bf8369cb66c10051c7c872246bf81b181afc0dae20c1040146bf038181c1c041542c6012045a3c1c491c4e871546bf836180d8c0da7036c81b14e50456602e7419c4182c548a080284154e219e3c82d307b082d307d98f1b1dbf845b88bf862b843a465dc2dfce7dc1055172e90f61afd0d7e4362a35fc0d8c06e0071f1e3783292316827cc1001315a9e312a170401420aa4844487c1255149e8646467b035b80d78093a464b214800b82668208028d8706e30105509b226fe0928895b172f0d8603710389cf17c29ed0de48de746bf836180e2478c21afc86c546bf81b180dc007153b9d08e63bb106d646d721b100d8c77423c5c191a0dc407203b9d066e4cdc1a168362037184dfc217c45fc3ffc0b081dfd0f12016187cd42e79191c9e1b45ff0781d198c0bef0329253742b741005173c8c8e45dfa18043c0e8cc60329239191c8e872446bf81b041b0c0da7038f01b0820b809274de28c7f8200a71fc0c889c640493a1c85082a8866036201bf02b741005173c8fff02c303e693bdc8e4e4727a35fc0d820d7e071f810553b901ddc177f040145cf27788177e8bfe0eee010551afc9c6446bf82fbc0df415ba0c021dc848db81c8515bc86c40df9055e05ff015b9255037de09288da7436b236b91afe06c4036301c481b8c072205cf242203640064444dfa17e05dfc315c0c021916191c9dc1462d01949198c725609f293e709e305284473012511b4e86d4436aa35fc0d820d8606bf01b901c0c0e0e0386036dc1b9e071806f38387c14f6840042e723ffc3b3a84c604c705b7c783c2e79191c8c2e04e721391196e586e353a188208028c8e47ff81d980f7407e807e701f910f921d3f42c2075e03a229cc742b881e593aa01d7f025822e5d3abe845406638171918cc0415424082aec168e8b1a0b19049645cf230b816f6095e0eb9a586c2724293d13b41e860c408aeb491586b2824b2257884ec2a7c20ac293d1ffe09da1e770fff058705d147d3412550c8c9d51061fa1ac50cd80cf606b701af012749d0f192d052843232379c1c3e1caf453da2e5d194c0a3e05bf07544187e9cfb091a06b18cc58646824a2369d1afe06e409c50c0624c10c8e470f81c90228a2e5e191c8da7070b01c381c7c049445cba74b4643c32391b4e86d54847a35fc1b0c0cc7072316d6824b2379d1bd48d86036301b540e2264f6092c895a04af9619832d016542df4377c527412593a3e9d220252a36bd1afe0da7071f1d1c824b2256839a612520a508a7b4bae8de78e4e8494824b214a11bce0e1f053da25d85cbc14a1191c8de7039216ff8e63a2c3c7d74293d148e73f6092c8e3e439021c891afe0d860363035f81b5e070c070f836b80928892744ad87220a70c1708330c18a4ba1c30fd0cc294990d630d7e06d785a00252c1005092c88ff0240812951b5e86d946bf836181b4e06c20aa38415824b2249d1b4e8d7f06d7838181c1c04a542c6017105a341710168c8b26172f05b11f9f0cd60fc11680390104964e44905c8cad07e9829422668146c13e20dac86c406e314f28329239191afe5d2e124e92a50a0b0a360f250d8606f381c90958c72f83e843239192e53b2146c099a13df04d0082b08ff0abc0b9784cf84e082b09aba86c301b08b5741005092c8432023f0129512b6095a0e57a36180dc40e27084409bf8294232391bce0e1f0392029ed22902e5e1b34977446bf81c488444100108720ad7441d84dc824a27220493c2ffc322427b8643c1005092c84a54487a11c80da49760082b10880c89085f023f01295095822fe173c8d7e4362a35fc0d8c0e3e038a9b89847f1c448200a12590902711a12b6095a05cba29ed198e171a11cc12961b5c9c6d436302ff80e441912092c8528464721251124e88ea02390129512de04b8053da2e5d197416fa173c8da746d7235fc0d8c0712039102efd0c021912173c8d7e4362a35fc0d8c0e3e038a85528322418d40c6870d60b14417a0b105a360e401b8c45ff06448527a28fc4ebc1005092c8e46439221c991afe0d8603630369c0d840db6024a2249d082a88ff023904a58200a38f90e42872246bf81b100d8c0d7e0389037181b5c04154c9f2211824a417390c8c8bae4e11a3559197c5bb2149e847c02901564824aa293d0a3010394314813f00a4009e64238093a82e722eb918dc92331aaf049646bf21b091afe0d8606d381b64092889274473823fc252c1001092a8fff023281198119c08cf049b03a5c1d74075e43b003b1c080a04980dba01d613802170038010b5f0ecd05284dfea33583b34173937080c3f4358a35990cd80cde034301a200d1c0d3b035201aa41aac0d6e033c82eb917b41bb60deb81d2535d81be50dea8eb78dee813f80ea08766463d86e310b140d8620af0a4f45cf214200ecc8750463d9ba382c51bd4889309bf82ae0b3a83b325638379e0b3a0de20eb78557015701d6e84014aee8579c15b48927424a2211c090210560ecc95dd0af386ef5124e85a00603856e824b26e312bce0d86024a2451112b645ce0b9c864647ff831980be005f10dd22162837281b99064b22e18194c0b06422b02319256a986f22c71aec370d0c070322238f90e428d7f036201c481b8c0bbf44cf993e82ce21d9916fc1b8c48a30b9a8647219780ecc9b8c46c301c90228892ac22e70b9e471381c80177e864445e70c8782709ac686bf87128dbc0188136fc05ce4adba66e4323417390c240bae46ab219b00d446d8e0b9c86b1433603558adbc14a10b9c8766466b06d58175c8d564356219b019bc06a2035881ae00c408c3f43232309cdacc6d603234309cd5bc2e790dc40e27039006c8021100bbf463d0644864b21958194e2c7e0a508bda028706c300c4086b146b3219b019bc0ceb034301a200d320d3b0352019e41a5e06120d96a16c4362a6ce218bc08eb0643a12510e4486c61b5d09274707235fc6d3c1d690ab06cd60c6c2cea0b121af64ccfa4ad516fc186f091d0465cb5742e7935d81b1503ad22b7c0b121b1c082ba36180dc40e27039002efd173c993e484402f5c322c173916ae0eb742ad02ce90be21b0d0b0305583623060204cf81b10d8741518567c293d0a1027ea1b8c138220e6116a0c8c86090d6281848336a0c3f4358a19b00d1c0699069d81a901adc0c96432f06b701d6e8b570d7281d2535d21af50ea10adf15ff05580567a1514341c075a456f81624254692860b030a4f42950295cba84293d0a100521031a04fe8527a6b680ea08521031a027fd09a83a7a1ffe05b9163f055a06338b3a832321560159e9ad4465f8434057fc2e7916740eb7463d81208124e8da746d7235fc0d8c0712039102efd0c5c321e09d23a7a0c8c8656065381848187e9abc0d65066c03589968827104e5866d8351858fc3dd81d1e07ca35510c17192d06b8192d040042e7266d4342c0c3f456ba2b590d6285590336010311aac054a175d0fce353904004567a1064cc4c35b90d70866c066f01a580d6206ac0cb90c3f820021e301f9e07e90d24a17800a901a51056ba2b3d08521a5f0d32846fc0818877444170106035048d6e4336034dc0d62193c42c4866b87d741919293806204358a1ac90cd80cdb034301a200d3806ae02f2a18a0192c865e03cb264f109c2169042c4836181f5c97054575a309c0f428a3e02bf09d682cd0b17866ba19b90cd80cde0358856c0310430581f5c9a5a0f2d06b806ad995d82c485cc0118e86ce46c305dd10dc4172c44cd11b0834b234bd336a866c066f035581adc0d6632bb040042e72191933ca9a1705d7235591aae86ac46ada19b019b60cde03388339c0d2c06b1035281ae00ce0149c061fa687815ac8acf48df857b80a8c054903ba210e91f5c85890cd201098109e0c96432f01980197c12a3459d816b03ee4100134340ad742a493598323246fc33485d1a0ab0685219ae99bd0cdd1a0e07d72683c15ac8612336b19f634150c1702a302b3d333a66d60b120612020021919336a0c3f4567a1ac50a92066c066b835781adc11bf020621dd13348042602140672464b410012938861806b7a1ae10d7299b5066d8337819be0acf434f019b81a6c054602a482b7ccc1c173933b6949c46b721ae10cd80cde035881ab02b6e187a0b9c86204358a35990cd80cde066b81a641aac0d2f05d72670d0ab00acf42a30152415be06123313065e030884a8d17cc85ac063387dc820024a31245a8ab72a170558175d054a26b3066c066f01ac40d7066be0d588cde035c174682ac0ad6834b234bd0cd80cde06b703598293830fe08008c16054701879159e8afb021482bad105c10320ca81796182e19963279049544b3045a86138661882ba4640493c17390c8c8bde030882b3d29da325a09c2489e0b123eba237e8cd74337219c10cd80cde033881ac40d700d5b32bd0612061399738200230fd0d62866c066b834ec0818884e0b0305c01275040145cf212511b4e86d446bf81b041afc071206c781055177e84d2084b1967192d05ce456ba543456b42eb90c22325a0cd80cde06ab035b81acc657a0c2430fe0b9c8d6e435c219b019bc06b10356117c85d72184461fc30fd0b9c86464613966c85cf2653c647412591c7c994d22f10401436101b54124e8494423f1078831281898643c12590e40872246c301b181c3e0dae05cd212e0493c64e077f410010b9c8a7f0c9b0f7a8bde8c96884404e0883284948c95214a1326e0a1b0ee90aaf326d050e0a510a4f42a3062b5159e8cce0697a45e4bdf43239192e0b7b267b10e5491115ea829422e79191c991c0c81a18940c4c0ee743f4a33580b6210574643a3618390412590a508b9e42ee02ee81f9e8772466b016c420ae8d86036101b54124e84944b57261bc1b348d9e46bf81b101b5e07100b1b04a584b704a58200a2e79163417c20c7d213240f18876842d89133824b214a1191c988603ba21da51dac0771077303b6819ac18db449d81148118e8d9a46cda36791afe06c1036201b900e180e4606e781c600de80710053da60bd192e4e3e0802849642942633014f686f2437a235fc0d880d7e06d783678094a88c64b0d1008864726310300608c64463a6034114e18130ca504964527a3239192e0ca60c55a12e412ec076a4463227681b3c86c4038802e690b988b5702de03b790edc8b0e02a3062b0155e5f620bf45dd2080284964527a5804094a8daf436c21b651afe06c106c3036680dc006f007078381c118c88c74b0d01630114e041542c3029390ed4876e442f810c413b405460c4403b79155e17d842fd173485ab831ec5a3c1005092c852845cf261b50a840a8602ec017680f948cd602d884179266c12b546c3029ed0daa092744b7861bc094a932c2c1d049642561737824b214a130ae0796466b016c420bc9336095aa361814f686c2036a8249d2d5c896f06cd236791afe06c406d781c40b13c1005092c98464803a39190e48872646bf836180d8c0d9a0361036d8118c88c74b0d01148804c12590a508c8e4c16224ec08a408c746cd2366d1b3c8d7f036081b100dc8070c07230373c0e3006f40388029ed305e8c972d990c8e432921388b1341005092c8528464725f390b6205ac03dd01fa00f920fce078b81f710b0c17f80c0182319118e961a0453860340ca49813053da5ddc37941259191c84b90663812952e5e36be092c8528472321c991afe06c60379036d814f684b9094b04964294232391b348d9e46bf81b101b5e0e46037a05bfc252c32982fae0fae42a317ec8200a17e809c0977404dfa266c118c8430082b0a4f432322abc0f4289da030a85f610bf4150546aba1ab12ee80cdb066f023190d3c06b8022b02c1916fe325a2ef05b22114e0c1b0463a36691b368d7f036081b901b9e4276092c905e495aa59541b0c04a54b0081b541b5e892746bf83668b57414a10a7017bc051b07968b642305c31045e5d16ae105e4bad85c3c1b0c06d5070381c202f5a17af076d01630bd5c14a126965e720a508a361dd704014294232392f380769451d828e80ca49163063b02e1c118c961a05a32217c20ac1259256a892744ad05e10b5741005092c977f42d884179266c175b095aa361812b40da6036a81c80124e97840463225b810be130f121f0c8e46cf2458d0d880cba23270528451b07698200218542cc4931642a490728a770acf86bf835f81b5e402608028b9e46cd21b391afe0d8606bf01c480dc409bf42702133813360bbf426c8415890388c788df815182b444674358c1618a8541b0436042e6d2bd02e6a1b0c06e229e50e464393235fc0d8c0d9a0387036d882a41881187e8c162b6f08f713fd17180e930400424aa11240894275a0dc053ca0e1c2e6e239a3c6a0a50851e2e130c27192d08a6118f0c1702db06588527a19190d100d6e064b21850148c275a099c2efe19ce06b108e4087684ad85a30463c11584ebc100509c089bf4211101a860b117586bf838580e1c4b1e173c8c2e05dfa18110e248d7f0e2d14c90c8d040042e72335c0d0c068806ab02eb9132e040c4270929e824aa293d096447da0800849542328119824742e69173685c42ac310f61b5f170c080115f842e2123a841d0490846b8255d105c124216f632ee0de4903b088084018294232391bce07240b718a7b8286052883292149853dc45e037945bc0323436bd0db286da46bf836180d8806e006e70389c0dcc04e22ddd068806b7169f8b738b9e86b72488861fc2f3827c42e790dc40e272517099a2c930cdb0cf10a4f44ed0776851d86528200a110810f610560a5095162db715160a5106b10c410a4f43bb2276808885af60e4812ac2289095f14f7049642942323912be051e09968b97823904158473049485bd81731173685ac0b8d0646455782b3d0d2c8d2f4336033781adc0d66064b2309c61fc1dd92d1485840b54a401d1c8c872446bf836181b340da7036105aa0124e84944200a2319118e885f021084158b4f216c00b0c3bee0c8c8cf7467da336c0ce20689035d05a4864b45a7111cc4ad6092c852848b9a36180d8406d5081b05a00094a967c2c1d0a4f430a10e68294228d8133440aa114e231e1b3c928817370a4f430a830fd0d62866c03440489d147e0eef48260eea8200a249d0928847e20610a361dd5049642942323912de05260493a369d0daa8d7f06c3039181c3e065245bb0b97887d0bae864b24204adbc1364959c14a1191c8de7070f829ed197417320a9248aa155e58d6156c2b5a08a2057c48ff08c78200a23191b348d7f06bf036e8082a847e12ef04964294245cd1b0c06d50493a12e012de0b9a453da1c450d8c37aa236004e04b1b84e5824b214a1191c86e503740379c1c3e072402710139514f68976029301731196e194a0bcc2efe09702e6a159e91ca1a5f0b9e456d22fa856f412591afc86c246bf836181b4e070e036c812512af02e6e092c8b9e4647230b8192e0cc702e62257816f404e444e7217a830741140463c1251232045122a2814a2080285b0024a2249d173488470487a2cf856d414a1191c8daf436c235fc0d8206f2038701bc014f68b9a46638a4e836086e1824b235f90d848d7f06c3036680db208c7422904a5824b232390d84923a46c302e1c0db2072408a224ab0252c10010872561e0a5089de0e630686034410cf8844130386d3a1b551b5c8d7f06c301b180e240e46070f81c88aa7c1be91bee86fc46bf836180d88071207230387c0e42553e0d10068e06b5813a513f689fa430a023dc6374293d08f0052013f50401424b22e79094a8daf436ca35fc1b0c0d9f06eb81b08082a84c802650531909f08c5e08ed0612175d0400466b81031134e047a2ac90cde035c149c83bf2301c08028b9e4264013240efc89be45af81b810dc48dc646bf836180d880e46070f845110e4255de0bc20615187d05ce42f704d6866ba19b90ce0866c066f019c40d6206b806ad852708be42e790d8a957643630180417fc0715177f086e081904004206221d919ae866c19cf049646bf21b091afe0d8606d381b642288849444ad84a589818b9a86bf21b0924748d7f06c3038f80e4813032289052844ef0f1a82002293d08f4047802062435d19ae897b2aaf0d160347013c04fd41295170e4ab2134e1032157415ba0ce010322a78100213bc3c7a12f60d564a94a19b091ec216c206432390ca485be463b8317816bc321e173c8b5f05cda2e6926068bfe03008bbf83170bbf82d8811d024a41005173c8c8e426401324099404f84503a3168a654335c253a10320800864647ff823d80912040c42a4815a9166c0b1e42c8219502dcc247d09208479278505ce45fb94dc824aa35590d58866c066f033bc0cf854661ab62eba237e906e2a0b05ce432321818181c30fa08dc05492789093a48e2811e448fc13b8775425a82ce413b83c84100115ae8ad64a8521524156c41be0bc80bde175d0549081905ce456ba2b590a90055a175d05ce42fe02fd85d7412551aac86ac46ada19b019bc06710677819f00ce0093a48e2846fc08f2246e0c2a3cbe0c2a3cde08028b9e4264013244dd4527123e41a5a16f65386244433da113e12c2173c8c8e463b831e80ca48bbf439223618713c17185cbc35fc1bae13e20b18168624aa1bea17f42eba0cd80cdb06b701ac8293818821b0c1c92191c914445cda36180e1c914146bf831681c8c194a0b620b5f1db70c770ca5068806b7040b464b41005173c84c8026509ef8200a14a1173c8fff029f01508150c0a8702a202ef81cde075603be03d5c1eb407c243e201f141f1e07c80207010400bb005da099603b690f948cd604ef9498824b23239094a84ba02e2811810ca485bc08ab0a8f08190a4f43232199885fc19b035e412550a5085ce49b501ef1279e05a80a2422d5c1efc946d0a24829ed147c052409d0a1e6908ac147142fe02fd8175c8d5743562336c19bc06800344819f01a1c11c50a3a212981274847902e004b6892f23298244c433a092c8a4f4a09214c09e5437991bce86f44360836180d8806c9037103678118c88c7422b04ad80b9c879a42c302abc0c2a144c42fd017f017ec0bae42702355d0d58899a066d8337808aa869e034d015c4970c293d282485302655134b0a510496429423239185c105e499b036180da006e206ed01c8028580a7b451b8147022c608c649eaa12e81734870e46bf81c681c8c0729030b0194918ee19920a508534029281e692840942342fd019110a0226fe149e94124298141b892f2316827ce847645bb1125824b23239277a08c742560257827ce8b9b462d12618527a1919279a8666066702998192c8d6e46b7a1ae10d7286ba43360336c19bc0cdf0338833bc0d2c06b1034f019b81a6c0cfb08df81001092a852842482247d11ac13d4082f24cd81b0c0dda039004f950a6813e7462d04979094c4742190e850009f30400424aa14a114f68a37028e0458c118c845603cd24f550962093a446b8161821aa10322790125a092a8b5707bf2236808f224ea149e89da0f35138b09d0a12590f3493c00252a1b610d820d97116f0ad748da8490847b011b886bc14a1146e133f4294232391b348d9b46cf235fc0d8206c4072301c001c9e06f40388029ed0a4a065245bd831681736933b065da16941ef6860905870151821e811bf245b0496429423239118c8d9a46cf235fc0d880daf0386039180de807100252a28dc14f68525032922dec173685cc45ab85c6824b214a1191c8c2e02588149026b00a7b428e04dd4118c8d9a46bf836e80e340e46039484b510ca484b8063b81858332412590974096e03cd24da50b4a0b4f082f23df91b0c07080b450b5f26730400424aa1618239090f0087a03599238a093a48df833780cf20d2f024822b5911ae0559081906f4499b21b100b4a0b5f05ab836780f788f7e499508c686bf81b041b344cfa146c3c7e11b4123a092a8d6e435d219b00ce2067e067d824e9238a08da12af12b6118f0d97267505c60b99099a09c908a615ed08b7118d105e456d236186fbc1bc90de88dea46bf81b100d8c0daf06cf01c4482a42e1c329414a113be4ca608ac4bd2092c8c2e096304bf511fc04a546d7a36d91afe06c6037001bc80df40716071f01c98200e1313097b12b582c302abc25ca30fe185c0491056d04b290a509309053da49790a040c5a190f052846472147013dc0652463b8c878647219150c88865a0331065284ab893a861704b811afe0da7037001c58124e85b002d892ca83cd21618155e061508e421ac51acc866c066f01a641a760d2f02c0a2b3d0a8c2b7e0d62866c034c834ec15be1606092c852846d7836e81c8c04a548038149025a884ba094fa16c43e5414a1191c88c644bba36790b8a06c4032921bd00a3829ee0c0804e044cd0f1f82df05cc82942323911cc0a37095b0231d1b348d9b46cf235fc0d8206c40723036dc0de81007255f04521e3f049448c8105e84cf8bbf83630715853da1494329429ed0960852505bd86528252a28dc53dc337869d436180d9c231e143644ce1b4e8d7f1bb70c8e490f249b40b78194a211e249e252a1002080085ce432321a201aac0bae485f01820240c275a0b9c864643030303861dc2c1d0b0a2b7e23602efe16ee12962302188209c091b006030bbf8362071085bd11978242812590a508c8e422b023191b348d9b46bf81b041b5e0dba06fd839180e000570080382bdd0af488a602de0458d094a865245c710d88200a39190e488d7f06c3036680d8408c7422884158200210b0085440be21ee194a0c002efe0b881296092c85284647214900a4a04a54329236d90d8c1c9a1afe391a080085ce4263026380e5c11c5430a843f067bc14a11bae86ec46bf81b041b5e0e4606f3042708fbc47fc463c24e90a44299e192c8614219d094f14cf0cef23810400487a040c86bf21b091afe0d86038701c90844c47c864b4336c35b43ffc0e74858a1cff0b0e060b02b5d2300188219b61a720b0c11c848c00ad7830a84e9832321850217c90fa192d066c0d63066c067b11c588e284908200a45111b0c06c2020aa1144118e8d9a46cf235fc0d880e4603881142836021b04369410010b9c8ab7042d02eb9123e8d5643360cef889306ce842b04e982e722eb9217c05f209d30586159f068609c30d7f1b3511491b370a3f135d04a5420aa1b651b0c1b0a13be14a2200e29ee0968299e11b4040c4477893a83360d6e824aa17390c8c86060607018200e820ebf03cf230ed0d628d6643360337819ae0cf60344019e4237e11c5048fa124111b4093a425a0259c4eb4103108f208d712750cdb1adf091f424822368127488ef0237040c845383668463c2298252c33781acc0615238d083a23830586187f04954527a25ec12f424ea0b0c2b5e11b4124208008436021c040c830a0c968533a19e519bc349e133c46c2173c85e92367067a466f869885eb0cbb860d0134427342e7909c08beb13750b6f12af0aaf15ad040145cf23239185c0424057ba17a80cb809c7183d0b9e42a90134015ee85e609c10bae43360d568336068e866d8d468647230b887ac367922c686c402de01c405cdc36180db212961b0c1b5610bc231a0a508c8e46d7a36d91afe06c6037901c380e4c0a7b45cda2e690b78452215ac8d66466f0d2f820aa22d88bd42eb9182c18820878231a19bc359a20e212961ef688a71e3f0fae44538796824b214a1191c86d906f38387c0e4811444252a2e6912ec05c5053da32e8329436181bce29ee092c8c8e46cd236791afe06c406d7839180e2004a54329217145cd419b00d0c0688219d0d860d9d114146c311448200a2e790a840a8707bda2de8173690fd15ed06c10e010cc70ca50d861bcf0d861c3f05c50ca50e1f03920401c5cdc2e791c4e072005dfa321d0be8191613ec8dd746ed235fc1b0c06e4037401388272410050a508b9e426401cc01d340ef7078301da113be0444082f226e91b0c1b8a08028b9e45cda1c391c3c8e1f46bf81b041b0c0712038301c800c8a8c8742fa02efd0a8405440b2d0a4f451f8142027f431ec190e840145cf238f90e428d7f0362035f80e240dc605dfa422009b009bf421e0110020ac2a38575c41f864b443343804336c0d1213a60d588cde0d7110d90a510e4646bf870e832c8c1e82e72191919ae90ec217705ce4323233d9215e866c03030303881d42e790bcc05e80c8b0a4609d30a4f483f030fd218a852c06b7a1ae519b60cdf03448343c839c41f8865c23fc0a4c25de08009005092b061502ac818790ad2858142b90adf8270902f827089d683608e1e836086ec82e721919218a8c0e085f2420464b4293d0b9c8646430f230fd0c0c0cce192d05ce43232303884f4293d0b9c8646466ba19b90ce0866c066f019c40d6206b806ad90a38527a17390c8c8cf6433e233ed0cd80cde033881ac40d5806ba083f03259199c1081061fa30985d7413884e7412590a50897f026104a586d7a1b651afe0d86071f0389c21101916092a90850c8d0da7436aa35fc1b0c0e46070f8401c5cd42e790c040bff177f0649127504954323224dc64b4293d199c060a0c410a4f43330185061fc249d092884810475041582a302ba9163c841a113d04e109d3045808190d7f1b5f0bae42062356d0ce219c208028b9e426c82fac082a884609c10c160ae9095b17370d7f06c3035f80daa04154240892783920401c82bc10050d8406d5020aa1200493c1b380db20e1f0463a2319092c8b9a45cda12e812bc12960cd834de092c8528451b0266820548d86036c81b940dd00de7039201388200e04e4453da11480a4812961afe35fa0d62187a149e851805078a678200a1b080daa0927424a2120008e81056149e89da09d10a4f4523018504ebc1005173c86c2037101ba81bb40e2704dd2138117d60bbf45e7027d909f084740278a26bc20ac1005092c8b9e44cf0267c177e87124713a1c551afe0d860363036680db206c5046321295116c10560a509004191d100208190668033506528337233780cf824ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19963 24058 == pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19963 24058 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 113, 120, 145, 169, 174, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b87 b90 b103
