import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 12550627475) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 112713432342661) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 64327672078421)) (.fork (leaf 64327135043605) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 69826975162455)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4227389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1794163) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f1050a4a2a63e260d4b0ba5859cc2ee60deb0b4d8a6c2765317650f898334c1a4a3d29850985b641236167306a54e4a62f920c951ab082aea42530c2306c94f8a66dc217da9714c5d943e26178b064d8364c1a4a1e250b4c4f0a63e260b0b0445859cc11e60deb048d87a6c12860a131be4c5e0c19a60d929de4c5ae419b12bc9960083252679308ab04798252c15b12dc9862485d94174a1f650b64828a42da521c986c18ab2412361673056587e641b712ac985f687c4c18260a13045e85e8c1b720acb0b65859cc12e63c49064d88dc26e931f130539835cc2ce60b73048d8f12415363b709aa4c2fb43e260cc3063b8284c68e2091b1724c59cc14e53649937882a224c9320f10b444e9261b2617a306994c92617021f710b644f12617da0deb048d8250c1a7a0c129424c2fb43e26238904a1834f43d060c131dc4c364c123633898b398226a47131f1306f585fac2ce60b73044d82c6c1b2617a306094fa2613520bb89744c2e0411e216b10b644ea263e260a7306b9859cc16e60deb048d82a6c128628898609830cc1b25208986c9823cc3d352f0984b98326a6e1317650bd285e0c46112b0985f6896c43e25230985f682ee4159616cb0b39825cc1bd6091b0bb58250c5c130a13046e82a724c130bed0f89823743f86380906c94f026132217c89604c2c6c68130b730bf589fc2701317650bd285e0c12860bb906f58dfc62ce60aca93f8c7e0c2c1a174295f8c2fb43e260b0b0f858222c2ce60b730479837ac12361f6b0f4d8b6c25de316c105c04dbc62fb216d89378cf5c41b061f1305058782c1a16167305b9823cc113617eb0f8d89dc241e30c490bb287da416d216c893b8c250c76e30c13050985e8c46e31f5306c94f5c617da0a0b15e882fb41a1621b10479823743e360a129738c31242eca1f130614828a4142a17a506c987f0c602134718400825843ec20b809438c2fb43e260a7306b987dcc2ce60b730479837ac12360a9b06758b6c614260a9d12d8c23743f8629b184a18c6c62f060d9290d8c2fb43e260a0b0f058342c2ce60b73047982dac113617eb0f8d82a7412860a130bc1882c63f860d929f98c31242eca25c10b6487da42d120a0b0f058f4c62ce60b731a98c2dac4a63089b0bf58bc825263090b0bb987caa426316891ae885faa5c630bed05e6822d41a561f2b0b3985dcc16d6171b054e8288c142538318b39829cc170130318400835cc2c962fd1949082e026fa31659042249f4616f217649de8c2dac15392bd1854e8cf462ce60b6a91e8c250c7ba33111058d4b74610460a129ae8c2dcc3c1525d198e88346a73a31673048d4a74617d631d184b985eaa43a3089305218ba825da30b731b68c592c19b126d1841d880443cb609ad1168c249c1bd93cd186008e5441b5a386106f68296c2c4e0927062d87cec10b61e5b0bdd820ec15520a710f2085b841062255186d087e2272a30c01052489b8411f23c510b70827843c820c5b1a488c94614b61ebb0be44f14614922b911da0827b43f120a27049385e6c3cb60abb041d85f2477231fa904184ae4618020a49134885f24157616bb0bcd8216c17b60b3b04ed820c43f120da10ba849a46149216690634820c43f121fdb1648c296c3e753491844982e6c18b6179b052d8289c3dce29611c304dc462fda1ebd0b5e82aca56231ea105184cc463e6a23118bf582dcc2e552d11952082a726a2316e5056c4944615b21f431488c592c62230b730bf548446508217c89f08c292411261ebb06438789c3dce38610be4827b43cd20d6d064a85f4c16a5281186438325260231e030b69480461492089305ed820ec2f361e5b055d82b9c124e17c905a9835b413d925e18f9a8336453c308ab04798252a43c3096505a94fb8640c20a5b1c304db8610b60b469370c29241126256106f6827b4135a27610be482aec1b76179b06ad87c1c13ce0c951bb0c32cc16a5276185248224c1ada1e6905a98325415ce35618bcd87c1a4ac33e6105244e58614b61e2694b0c27b4135a216186b682d4a7cc30a2704938349c2f361e5b06ad82aec107616870be4830c414d20c949c30c789c3dce30619600837b240c317ed0f9387d9c2eba27a1868987af42e252ba186ec824e267430d250b6948e8614aa0d749ed0c5d943e263641121087d0a734309730b65826e263431f6b10d0c2dcc15353ea18bcd8289a5d431ed306414da8617da1f1305398d284404132a185f687c4c161625c11a50c59cc3bfa0bfd14404a2862fda0bdd061e85c4a7e4317a504dc4bc866c8221209b90c37c41aca09689d90c200468020c489990c20042cc22c409e90c7e0c3daa0d430b9a82ed42fe929218bcc833626243085b06034848617da1f13151082ff47042214106c94a8862eca0bed0f898350c2e861dfd1210c26cc1b25382185f687c4c17fa38c09010c5d9417da1f130539835cc3ee6167305b9823cc1bd60a9b067588b024b83176505f687c4c16161f0b0445859cc16e608f306f587dac3d3622c19b208364c136621410ba18e3061b060a9c9460c31243cbe16c89060c292415d216e90be44dd06189225410f894ed0616761f3b0bcd8296c15ce1e271aa0cb00413d925418f4985b2272830c490f89833241b2521418bb2826cc3c061f429b20c5d943d6617830ba14a90612061f429920c7fd41bd616730f554b10616c20b809a20c25cc17d52441852882e0270830bdb1420c5e6c15753041854e8810617020ceb047987dca6f0309030f3a49e062e520dec9dc0c5e6c14b60b9b0f9d8f6063c8217f10fc44d6063dce2c0117404e60618020c5b0f9d8790417e21f889740c7f6c3d761e271d40c58c414620a4904f6837b42cd208a90be44920614ca17c89c40c5e6c1735288186f58350a61030c01062d87cec3f12084905f88ec063ce21e409580c5d942f4a17830bdc4f4062f9209510f204d406149208930f5d87eec190e1ee71600832543cca09650be482d4c3d22167105d682aa25803300104494d006170216c906b982dcc3e1530018bd9821cc16a5) (ReplayFast.packedGroup 6 0xd01044082874123a3504993ac20044de216890f4488ad42d6236d91dca8360c6e920b81045083284164234690bd18ead44b6a16730565886d41b7125b58f898246c14261f531d1c486d63e260d4b044d85b644d6b170306c94ead6128617eb05b98c0c2456b08010bb287c4c76aa2fd5149a8a2146d520d93120a87f0c560a08c105608c4541a960b6b0b6c8e0846a6b0a3904a18e4d6688208ca949ac200418920bed1d948f0a450923a89145485b24633216d9047882e0417b216c11c8c8a0d669d20a9d04a189da416d52fd58f89897a453aa0ad30bec8dbc41a9616730fe58246c2e4a1df905094a7561892176505f687c4c510a25550b3982c2c1a960acb05b58366c2d9216d9054e8e084174a09a906d485c0c2f720d93045e834ca76ab21951b2a8a2144aaa1673130a8780c572925558bb287c4c1456091b050a8284c2f4a23709b2ac200417da1f1305698ae542ce60c1b048d8284c3bf208dd04518d3a417623b951ba48ab2416420b809dcac8f9477f12b95862482fb43e260b0b044d898542d920d930ff6826a46e11219584008312417da33151e1485b243ee209a904788e0247e2a167305398985417021fed0b608b2627e2b1f13048d8f12418260a1306698c862662b17650f898a2146d520d93120a87f0c4c2a31158b39828ac78920a1505d28c7a24c2b0c490bb282c2c15960b6b0b648e084174a3e88920ac5d941426091b068d82c6c2ce6097305b982c2c13361e2b16e48285247cb080105f687c4c3e0208811a72877f417fa0a9304a1837ac2fd6167305b98586c3c160b1b0b448c6a4182534e5840082fb4153a26f105b585dac2d12167304b98228419e20b21048d85b2c3c362b0114d44d59610020bed139285a5454ca3bf90bf487fa4169e2ac514e28e69254cb0801062482fb43e260a810408830443cae0949054e89bc46e120b6b0fb587a242ce60b730ff98246c15360a1306c982a346ff139a5840085d9417da1f131dfc82fa42fd21fe905a78ab147b8a17a510128c29414261f5306c98ce24747130a58f898246c2ce6089b1b92c2c0c1b252725840085d9417da350505f485fa43fd21e1705a78ab14538a3dc50bd28d8942ce63ea89b12c31243e26089b06c98a09414260d1b1db4825cc1452099b107c4a0963e261f531012c986479313fc584038301c2f36085b055d82b9c110e20c115e44f7162eca0a150515859cc159632e894e2c31242eca1f130fb2830a4164a1e891c228282a558b0c490bb28ed141426091b0f8d859cc11e60b0b05658342c2d92168905d2826a43d713b45862485d943e262a450f448282c3c16167305b982c2c1596089b0f1585b24174a09b91be482852548b17650f898ac14750a1f650efc8fe14708b167305658226c636209b89fc2c31243e260a0b0fe5837ac2d12172517428364c19361e9b04b9823cc2d96088b0f5c826a42d912e858bc187c0c128526858fe982d4a750b17650f898a2141b2617a50bc182854137237f105154a21618921765044d87a6c2ce608f305158222c71f12b058f898208c19a60c231d7c831c26a0b0801062482fb43e2627f90b408204418221e5704a482a744de2370905b587dac3d12167305b987fcc12360a9b05098364c104637f98611831c24ff331f91dfcc200417da1f1305c0829cc50e216730efe82ff41bd6094298fcc200417da0995041f828347ef126f98b4c82b6275f30c490bb287fcc1016167304b982c2c2c5638f98b6482e94142930f985ec82b6241f30b030b694fde62eca1f131d3c8284c12360b1b0b8d859cc16e61773044d878ac2fd61e4b0fa185d0c6c820d930569899e677920a149d3cc31243e262c39139c8cee42ce60a0b06f58246c2d12364106098364c3d3608f3044585b2411e2321899dcc31242eca1f13058582b2c113616c906c982e942f06364105f585fac3fd6097305b985dcc10561e0b0b25824ac2d121e89050a826a43bf20bb9056c82f642e492739862485d943e263a390b398226c1b2617a51b2085fac3fd60b730bb98782c12561e8906148285274730a0b060d87a2413621eb104514b0e63e2608d30fa987d0c17d609730555879d27fb308011b5082e026fb30bed0f89822d46dd20d2b0b9587cac3bfa167305b985dcc113617eb0b8d8d90446e20a129b6cc2fb43fda081d060e828742c3a35691eb88a1c42d121e89152c8200418920b0106788c6641852215905098246c1a360b1b0b39825cc16e6089b04cd878ac5ce1215985f687f0c11ba2fe91b548c86418252a59840083124170208110608825246e1227990b118288c4c120c71044d859cc3fe527998f898284c12360b1b0b3982dcc113617eb06c98780c793129998b7c85e1263330801058087dc463d12e9985cd8316c2f360a5b051387b9c6a8122998bf58f2663f060942964cc200418920bed0f898f5c42d121e890b5882b0463d209a904788e46411ba1e0312f48b466142637091dc44946667120d929c8cc90643f862fe906098c8642f060943130cc5fac74330b73150cc592c15b132198f898364c1ac60c9b1a0cc25cc3c35241984008284c47d21f1b0560823cc75d12fe9848d82c6c2ce60b73044d85fac561123e98509837741a3635e984b985baa4bd30bed046e8340c7a5131e986248afc42d913ee98f068240c6dd308b51374c8c443e853ae9868587a2255d3097305554cba63f0609b89174c7e0c46113ce99a748ab24461134e98f8985e0c704231a106c94c3a615960b6b1c1082ee25ed308090532821124ed3167306f54eda612361f1b0b39823cc16160d0b1d344d5a610020c490f40824c41a620cc905db831dc6c9136698b3982c2c41e13a69907887a2254d30bed0b6e8337478d30a131634cf7443e853469860982af4123616730f754c1a618023861052d8316c3c8216910b1882f6c1076179b0f2d82b9c124e306092d4c7e6c7353085b049d4a6a61ac60c1298d4c33c41ac521a98b398282a7d530c4b056c4baa62e4209b89b54c5d942f4a178304a1837ac3fd616730bb982c2c1256)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a905328858c192a1f2506528bb8c14620bdb0bcd821ec3ef609fb0bd382b9c3fce3c1d04ec82d4c18d21f63055985a0c1886160d043c85d0c173217eb05b982b846da12ee3852482d442cd21fa905d78c38c199a0dcd1ac08277c14b61ec705a64a38e125a30629871c20041892160d13f88ca846d4217eb107885b2468e20b730f0585cac3d121f350b588c58e3daa0b8090b1c2a1c65861e5b0666828b4107616df04ef8cc7414613c638bb287cfc1b660b4517d14e18e2c623e29067a4c18e6b020cb5052d8291a5f47176505bc823f46b453ba3847c8ff34146133a38bb08798477f2374905c04d68e14921635041682b84668608f906328bc8c162a2c0105738279c2f360d5b05ed836ec1462163105a885f241a521e911c7e858ba5e472dc3189182d4414620bdb0fed85e6c14b6087b05738271c783a08090b964c48e14923fc3064a8ff143e0e0887054385e6c10b61e5b055d879ec107617c90b18834a43d2230fd0b174ff0e149208a50f9285f241576179b056d82f6c6e7a163096e1c2924418632c3064a822943e4a0ca50be488044157616310bcd82b6c6e7932c38f8382a1c2d0e179b0f2d8356c1576083b06938ea0241870a490f6482d441462083b10088796c40393343932682eba46870893055d836ec2f360d5b0f838289c13ce0c9504f6832946c871e6d05a94990e2eca237d0f3c822543c2a0d15067c823e42c5e0baf1781833f44f061f3f06d98351452052783852482cb455063503052182cec3e7608bb065d8ed042f360a5b0f2d8356c15ce38610f538339c7e052a83852182aec1b76179b06ad8289c154e0b6704f3827b41bda3f0384fe8e8f25e070a490696832d4108e16470bcd8796c157608bb1a81c21243f12167119164a40e75fa3ffd05c482cec2e76179b042d835ec3c0e1e7b06038796413320845064282e8c2f862c090ff14800e3e061f429ffec59c42dbe0bcd19fe858b479fa09de99fec29243f1234cd059d85e6c15760d7b0f038799c2f921e5906b6825b43dc608449d7ec7fc413be09cd0b6f8f3f63c1a0c551116823846fb138fd8b3d8201c61fb0999064285f0c14260b1b05b98783456fb1f030bf587d0a46fb0a490bb2881b44eda1611196e85dc43fe209f104ef85f2415760dbb0bcd8356c15b60bdb040387c1c144e0b6704f3828c458020b91161e8caf4765a0ccd059687cfc3efa0b7906a28fcf42c2a0c65054282ebc3e0a17c305098246c1636167305b9878346a6132bd8bb2836242dbe0acd1a9e87cfc3efa0b7906a289cf47e7b0c950f928dcf6136a0d90939ec3194175e1e0d062a8df647a7b0d6104708ff626a7b213d064a8a434130a0aa30689484f611260ca5068282d4c3ec60d129d1ec224c2e260b1304e98f0f63e660b52961ec31242eca1f130f59826cc1b660ae506f2830541b261f3f044d8326c3d360b2d0b39825cc11e63b2d04f6837b419161e8b044582ac43f5a0aad0bd4824a42d9132dd8bb28e3741b661f3f05968acb43f1138dd852485d944cba3b2d05c483334165a162d059d87cec3e7e16df04ef85e6c14b61f7d055d87f6c2f920a3105a882ebc12f2331c932ec29242eca16df108e85e6c17b60b3b0f83828c43f120ccd0596858b43e7e09df0fbe82de41a8a331d0be485aec1b76085b06ad8276c120e09e7160087c4c1126160d0ba883194192a1f250652828142c5e0b530bc2820cc17460c13048d82c6c2ce60b73044d85fac1b2617030fa14cc7616a20baf0b0682b544fe217eb05b985cac623b0c55069a4847614920abb043d835ec3c0e0ae70be48b00414ca2fec9e0ec224c14620969041d835b43cb60b53100ec2a1c194a0c9497f6c5d9416f20cfd1a768321c150e0a5b0f2d87cec10761f89051883334165a0b510f9f82ebc3cb20d4513f8821142fd60ba305b98b3b616360c129a76c224c192a0ca5050282d4c1b0a0d6d0f2c8ff3412d1276d85248224c1486163105ed85f6c1076179b042d8796c15760ae705a382f1c1b4e0a87049385f2458020a65064a87c94194a0b530641835b415ea17ad0f76481b62eca08930b3882294765a0ccd0596858b43e7e16df04ef836cc3efa3cad0b1882f6c2fb6083b0bcd8216c3cb60ae70bdd82a1c5802362c9e56c5d943d22162f06bc8e2b63e061e0d062a87d0c7e5b17eb05b985cac15aa0d349d96c2124565b2c911ac04ccb618020a4905cd82aec3c820c910be44e4b618021f9b06038790417820dc105824d8b6192a0aa90b328a8b6175a0b529916c27c42f91222d8f818783418aa1f431fec85fac1baa0b730b95834d27f9b0a4905a8831942f9208a5064a4af361bba0aeb0b75859cc12e6089b05f58a6c2739b0b7306654a736506a0bec98e6c33a4142921cd98408296c1bb636cd8fed89b362ea208309d66c31242eca08e90bb485b22799b0b3b0bcd8781a699b3b410fc449336769a08009c66c200417da1f13056582dac153a38210ffe8ed365d520bb895a6c2fb43e261dfd05fe8250a5a9b0a2304c64d53619320ad892a6ccc443e85394d8f2d8249a529b0a650404825a2429b0dad13684f9362ce62e4d8625833626c9b16910f204993610020c490bb282fb43e26280d067282794541a288d0b4087f8410220c110f2b85804631a3d8d0ff6823743c062d189ec6c7c4c61d21673048d8284c3ea63ce898c6c923461d2167305c58312c3e960deb048d830e412860a131a748308c4df1248d85f687fb445d1288d907882c2c111616730479837ac12361e9b050982fb43e263c990efe87d4c1b260a0d1b204a436149208930532859942f920b5306dd8356c13cd2a0d840082fb42fd21fe90f0b883c43f0639a10b854a03610020bed1dfa824043e02161d068e8d59277eb0bed0f89885d44eea3cf5193a82ff43ffa081d0f0e8250c772a0deb0bf5859cc16e61e0b0b4487a242d6226149e7ac20041892081106088795c2c020b011b6c8d5941b0623d1156449dd610020c4905f687c4c3bfa32750408830442c020b011b6c887246ac92175840082fb42d2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33870fb182b8c19f20c950f8385a1c2f360d5b0fe382b9c1a4e3b8785a982eb46cb533879ec38e2ec3ecd3d8785898290c19f20c9506438296c2d4e26ba90c3c59c410920b3b0b9d87cec1976179b042d8296c1ab60ae70ff385eec1b4e0be706438339c192a0cf904498290c2c5e29070fb182d4c15460bad0fe982aa43eea0a829483c224c1a260b130be182a8c14fa0b5304198881c17a20aa89103c5d943e260aad0fb682acc3e06168306a1837ac17d6167304b98226c133639f319d08364a47f70a490bf68224c4cb6247b06d6822a4175a17290fb6899ec4eb6261b052d87b9c102e0b53055989dec10920b3b065d85e6c1ab60b27067385d746e220b1293bdc5fb46af6175d059385e6c154e0b67175d4d5ee2fda37110bde82c4c16ce179b0fa382b1c4136282a933dc30042fda0a190f0c8e3ac4e960909124d8201a48f70c010bf68224c75760c19050c8786418ba38eb04848bc6c14b61ee71c4d85e6c100e0aa705b385c1415460b530fb18baee16260a43135dc2c3413f93abb86008bcec16ce17670bcd8216c173617bb151d4e2ee14b60c87067c832524177179b0553827f25e770c010bf68224c4ab60aa313ad82c4c6bb60a5b0fdd8789c3dce16ed05a9879b45876175d04538356c12b62a3b96ed8790264770cd9111dc364c67120c4a961dc30042fda0dbd16ed8790417361f9b0bcd8216c1676093b048382e14108a09050424858225bb709711bad4d76e180217ed04498316c1a760d07046387b1c3e4e30810f20822342eba097106de826f4108a160906a6879b416a60ae70bcd82eec6eb70c91055449d6e2fda08930fb18338c16a6175d0f738296c3e4d255b90308344c14b61f6305718309c3c4e365b85b685bb24cb717ed0b4e82e742d46245b068987d8c64363b9a922dc300416ce17670bcd8216c17360c070f20825c45c353b9b860085fb4112617131450820f475361e4104b883214100e0a070bcd8296c15ce17e713424ea6e11260b9b062d85e6c14b60de70f7389a124937179b1c4dc781c6196309b857182e1241371f6d1f8dc22341a992f1b869d8341c1b0a0b8505718582266370c01052485fb473d60a190f0c88e2c71d60b8d04848b32a7c37177d054e4b86e3d320c849b0dce7cc3e85261b8bf687c9c44d6175c990dc5fb411260bad05a982b9c3dce179b052d8201c16ce1f270bae85a8c5b9527eb84498e1841bda0a5b0513881842f360aa3057382d4a73d70c01178588d2c4a962f4b06718abac42d62f6b1c304abae2ce208491d9682cec11f2179b19968873271d717770b38821244e9631210b9d4bdae14b60c5b0f20825c419220aa905dd85eec2f36085b0f6d82aec2fb608871ad5485ae14920dad045482eb42e5239ab11358296c6755226b860085fb418b61f5b06838361c3ece20610f2082c4c1b7a0afd05c287d543c0a0a2099d5c376c3fb61ebb06438d6ae10623ba30ba84e6ae1802092d051685db45056179b05ad82f6c3d0e0b670418858c43eaa08f91455828847b961e409455c5fb41126392b05a985b9c3dce085b052d824ec120e362b0b0487814108a0dbd04894e4ae545609130f028d8ac14b60ddb0ba84d8ae1a760d070b0485e12545717ed06de8dc44102e0a5b069d8341c2c1208449415c5fb411261e3b0f0382b9c3fce1609042282d4c3f7a0ab291e5c7d8c16a53dcb966987e6a5b970c01052485fb411260bad0b94832143d32083d0f208244c18b61f63052d87b9c16a53ccb951682aa2599730cb0bcd8201c144e278113a54c32e3c761e070b04836125e9717ed12a585d724e970c010bf6830643c320b0491a5c7c9c45160a5b047c8d6024a970c010bf685a8c6096179b05cd8ccb43c8209710f4c83214180e1607042d8796c2ece08db0b898a12e3fba0a209825c29242fda0807051382d9c1bda17130b94820f41909238b8600829242fda0c19050c87864149e0ae305c28781c1a0e179b052d8201c70c21729058248a2e14920b270b9387c9c2f36085b052d82f6c13b63bf31c304bc2e180217650bf687ffc152a0b950bca87e5410aa0b5d06cb85cdc171e169f04cf87f7c147e163f069f82cfc10820a4106ce821744c860df71e31831cc69e61e79067c823e42c5e0baf04a28afca77e708a913664afce15c20cfd10f98e7cc64e622f30b6f497ce2caa0b809cf9c5d943e261eb31210487ce11360a9b0b3982dcc18963af3981882c6415b132f38b398366a45e71e0d0f81831546dd134f3947189f4464e61765067e825142eca1f13199987acc13660c1506c98226c19360a9b0f4d859cc12e60b7304798282c1a560deb04d5835cc1116347111394c9ce2f9a16de9139c200418921e890b4482ac47e66358119618296c140e1f6714d9858544b660aa3148685b7c3f920bb119244d6ce3ee20b8092d9c344c2d0a1f0494d9c200418920c9504528329440220a3105c88c2cc175e28b30b5485b242d62160d1e9082e02516722d305244c2ce16a23c331dd14fcce18920a2d0b6f8277c13622b33847885b2266670a4910898d24c17223ad306328f0cc2f923fcd05438cb0c3cb60ccd0516820ec2dbe09df1e56858c278670893052182aec2d760dbb0bcd8216c1ab61f07055382d9c1276090704f383254194a0b530fb18874c2c1217850b02827f4122521d3851688d0a7da70ad5047887cd4526216889d69c2924175e37531169c5f242d762cd3842d8276c2ea124d384d887a2271a716b11469c22d461a729310f444834e2ee6090a9fa9c33c417623b209ba9c31242eca1f130fe4822945f2616310f48858bc3e061e0d0fa18ca846d420deb0bf587fac41e216c91a38859cc16e6177305d28226c2c96092b050a834941b2630f91c044be4e11260bdb0bed820ec2f36085b0f2d82b9c17ce0a870493832542cca0b5305d682a8c1bda1fd306668580c2dbe1e0d062a8da8468e236e89a49c292411260a3105ed820ec2f361e5b055d87f1c15ce0a87049385f24114a0c950b3282d4c175a0ded0f76828b416d9211385248224c1486) (ReplayFast.packedGroup 6 0x94516cf4c37e18020a49064b8b67c2c6e0b1f0f8f8323c3fde0c1f05478790411f20b9b062d8596c2d5e179b052d8796c2cf608070f5d87fec2f921ef91fcf87f24199a0a2d067e8787c70ee3f76902fc2c2c2d913f9f852485fb4793e38610b9482c14107a0cf904cc4f67e13320b0496cfc3004151e0af70f2082cb414920b9b062d85e6c14b60b3b0f5d8e1841092229f8b9485f22793f0b9b062d8ba642f360a5b05b387b9c747a38609f8fc30043f020941168f49c7e11f20cf905e74ac7e11f208f6998fc20041702261f0f394b47e7e5e272f05568a87c2c3d291f8539835cc2ce60b73050587c2c4c91261f84b985b2c65d12a1f8ff78bbbc703e08f9180f823da683f17c90f368a8b2703f08b9057b8c07e7bee0b3b0f9d85e6c14b61edb19968db3257df17650f89829cc1ae6167305b9828ac1bd61f0b054d883c473e634f69777c5d94128a33af0bbe8325c2c6e08010bb282c7c3e3e0c8f060f8d1dc11f20cf905b585dac3ed60ceb0b5787f3c2ce6097305b9823cc19160c4b051585b2c3e160a9b0fb9883c473e60b810bcc85d6448de0a15069282f6469d224cc9237c31242eca1f6505d285b2413621f1104944debe11f2166e93d7c23e418dd3baf847c836ba575f30f704004cebe192e163706478307c11f20cf90f8f82c7c2d5e1fcf1818887cc3e060b731cf988a62555f28f7056c4cabe14920b3b0f9d85e6c14b61edb055d87f6c2f9208a91ffb4fcbe199a0b2d051688b3a4e5f0a491c30837b414b60a270b1385fec2f36085b0f7c82aec2f76392d0be4825c41551362f8600829244dee17c9055d85aec3d760dbb0bcd8216c14b60d5b059d8201c3e0e0dc705138329c16ce093b05bd8241c104e0c5b0f938279c192a1e791afb8790412823df71787837b4199a0a2d184788b3e19fa3f4f0b7b8203c141e0bf7067c87ddc3c1a3e469fa7c5d94128a160d0400831242eca0bed18db859243c92094906a487da44c9e3c4f05f487e3c15b209b11a074993e10020bed0b4a82b7c589e08b49e27c23e4689d2c4f84d88c34a689f080119c7826fc2cde09b10f448282c121616730bb9829cc3c962fd099c7cd23c651e09b10f448282c3c16090b0b3982dcc2ee60b6b044d85fac3e562d771f3387eba651f08bf0bd78ff6419e23f309a47c21fc18de206706788ff62611f3cb71d5b878345d6d2f0f8449826d42f5a0b93055182f4c11f2350f1407827b26a1f17ed0516858245c1e09130422836f43cb12e0f860085fb419c616130bae87a64190a08210f1e4b03e15420b809a07c7a2441a61e4a9c07c338c6fa1280f99238344a601f0dcd0be6822fa7fef08f913664bfde2fda092d06f6827b4747a33f7857e85bf42eb93df78596879c4109135f7860085fb411260c19050c878642e0a0b85055188f2a4def1fc9186389f44199a0b2d051685834636d34f7850a8250c1a4a31b0947bc5c64153930f785398e33417013f7786248b5dc544e0b0b0f85859cc16e60c4b06b9885da5aef0a0b0485859cc2ee60a730f25885de19b23e77840082fb43f322921054e8d534170132778b4487a2411e23f52963bc340c1539347785f6825f47c353877862482dac3ed6167305b98282c3e162a2693dbc200417da1e610bb082e047fb21f7304be85df411e629b7867582a72636f20b71e5b8eadc5d6f0ae1050782ddc556d3ab78570827da556f22b7195bc2b8415ad22b7867e8b2da796f0ae10b7b4b2de15c217770b0b8d29c11f23d3d047b482de10020c4917938ff5c63ae168105648245c3cae0b570bcb8215c694e0cf9047c85c5c3e2e0cfd111b8c71c1a56172b0b3982dcc4a6122378f8982dac3ed6167305b9837ac15363641135a8f6827faf0801062485d9413020931069882edc18ee0ad7055b822dc19fa09451ee382a2263af28d70bbb82fdc2fee16f70407827dc141e34a7047c823dc19fa202706958f4c42e5528d7952b820042eca098f054f8597c1abe34a7067c823e4105e1eaf067e82514704e0d2b0455859cc11e60a7304a58a48415b23a57858c82e0254af08010bb282fb4412e0c150bf2883c416161f0b0445859cc16e608f30695837ac3ed61e9b154b8ba5c4b2e16950f4a82cd24b2f3e6713638293c654234a7047c87eba5d2f0bed0f89877f417fa0b42954bc2fb43e3a16cf04df8d29c11f2166f067e8c0c412aa08b4904bc31242eca0bed170b87c742d9e09bf053f8d29c11f2166f067e825144bce303105b987c2c7da616c8970bc20041892176514f38293c10fe1edf045f8d29c19f208f9049787ebc19fa094510f98da84654239f30b648979c17021f7114908b69c67a20c4a92f3c2ec412aa28d294f3c20041892176505f68a39c2d2a1e95059a834ac3e5616730bb9825141616090b159985a2251cf0c4905f687c4c44ce16c9058587c2c1116167305b9823cc1a560deb0fb587a6c7cce0bfd0549833f454413e6785f689b1c73e608b50f9a87d0c19ba36c69133c5d9411e220671433859cc14162c269433c2dac113623a69033c5d9417da1f130efe82ff419fa094510988350a474f26c71cf98b69e2eca0bed04a285a243c16090b05b985dcc2fd61e4b0f9587d0c19b20ad90f9a832f415ba0a9c9a53c32543e0e0a870bcd8796c665a083b0b184bc9e10020c490bb282fb417d217e90f0b87b5c2d1e0b770627833f4128a08d906258792c2ce6177305858242c544f16c91078823c42d113c2784a285d92584f09450b444d09e3f2230269213c23743e8538278bcf8809c1b3d30278f0882e02404f0801045a87cd4638e095506ea88102578f0cdd059e82a72478f095505c04f71e1416090b0b3985dcc16d61f2b18e3c2fb4116a1f350f2a8db1e13aa0a9c9363c2fb416fa1e7d054e4cb1e2f2216c89163c37cc2fe6167304798226c1036361a9463c2a8c3fa530c7998d830344fa217ed11fd85a7c147e0d3f06ce82174430e0df71123858bc2dbe0ae1067e85f347c8f0c551179822d44c8f39f31d23cce241a552a47842882342648f0ae305b64891e1126)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde3068954046ae021f88b008c9e04109140118524834a41152084906f68e5843e7557e1bb808783acfc31765062a99b841a6a09b30b958c44485c153e1852d87d9ac7c30a490bf6859743cba1dff0607831cc165a2e81052d8316c3e761f8904249ae04b5c20bdb041d85e6c3cb60abb049396c042f9156e18fd485f22cdc30ad5257051b86145a0ae30fa656b8614920d29259052b86bec24440b970c5e6c17b66b80b170c26d42f5942e1a3c091102f9c30a491d9687e2416526b812a70c224c107620110f2d85f4c45a168e1844d82a6c2ce60b730695835ccfec36c01101357d864c8e0d34b7b0c2e6c15763d00bbb0c20042eca0bed06d987d0c1bd60beb0bf5859cc12e60b7305398352c16d608cb0b9582c6caf420a13060987b74e2c269618b4a87a541a69716185f682a743e7a086312a682adc10ae6c00a730d0a842e857661862a87c0cc4c264610fa18fcb410fd6a618bb28237c2f3e0db31c56589862eca0bed0f898330c15860bff0409836cc58d164618bb2836ccdd021f42ac30c20042eca0bed05f487fa4139e090f0b06836cc3efa44c0a7d0d9c042ec977a18f8195e8610020c49051c820e43fc21ed8b5d0c34ac97432e4936005ce8610b61f9aa9d0c368c1a2563a185738279c2f360d5b05ed8289c1b763a80aad0cfa8413f565a185f68246c163659a18b3982dcc16d617eb28d0c7d0c2e8609031e1f5fa869d420becaf50c2fb49b824ea186be859f4153956a1a41082b5acd4308011db485a24a1820db11ad952a863d4a79c0b950c59cc113662a185c18364a85430bed0f899a2841b26089b054d859cc16e6091b0fb598604182568a185f687c4c3d060c33054e9b48418257f21b6008226415b16f218f8c82e029e435c0113265dc862d5a16d2ab90c200418920931059887fe2b6430a132bc087fe29643172926c0858c2a6432bcd0f8958c86164e179b05535f4862eca1e4506095b48673a20b6aa690c2fb43e2634e90bdc85b2c12e6176b064d82a7418c60d92a890c31243e261fff06e2835243e920ce922005d88618921f1305e282be28c430a5931e05e88617da1f130619990842ce60bab06f58306c2e860943046e8228c18ea08750b465908617da0b6b054e8288c116d68218493827b2904308010624824c41a620c88a010c27b41bda5fc184b68d07adf830bed0f8982dac11366dc0b3e0c200418920931059882fe2d783162327c052f062f9209ed29e0cfa84157563c18bb282de43eb17dc1a300825b45d316dc1905882a729b830bed05098304c2c4617a3054e5e706175a1fd2ace0c224c190e1ee726a083252a38317fb068385be417097ec185a98359419296ec1908887c1a9d831f1305858222c2ce608f306f58246c3d3628890ba15cb06aa821f12a960c7c4c15a60cd31e345f30614f208790fde8210a998354c10f895d3061bd627f0aa60c2b2c11367d80a260c7c0c918178c1844d963064ed21742b460d0e04113548c18fa18e4d4107150c186248246c76d216730f588817ade830865050a53d063f460d92bba0c25cc2c1557418bb287c4ce8021f5906258292c2ce6097305658226c11965d8106c98349473fd4d418b5282d4aea8327d12ca0555061bd6091b0fa187d4c14255941850694502d2831ee724a0ca8b470c17141865483252a2831f5930a0c7c4c1896164b0f25859cc16e61773044d85fac2e3617432d20c7d0c14260c13061988dc2a4830a490449832a43d4a5c419b2185bb2d88317650558859c43e1e1e4537c0511063e260ad5069a834ac2e56167305b98226c2fd60d932fc0c2e0c2e856f818f1193e06142608052bc0c346ccf03097306e551e0616061f42bdc0c7e2410926b818600828c42c620da106e0879028703167304e55f6061b265d818bb285e0c7e414d81841d8e5341bd95581860087e2410921ef11d80566061a8a1764b4c0c5facdd020b730fd18b3b2c3030d3d054e506061b2631a1054e57a06107a175cb740c7c4c1bd617eb0b3982dcc11360b1b16e88364ad5031f2504ec52a0617da0a730fb9859cc11e60d2b06f5833ac1a6a1f43066e82a72c9030ad53580512065142788186d188182b1030a491f088296c3e761f890634821a413da0c953780c349c1ab61686bb80c7d14193d5701843483252ce030d450bb2829142fdd5b018634827b2d6030d351a0485caae60317ed065a826f42d694301ab0083002fa030a4905cd8316c2f360a5b059d8289c3d760849114f837b2d2030a3d04415240610922c911c305440618020d2d042487e2413da08210f04879341969560186e087f041271460185248224c18b62e99052d879b43d761ee71c308a8b42f915c0199d182002d803080104708d0fae8030cf904875500619f217d6b200c33e4105d4401862485d943e2609c5046f836cc142950019b178befac0031ef9058250006658e0b809fffc5cf415392fff84238291c2c8e179b052d8796c164e0ae70f138239c5fed25ff867e85cd273ff1703041c4a7fe7c9a0a7298ffc2dcc43ff0a9b1cf94fbfe14921f79064a8ff14110e274b042d828ec2df60d710694824e249ff0bed0539835cc3ee6167305b9823cc18960deb054d833ac15b239f31ebfc2a7415ba1f429abfc29cc1ae61f730b3982dcc11e60deb054d833ac73e62d109d3fc2fb41be622c70b398240c77a12c7f85fe8350a68ff17ed04ad8f27c1ab616fd057e8229c2eb92fbf85248fafc192a3fc50f8382a1c2f361e5b055d820ec2f9234a7052489d2c1a5216309f5fc5d943cf234df161f825142ec21e61064787c7c2c6e0c97040085d94163e1fef060f82e0411f20cf90539835cc3ee616af0fe7859cc16e608f30fa5837ac15360ceb1cf98d1dc3e06094315f78e0843eca0ab9111fc5c6410713c3f84c182a72587f3fdf121f4d0fe1ac20b80921fc2bdc5b3e0b2d1efb8cabc4e5d3fdf8600829242fda0893060c878642eee0b2d1c7585f24157616bb06dd85e6c10b60d5b059d8201c144e093b04f387e242e0a09ed0f0482a8c6c8534df9f8f85d9461be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b058d8327c3e2617a30509884a41add5bc98400831243ffe0d310b988232413ae09b70bdb829dc3c0217010f2482d24899145c98fa2858daf3937691060956726cf121f12b4e4c218c3f467bf0b8e4c2c3414b62e80b0e4c5fc43c8141c985248224c3d760a7b06438789c3dce0b5304b2879b46e420c95292085f22e59317ed0f9387d9c8593175d058985f741a256cc98bae85e6c164d74c98b3982dac787d64c99b9287c4a89930bed37c4825dc18e677493864c2a7416d61f6b0b3982dcc1bd60a9b27a4de4c43e857749849e91d24ce9308c50b1b51d269a921f430bf582dcc2e5673498b6a834d418aa08b6a1a4c23343f125d49856385e6c16754d498f8982c0c130646d10ba1837ac2ce61eab043587bac11360d93332482adc145a56490b6a8cadc3e695649bd24858dacc9309d5063182132f4931f130b6a834d4c4920a3305da837d2c49317ed055e8213417320ab7057187fc43f120b3b065d85e6c1ab60bfb0f0382c9c19ce1f850bae8344c2d4616f8b7c4dee248012598105819fd42cf137bf1064990c22f7130bed0fa1837ac2fd6167305b982dac2c960a9d0bb283514a3114d898f8998504a3127bf1064990c24ed220c1305098588cf441518985f687c4c3fda7f5106499cb04a58216730f7987aac12d60b0305f687ffc3e860beb0bf587fac12e60b730bb985e2c1196172b058d8362c12560c13050987cf41a7a0863045e8308c1a6a254d0b3687d442eca1fff0406837d43ca217b5057087d6419d21699050a832e418714309afa882fb2fa130801062485d9417da45f10ff08204414221e57046b836cc84121fed350487d0c17d617eb04b982dcc15560b1b06a287c4cfea20a13046982dd2d4131f132cc09fd443ea66209bb488284a84131765300487d0c1bd617eb0b3982dcc3d560b1b06a287c4cf7e20c130619828cc3fe960098481900262eca7ff185f682a7416d6167306f585d0c1a8a72c121505efc6daa27b50adf8c2a6c1b256bf1840082fb48da251310ba1822d43e6a0deb0f6a859cc17020b6b06aa82a728be308010bb282fb43e2654f10efe82ff42ffa15ff06a1836cc1bd60beb0bf5859cc12e60b73053982aac2e5642f13978c22d43e6a1ed512f950bc610026cf1049a9d342d9e30801069a87d049f2154f18bb2992c41b6646b12cb8983c415360b7306b99b002c1e35f712db8503c612421f4105c057dc617da1f1335b8834f43d060d930fa99b5c2f6e344d1040056dc696e26b71a8989b00296e30bed0f89935c43c0608dd06c9830ccdae377510bf1535c617da0a9d0675823cc3ee66c00bcb8d2a04d801597185f692f44a0e257b12d3882a7416d616730695837ac1836091b0f9a85d0cbba20ad52758569c617da1f13363891b442e861f3505f585fac3e7a5ed0b638c2fb43e260b3d069e87a0c3e6a0d930f9587d4c2ee6171b0bf1541c611360a9b0b3982dcc1a560deb0fb59dec6bd221742abd8c2fb43e265db10f9a834ac3e5646d10b3985dcc16d6171b355882a72bb63080105f6966c417aa0b3d2368944c4478e08b4acd8c2fb4153a0b6b0b39834ac1bd6091b101385d0cad624eb18f898324c9ca156b18bb283514854146b1a8589b004a0615ab1b1588c472d5631e83069e8364c104617e2b158c200417da0935069082e042e827031051183772c9630bbf299887954ae6208b504819b004a1630a7306b9902c62ce60b7306f5887fc3e854f31854d833aca1215731869585cac8da2167305b982dac113617eb284854cc617da7631389882a7416d61f6b0b3982dcc1bd60a9b1cf99e4c6d2621742ac98db0043e6969318f89924c6160662a0b898c5b548261513185399e7441ae541318581831541a6a51512368538c68da2311cbb18c2fb4c46239f3044d82a6c2ce60b7306f587dac787e0d42b118c2fb43e860deb0bf5859cc16e60b6b0b9582a742daa311cbc18c20044a9a36e905ea88f1ae06316d5054e540c61002176505f6836cc3e86254d1b74837ac2ce60a7305b585b54153a6bd186aa8c58a97a30bed0f018337411ba08b5362891b42bba317650f898364c85420c330f228228c2fc579d18b3982dcc1bd60a9b29685c746153a1f6b30e8c2dcc153662a0bf68c5b543e695ed184b982dcc14360b1b0bf19f484e0a146d1869585cac2ce60b73044d85faca5a339f30ba158b4610020903052a8350c1a6a16f53a68c34841aea0d4105c051346130617430bf582dcc2e5616d5069a87d04a0a140d1a5d0837aafea32389273057d46153a42a12c6082daaeea34ba1048d55d4618921fff0f1487ab2f6a30bed0f898364ce582167305b59bf04153a0a131ee888502daa30bed044d82a6c2ce60b7306f58246c3ed62e090fa1525465d022c910fc45454617da1f13059e87a0cbca30d351d238364a9ca30bed0f8998944153a176b0fb5825cc16e61e1b054d8358c90a1625185f68780c11ba32190bf15b1463e260d2b0f95859cc2ee6089b0b8d8364c186617e2a428c8dc42fc570518fa98228aa0a31f13058182ed49f225f9184c182e0ce3214f91840085d0c1bd61673053987aac17021e210bfa52e4613060abd29c8c31243e2617f5040685ed41b6a0a3306c985b4c3e4615f90f31824a418da16c8a4c8c5ea42d917191b9488364aa323176504a285d941a8a1e0eaf48c2fb4116a2bc70f9a5da4612360b1b3348c59cc16e60b6b044d85face1214a9184c185d0ae5230bed044d82a6c2ce60b7306f587dac5a214c91852485fb414860d6d0b349670413b27cc0b448c2a743d061742b848c5d0ca1230bed0f8982e0c13060d9310a082a729e2317ed3d888224aae230a4905b39ac4442217b1184e18370c1a256b11852487d9c19ce0a5b06ad8789c197609ed063487e229a230c01052485fb411263e11052d858ec3e76177b0b3387d9c89021f89042487bc418d209f10fd482dc413da1fc105138589c2f36085b0fbd827ec15ce16fb05a982ce41bb244113a08c344c162617dd06d15104611260b630b99825642cf14811a3c08364ae023) (ReplayFast.packedGroup 6 0xa5b06ad87cec1a4e6010a882c30048c0a3e11052d858ec3e7658050424959e42f020b70a302c292416520ca924805a81611aa0cb4a502c2924880a0a5b31b485ca41092173b065d8216c1ab60a67067394e82880b16670fb394e82b00b0c010bf68224c18b61f3b0b3387d9ce5921e4104248344c2d3a0dd324b459fe6149243f9052d87cec3f120869063483254de0216eca1fcc2924190e1e27064a879a42dd975f9862d87cec3f12558104f8835bab3f30a4913b09ebe414b61f3b0fc4821a4192a08870b438216c1ab60bc7069385eb42dd97af984498321c3dce7ec0a57cc29243ece0ce7052d8356c190e0cbb28085b3e62fda64f9068985a741b4564f985249cb24df520a5b042485ca4c6d170f98bb287e94c6f160f9852482d9c3ece0ce70bcd8296c1ab60b9b055d87f1c3c4e0cbb042487e242e525379af548d96ac6f30a6d069950de616467720bebcc300410921f892f549c5a4fcf20da1063c515e61492173b0f9d8216c14b616fb0f1385ce4115216ecbf3cc30042f421e08b73cc5d0c1a6632f306f5559e61492084906828344c16ce179b253cc2e6c157655810be4589e618027fb905245f1e62fda08930fff82e8cd45254a9261c829743cba095304ab87a743f260a53047f94ae42e3d7fb986f885fc42f920abb0f5d85e6c14b60b3b062d8f7dc3c816bb9852487e241676179b055d87d1c158e17c90446825b42e9975b98bcd8216c144e08271b2d5e6e618020a490f838221c190e179b042d8296c17360abb053387cec3ece08490fc48344c92d21e410f7885f242ce20da2a95cc292417da62393e8482f8c18e67da9069e822f42e860deb0b3982c2c15966339052d87aec190e5b39064a8369414ca0c650be4829bc3f9217b90b288a302b6731615309c964e43fe209f1269c58ce63e7616670fb38e604d2d20848a69cc29243d760c270f1385f241952365aac9cc7e241676179b05fd8781c5331613985248c204114a0a5b0f5d85f2413e21f89059d832ec2f360d5b0f038339c2f0a16050689588e62eca162d0596831fcc9d21dfea61cdde64122a6c593c1c590e6109272d90fc45e0e6149208930fff926a4d7b208ad0656825fcec320c730bbf8247c801208630bdf87fc43f125d490ba65af66180217ed0fff9976414321e1906a78b0042dce085b05478241c170965d9a2ac94b6418e62c01057387b9c13ce179b052d8356c16760c5b06dd821243f125ea9396c9ab64193d7ad9aac0859c42f916ad9a0048218c3c3d72d9b2ac82922a5b317650fff95d642dfe0d1f3ff887c4c11261fff043185e8c3f7e0d930ff885d4c3f120b3b0bcd87d1c158e0ae705a982ccceeb3088d0ba655d66149208930fff87ecc17660b53057387b9c13ce179b052d8356c16760dbb042487e241a3e6559bf548e6028ab30bed0fff90564e2b21657238c5c56618e60bbf3e8c9f6a282b30bed2004834f43e7a08630ba191b441bd60beb0b39825cc16d616eb212c858b410ae5930a12cc7ffc2cae5e19055f5b1662eca17ed044987ffc17860aff063985ffc113e60590b16993a42cfd6059a0048218c2cfe5f998ff887e24799a1784bbccc2fb42fda1f13044987ffcfe320d5d05e18794c2eae0aff270c95664153a0b6b0b39837acf051559986248292417da0d3d045e85d0c1bd61673058582b2ce9324f110bff8218c113e167f0ff887e241676179b055d8781c2f0a0da50532831942f921e6f0fe485ee42ca216c8ba4cc300414920b67067385e6c1ab60b9b055d832ec10921f8924748227afe334a1905f687ffc93524e190b2b934648e3316ff0f1687efc157e7d19054e82dac2ce60d2b3fb05f46617da0d3d0f9e938c29a330bed0fff900241a7a1f3d0ba191b441bd60beb0b39825cc157e0b6b0b75978663e6a7b712d5853866165a7d08bb0cc5d943ffe097f0b1682cb42f7e64e90bbf52866149208930fff93fa43e5a08ad0f27825fc2dda1e27052d87cec3f12091f0ff88c2042f7e0aef2ff485dfcfb52093d396457fa62eca1e4534e453fa6180217ed2c74828643c3209170547831242eca0bed0f89913a43fe20a4f2a749f6a41a7a08bd063185d0c1b260deb0ff585d4c2ce61773058582b2c125642e905c2836942c2a0c6514868e3ac2e1e1fc9044785ee42d921e250f5482914142942e98f038341c2f360a5b059d943a4109154e98bb2993a61a8a69c8a274c7e24799a1f84ac74d1da4fa1168e9984093e8291d309f105f89daa2a1d308930f5d8321c3dce0b530524827c42cca17c90594832528ed30be327345eda614b608490fc487aecbd517369852d8316cd701636984498321c3c4e1ee7064a8dd842dd97569840082384116a1ec1056c5e5a610925ea90fc45a5a61a2649698f388368ae2d30c01052485f243c120a71049d9ce843c814e69bed4824f4e5920a5b0fed87aec190e17c70f1396ea4df5208490fc48300414921fff2c348790414e240690be4827c41a3d58698600829241b421ef10be4834a43fa14069b554829c41a1a3e10b7d4c5fb416760cbb0bcd8356c164e0ce7216456ea62fda0b9b04ad85e6c1ab60b67045390b22fb530bed0f8982a7416d6176b0b39825cc1bd61e1b0ba1830cc2cc549a985f687dcca26208f3069e8a6dafd5309f13e9457aa618020a490bf898ca2ed537d290f2055aa62e520b290b768325419660b6cb554c2924112608490fc4829c42f9208690634832542dda74a98be985eb2a9530bed044d82a6c2ce60b7306f587dacc3021742a854c2c346b0160a98fb39cb2415fa0b12af94c300414920ae70f738279c2f360a5b06ad82cec18b60dbb042487e24c6531e4106f89f4a614e217c8ae94c292411260b0d1d9698e8492a25ae105a9837c43cda4bc0a494c2fb43e260a9d2b1482dac186658c0af14c5d0c1bd616730f55837d2ac530bed054e8298c6832176aad14c7b543e696a2985f687c4c188a16c50fa28331490520a9d05b587dac2ce60b7306f582a6cf0531f430ba1830ccc991482985f6834f42e860deb0bf5859cc16e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5db58bf685a74f56a5595065182eb4b36a60f90689566d6e8aa28a10fe98ea6c1bce0be70bf385e6c10b60a5b055d8799c2e766439362a82122f56b0a49044982e4cc9f208b30f9983254190e1687052d8356c3e760d27042485ca42dd944b58600829242fda0893200899414fa020c950f209b21410921f890b3885ca41b420bf10bf88e1841bda0a5b05138589c12f61f270b338359c2f36085b0fbd827ec2e0e16fb249a85a74e59208b306f1524d62fda08930bae881841b3278810f6987ce4172609d9314282ef4d10946358fff87dfc19fe165704db8253c18be17df13e8960d4192a1f07064385e6c14b60abb0f9d990e41a3d58358600829243ffe56950558829c42ce21729069485bbcd7aa0b27045385e6c1ab60b3b04ad9e552d7ab17ed04499fe5417267e550b4e92554ebaa0b1304de9fb52ebab0c0105b387d9c19ce179b052d8356c17361fdb065d879044aa21fd0bf6ac5d942fda08930fff836f42d7a0a45386a85e6c2cf60afb05b3836641a2617c30f6987ce4165e1625068c8301413960dcb0b39825cc14e60a4b360082b62e1ab0c01044982e6c19b61f7b04fd82fec2e0e1e410b7c9d55418c21fd1314285f6c3fb609d9042d8296c3cf616fb1030836643da61f38baaac30041aa20da1227482d92f2ab1e410fc482fc41a3d49558fff8338c1a3d51558f89835ccc3a25130bf2ac5fb42eba0ca339ca9d15451421fd31d4d8379c17ce17e70bcd8216c14b60abb0f3385cec73026c558fc497aa41bc57455860082d9c19ce179b06ad82e6c3cce0cbb0f2087e242fe20bf106f15fe563ffe7ee537cac5fb411260b532aca82b9c3dce169d0bcd8296c18ce7880b9cac3004e5926fa92dd48296c3f121e410fed836843fa1559586008224c16a60ae70b7387b9c2f36085b052d82cec12ce0c5b1cc09cb243f1261c906f155a5610920b3b0b9d832ec2f36085b06ad87dec164e0ae70bdd85bec19ce1e0d04499079416a617530fff9645418ca0dd9043788084f62a0aa90fff9b0043d22332d0597858843e063fd90b2a8dba2f62b0a490bf68224c3ffe08a904e982f4c2e720abf068982cbc19c61f030bae87d74539a6c013c18564563ffe0d1eb48ac224c3ffe411505519fb9416a541158f82896cc3df15e15b292821241676173b0f9d85e6c10b60a5b0fbd82fec15ce17bb0b7d8301c17ce1fdb064383254b02a598104e79b192c82b1f030fa18e4d418715815840082fb4dfca0be90bf485a3c169e0ccf3aa08273adfcb1fff363298b943efe0cff062f85f7c4fa20a0d044987ffc854a16ef20f282d4c2ea64985153494794bdca09d3043782afc190a0a23048182464a64151e58554858448cc941e58fff9fb962cca0d1eaf72c224c12ca0c6505a987be413a61f04a372c5fb411260a430b9c824e417a66900a972c7ee41bb162e58bb29b214181a0b79040082fb4d1ca169504ca82a7c107e1e3f3dd25a39681ca62610b0187c0cd34a08aea072d7d948ac97f65bbd887d0abecb0c490f89827142f8a165f26b282aa4c6d265a1050985f0c9d4a1fd305b78321412321e392260820ba9acb089305d682d4c2cca1feea2b2d6594176e7d08acb2c2fb411265e6505d682d4c10667bf10ff69f312bccb0aa931b4858442ea649851534919963ffe09030fa182fac12e676910555879ac14261775051187ab2d8cb1fff04bb8237c17fe16ff0b9f9b214181a6fa53e8452196149217ed052182eb4115271a53480824e2df4b17650449825e41af2096f235282abaf74b089336d282eb416a60adf0419991842c061f0338d2828badb4b0aa90b08916943e061e910517516963e860d75157482faad34b71a524d2c7a44155171a585248224c175a08a905a985ce412ca0dd8a752c788c1b3d76a58449859bc115e46a584b287a4479955aa585f687c4c16d6089b06cd8e924153942a58bb28224c3ffe1f7f067f826dc18be17df2792825e41af2086f0597825943d221fd105a982aa43f720bd30b9c53c969a4a091b058d859cc16e60b6b0bf587d0c2e860903044987ffc930a38210ba98878410dd4d2585098304c2c467c78b292c5d943ffe0ab10b38988943efe0cff04a78317c2fbe16ff0b7782afc3c8a1e23050982c6c16e617eb05069c8944fa22a40b912c9f448f024984b112c20042eca0bed206297b14c38a1e4526e298094cd8a169506ca82b7c904b1e23050989744131960258bb282fb43e260cc30b6187b0c137e0a13068d82c6c12e60b7306e585eac2fd61ff904c687a343dca1fb5053a87d0a9b8b0bed0f89877f417fa16bf0f118284c16360b730bf596d143c8561c586f787bbc3ede66c4af62c200417da0be9040c9b1043f1d66c58bb282834a58a0be50f2282dbc186e7d08a962de314d98a27d13e62d6f24f8f279c8b662c5d9416f264c50b1198822c98b08ef051198822f18b0c490f8982714178a0d9f05b78788cb64140c584bb8237c17fe15ff04e78235c2e7e17ef05df9ad14b68b0c0d2d705ad162eca0b7936a25cd163fb61efb064387f4412721fb9064a5b51610020c49322285c8c12060b553e22942c43e860deb05f5859cc12e60b0b0f55836ac2f5616eb0b6483634131a0ddd0b5687c342f1a1f8d054c99614101a0c5105c05f1162eca0903302287d0c3c4a504521bc591162eca7c79302287894160643790fa1941166882099ab022c31243e2665850ba1837ac2ce60b0b044d8366c2d9270f906c956e163e260c870f1398da4192a16ed0ba9836943f5a658526c2c5d0cdcf2251906f559616bf221f12a2c2c224c3c4e1ee710b085bb2930b7f512ce45c61611264af933fc967e413a60d12af42c27f416256e8585248224c2dda0ca90b9482eb4192a457906d182d4c13321665300058a1618020bf10bd0831e416c96c85844982cec3e763b410bcd8296c19660ae724a05a21618020a490bf68224c10921f890538859c42e521e4106f68e18417e20a27052d85e6c1a7616670fb39cb24157609fb0b8382c4cd9f216bd3ebc82e4c16c9650585248321c2d0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f210bf7575763eba755cb6aec57fc179a16bebaaec2fb43e26495d0b39837ac2e86098338e85257617da1f1305b58226c153a0d930f4196a94193d4e5d8449822ccf4b9565d860087c1c77020c86bd2ec224ce8ba1f89059d87cec2f360a5b0fa382b1c190e0c95262ec32cceeb1745d8600829243ffe17f10ff8879041736179b27ce82cec144e1e4d042485ca42dda0d1ea7cec30041126731d0bcd82cec3e0e1f89064a85fc41966429d0f2058e76180217ed044987ffc17c66f6d0fbf833fc2cae09b704a78317c2fbe27d120f69e874fc3a451d384e952741726176305898344c2fba175d3cdc826f4192a0cb3214e879042fe24348a14ec7e6c2cb6085b0f2d85b1c198e3f1aaa4ec5fb49e9a4d1d05898344c2fba4f1d0bae5c27618020b67067385e6c1ab60b9b065d8f6029e3b17ed0fff82c4c137a731d0bcd82cec3f121ff1068f5cc7618020b9b0fa382b1c3c82088d0bf887d329a3b17ed04719d154bc3a175ca28ec2c9c3e4e08a70bcd8296c1ab60b3b0f5d8256cf2d17e1d8fff9dfb2bc3b0ca32cda8344a9c3b08930f9d9bea414b608b314085e87618020a490fff85ca411520849059d85cec3e760cbb0bcd8216c14b60d5b05cd82fec3e8e0ac7059382b9c2df60c0706438339c3c820c950b1095fb4efdb5ced0fdf55fb62eca17ed044987ffc2fe279ed05a98274c17a67a75208a85c4c2eba16ef041e829143e721e0d266682cbaf3db17ed0449822cc19666fa90589826f4119941ed8538821241676173b0f9d832ec2f36085b052d8356c164e0ae70bad85eec17ce0c870673933b419295ced8fff9b3b6159a0abea676c29242fda089320f282d4c81da175d06519a1342e2608a9041e8a12a81db08933ffa8274c6eb56f6d86008224cba9a0c0d2cb685e0414e20849059d85cec3e76179b042d8296c3db60ae70bdd87f6c190e0c95212682d4cf2db0bad1bad565b611265db5303682e4cf56a0b633cdc92814192a167104b2832cc10920b3b0b9d87cec1976179b042d8296c1ab61f7b05fd82b9c3cf616fb06038369c14ce1e2731b48339c1bb2411506d69219443a26e84b036d3d342ea60bad0bb282de4e7594fad8bf687e24caea6cc9059d51eb66afe0becbdd6c587c159a1e1eb5d6c33bc159a08eeb9d6d81d41126093d32ba91a34c1f27ff50be187b4c154671acb2d6c26fc159a0a7ebcd6c7ebc159a17aeb4d6c367c159a179eb8d6c200418020c490bb29e2b4d25a0931059883324176e0c77061b822dc148a4b4d056685fc4cb0a1e410ba18316c17d60a5b04b996e141b964929044c82012f15b08010600829242eca0bed0f4a826543ede0a452da685fc43c820b9b0bcd82f6c1676167b057d8289c10920d990b7682ac41a521fad0f9c87f44145e0b91068c8589417ea0c0521c087aaad25b412d0bcb82b3410ae1ff1064b504b69c5a1ff10f8f9ff32dc5b29d10fa1538b618020a49381687904ca9a0d290f48821241676173b0f9d85e6c10b60a5b0fbd82fec3f8e0ae70f3d8301c14ce0c870f138276416da6e84b816c2e6ceb721f9ab016c21fc159a16bebfe6c300414920bed0f8987fc42fe24af50f2082e6c2f360bdb059d859ec15f60a270424836642dda0d290fd687ce43fa20b9138e697b3417fa17fd19208ad32e39b0c490f89827142f8a720d05b757b36d99a0d612d66878bc3daa6585062a91b442e695acd85f687c0c3e860deb0bf5859cc16e60b6b0b258aabad99b70cd2666c7c0c10021f43285885facd8020b8105b982c64543170cd8be794554daea6585360082b6452221742a7a6c224c16a66f950f7394bd4f69b0a5b1cc056d3615be0acd0f6f52d36116e0acd055b54d362eca5e15231a82de4a2995d4db282912d4192a0a71364282122ca9b0c0105f885fc41b4252f5207a82eb4df29514d86009fe342f020a71042482cec2e761f3b0bcd8216c14b61edb057385eec3fb60c87064a99134849b0a49044982e4c12ca63690454951362ea21fd0b226c224c16a60bad199682aa2d09b0ca3145087f4ae09b17ed067182c4c1b7a1f84bfc6c2924112644b50606976d4dd1a0b933d5a82d8cf3724a05064a859c42cca0965042482cec2e761f3b0bcd8216c14b61f7b05fd879ec2df60c0706d398da41bb21ef90454836b48dca3d9eb746d81d4127a65750bb89ea348d1b0ccf253a5ea3610020c4939868304415921e5705ab8300414921765044996c342fe21ff12f9487904a5ea0b5305cd8225c2f360b3b0b3d82bec16ce084906cc9ffd41a521ed30f9c85c5c2c4a600cad86c215c15aa67e10bcb5cc3617da1f13308687c74158616c3063b93436ca1a0a7f0ff887c7aca1b0ad52286c213410d60c6b0b39825cc1a561e732c98584361126660d1cc087fc414b60c270f1387b9c770d660da97a9be542ea60b1f0b1b87fbc8019720d860082924112617f10f2082e6c2f360b3b0b3d82bec16ce084906cc9ffd41a521ed30f9c820bcc01b0d19226050036183e77f4bffac9e842fd95ff58f2085bb47d420b9abbfad2bd4f7ea0d6132c29afc2f7eb0c0105248224cf5ea08e30bf8928143c820b9b0bcd82cec2cf60afb05b3821241b320d13069487b4c3e7276f536ba87c4ca2aa6c0135f882b641706223abb7ac23bc2f9e3e4728aa9b002f5eb0c0133ba83684d1e94af58bb2829141add52f58449859c410920b3b0b9d85e6c10b60bfb05738301c3df20b53055187c12d1eb0a4935ba821242e520d29207ac7f4417b6083b0bcd8796c3f8e09271b2d59dd618021e4112d487822b6eb65850ba15add611260b3b0f9d85e6c14b61fc705738789c770d6d75840082fb411321f191820595d6180208930fc482cec3e76179b052d82e6c3e8e0ac70fe382b9c3c4e1e4105a982eb42dda0b6d3d3ac223411c608350fa6529d610020bed0bf487fa42d1e0b4f06478224c73020a5b064387b9c192a0b53063285d4c161e4cc10b399d302c0eb17ed0bae95654164e17270f938229c175a179b042d8296c1ab60b3b05138209c3d76095b042494de43f11) (ReplayFast.packedGroup 6 0xc953b5287a4411722ba0b1f1c200418920a73058582e042d920dd5057891432cbc76363062487c4ccec672633c718e7cc178a17c5054f8367c2f3e69ad0fd892b8c2ce60a7305b59b004e50629e118e352b8e13960d2b0bfc8e09c12320d1905ac83584105e331f055287a44e68a1eaebc71c200417da089b054d859cc16e60c4b0695835cc3ed672830b4a87a54b69a0d34b3b1c200417da1f1305f4820642d1e1f0f36c185fe2c6c7080105f687c4ccac60be90b4787c3cdb060c04b2b1dc98c10020bed0f899058c2d2a1e95054f96d34bca14163862487c4c9cc60bc527d15398e3e260d93044d82a6c2ce60b730625835cc3ed67282b931c7c4c16de1f6f0677823bcd75a68e106c95318e18020893052182294154616a3064a98da416a60dad0fb697b94849a088306ec85e04dd094fa38ffc8272c1b96167304b9829cc16d60a4b394152e8e2fda08933ffa8344c2eba4d8314509387495420b52bad1c3124149217ed0f8982ac414e216710b9482ca41a525db50bae824f4e24670a305e285a3c153e0b6f06cf85e7cd35a52a30be19d754ffe952a385f687fe413960dcb05e5859cc12e60b73053982dac16560beb0b5582a74c5a22026b851c7c4c1126712306c98226c1536167305b98272c3d961f6b21919148c2f8620613ffa8296cc6d20b93307c50c8e17da1f0f0fb7833bc11de6bad054e87954cdc14523840082fb4180a1ff905f49d882e2470bed0f898330c2d861ec306f7826fccb5a1ff90be5823cc3f560c5504c65688e149217ed04499ecf4e2fa56c30558829c42ce217290594834a4bb6a709d0bae8238cffea0b13250285f0c3da609bd05c99cc749f5a179b0bb887fc417b6167b057d8289c3fa20d990b7682e443e721fad2ee187c7ce3855dc3862487c4c178a17c505b7820bc3ff21f03068c82f2c739a0838b8e1c31243e260d93064d87a6c12e608f30f458222c932156c38449821241676173b0f9d832ec2f36085b052d8356c17361edb056385eec17ce1fdb0f138339ca4820c95306182eb416a679ed0bf890932c1870c01044985bb4c6d20cb334269e5b4c3924facb3a1c312417da1f13058e85c743bfa0bfd0bfe8264c3cae0bb706a1837ac17d6081b0b39825cc11e60a73058587aac2de60dcb055585fcc2d927783043f9ecf49f066643062a85afacc870d750f3a85844155a52430b389510c3ddd5243842485cec3e76085b052d85eec3c4e524105545510e10020a490bf682ac414e20b292eda9c2742eba7ff50be18301419820d19044853e0e66422a46bbc1c31b415aa0df4b3c1c292411260b270b93914742f36085b059d87c1c144e08272b5482122db0768c106c95360e14920893065487a94787a16ecbcc1d1814ba9959838fff87dfc19fe165704db8253c18be17df0b7f8e7cc11360a9b0b3982dcc18960d730fb59d20c2dde7283840082fb4fe426c01054e8336415b2085937905d20e2ce208a5042482cec2e761f3b065d85e6c10b60a5b06ad82fec15ce0c0706438339cd22a0c94ab81c2a8c16a5670385248224cf1fa0a250594832a4114a0aa50f5287ca410920b3b0b9d87cec1976179b042d8296c1ab60ae7053387f6c2e8e1e27067382d4c106616353b015b80e14d666910b355d80eb40652410521858c4136a170cad01c5d943ffe78030fbf833fc18be1fbf0597835e43c1a1fff367682b543ffe67e1055f5e00e2eca0893230285bb4181a1f33227e923f416f20801062496ff4b3fa0c81054082b2416ae7d08adfec20042eca0bed0b4a83274153e083f0f1f85cfc3dbe0a2f0fb799204cdc21e450b819dd82b3fb71fd06cf9a984105d71fd84009dbf4b0c25efd0f009f422bdfb7d0905db9abf412ed76fd8bb282ffc137e08af06f787914ecc16afd8400831242eca09310b9885c0416920c370f229362299fb0c4f0bcf829fc156e7d08a27edd0442fd978fda9a698e749efa48fdb07e879fc179a08beb07ec2734159a0bbebfbec2ad4196a1fdd046a53df63ffe451d3d9e961f42fe21ff138be832541b4a0d1f22be829c41092173b042d85eec1126767d3cb6822cc16a5457d844993974ca7a0b5305d6934f2e2fb0c872b2e8296c14e21f3b0424579f63e260d931a749e302ecfb427d04b29397414e20849059d87cec2f360a5b0f6d87f6c8e79427d844987ffc16a6653d0538821242e76085b0bdd9e5b4ce79587d844987e241676173b0f9d85e6c10b60a5b05cd8336c2e0e1f4705638799c2f760a6705f38321c3c4e0c9506d295cf4d90a0c0d22de996f416a6653d05d697af2cb7b4c5d0449516f611260ba3045982d4c2ea60bad0b7687eb42c9a6ebd2f5ec29c46eb56ebd8600879043e2668dd36ae9e374a17a1671365e8268c3fa6160313e89a2f43e8672a106f55b2f62eca17ed0b4e8278c18ca48bd04bc87e0cd17b4d850f89522f62f5e0bcd04b7542f62fda0aa93b9e85a7413c61e85056883182ee7b633d0bf655cf63ffe673dae1e85bfa8e7b0c912a265ecf615ce5f290bcd85fc416761f88a99ec22341699633d8bae85b8c18fa0b6506a8831829a7b0c010bf882534bfe9653d86008224ce7ba1f89059d85cec3e76179b042d8296c17361f7b04fd82fec2e0e17a705738301c17ce1fdb0f2082d4c987a1fff0b7f87ffc987a5c3d85e682afad87b0c650f7c530f618020bad3c1e9cc7417421fd0bc1ec3004149217ed0521834a43d2209d9398e820d4174208610bae8210c18f20b65227485be43d461fd3051e83212e7bb0c0105248224c3ffe17f10ff887904be520b9b062d82d4c2f360a5b0ba982cec144e0c6706f3821242ce21729276e8347addbb35e905f553b762dda38610fd68303495b946dd85f687c4c19860ac30ff152b76daba68dd3c6e973742e7e7cdd85e682b7ab9bb17653a6e8273cc9b974dd8bb291374c9bb0b79386e51376179a1f8ebc6ec2ffc179a09beb46ec237c179a0d9eb86ed757413464aa10b0187d0ca1620deb0bf5859cc16e6495d0b2593e84c6ba0bcd045b85e5cfe4208eeb1aec25dc11ae))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd0ffc528ae17da1f1306098284c11ba6fc106198790ad857742b2615ccadcef95742ba21597f2ca1965bc8a215cb00415ce1ee704f385e6c14b60d5b059d836ecc8721636afe5c2fb43fda1f5d3ce55df2e2eca0ad72de59cf2c3fca5e8aade5c5d94111217e505445cf2e14161e0b0485859cc16e6177305b585fac3e567f64aae5c2924e5160892a2e5d634c976579cb8b069432cad961637045b87954cd160bab0bd5859cc12e6089b05f59492aad9717652565825dc1a8a4d88ad65c5e6c3c0e0844a565c2f8ce5220903052a87d0c1bd60beb0bf5859cc12e60b730b0d85eac2e560d35056a8258cfe9608b6a865c5d943fca644aa065c29547dd17f4b8f898224c14861e550b4682634155a17c30b918234c40c20c371ca08343414b6083305d387b9c2fce0b5306528a31cb70a0cf905415e52e2eca0bed05f585fac12e60b730b798372c15561e6b0b258201417f20ad9046e85b741a4616252ba88338411221774a925c5d0c42820b831ca05f12e17da09cb06f58909c1009744b8be487bc43c81644b85f68e7cc11360c9b054d859cc12e60b730625834ac17560deb042587dacd7167349054e59e2e17da0a61066c832f43e696b8b85f687fb4116e0bed05aa8240c131a0d430f6e87e0c8c41758b844c9af02ab170a4904499062ce5920a5b0f5d8789c3dce38612fe0827b283170ae30b1b5fa2e18aa08b4af45c5d94182a39f3044d886a4ad41668b96a6825dc118a428aad45c296c3e4e1f6730455ca2e1b5a09ad10b085f228517168d04c682ab42f863ee0a645c5c0c1871748b86d689faaa9170c011a3f9122e3dc20de10f205622e49a63276b445c7c6411320b81042c82a72c11717ed3385982a42e260ab50b5a821f42c7a175cb385ccfdc2fd9470b8400879842ec20b80b585d4554160650b0b985c5fb411260ce30fb19f42e2eba0ca305a95b42e161a32c2a685c23f42e7d750b84499c6142f5a0b9304e99902ab2170a492b888f84414b60c5b0b1d87cec1ace08490fc49f7cc18020a49044994414f0160df12ac0827c418d20b7104f6837042c4e085b05839102c17260dd33205dffd41bc5440ba68882692f0170a49044985f24157616bb0bcd8216c144e082704f6825343e660b6cbbf9d60cccbe60c0d1f088296c18b61f3b042487e24dbe60a493e709f7ce192a588137605b7ce149208693af9c5f24e5c20abab2f9c2924e5e60977046f82ffc139e173f3d7995bcc2f920abb0bcd82cec3f121ff1064f55bce1be21f892e3982ceaf5e71765247e82de4fa114af38fcc82af2e5e7176506d996dcac5e72ed10bf550bce3e861743058199612d9e7080105f687c4c2d2a1e95054f820fc1a6a46d1069585cac3e56167305b985dcc113617eb0b8d96902eee70d8b049594482cee71639064a51dce8b0a0ca533fc56dce10020bed0f899d8cccce61f1d044e8330c158616c305ab826fcf1ba17e3048d8346c2e36167304b985dcc14e617ab0f9583154131a0d35045a8348416820b80b339c200417da5981213982fa42fd2168f05a791374ea8142738bb282de4d8e55c738bcd9cacad8e7080105f687c4ca5665db3247e9f4242d2a1e95041f82b7c3dbe0d3534c0834ac3e561f430b3985dcc1136171b05098304c3ea64f40b5d9da724f3914bb386868f84492a23b2d13689cda2fb670b0324c2576ce10020c01052482fb4e566179b059d821243f120ab106f887fc42fe217c90f5d8296c18b61e410f389aacc2d2a0d95056f87dbc179a4824b559df424179a161eb959de2cc149152b3852482a5c153e165f346e8367cd66648b30fc482cec2f3678b3855d821ecba6617c8a459c300414920df10bf885f2415761ebb0bcd8296c16760c5b04248790415621e713c625acce99fa0ad532d083154182608633cb88b8c2ba670c010bf6837c412da1f8935dc82cec2f360b870fa382b1c3cce088d05a6821f4dc660ba1061a5b8ce12d2372139695d8ce10020c490bb287a04130209310b988232419920bb7063b878042e021e4905a4822dc179a0d450bb282de49b117833866082e02b0670b0d1f088296c18b60d3b0f9d8361c3f0e0a47042487e24b7a626d135c059f4e2e8627692d525ef4e2d9a6980ade9d8f4cd7a70c010bf6879043f427f7cb1e9c30042f0208213980832d4146a0df10ff897aa4a7825100bce9c224c2f5a5c40b4e9d29e4149149d38524827c418ca3928b0e9c3004149217c9055d85aec2f36085b061d824ec16e217810f0456b4e1b8e0a273e6952b4ecf020a4ab969c299413c552d38f3293244192a7cd38b769734ee9520892b669c7c4c1b26089b3948859cc1bd64a90bc69c3444c82958d3852485d943e261ec90fe499c0c3d6609b306d982b941bca1fe5040a83054141a59833a29825dc11be0bff0aff8273c11ae173f06c98226c1536167305b98312c1ae61f6b2a78923f4f67a717d3e2983254e50617ef0b38821241676173b0bcd8216c17f60c07360082b6419b209191f3b82c14d87a096ebe29c292416520ca90f949490ae8a7798333c199d0cf526719330299414c80a60b5732895414e3c2e6512b029c265cca2540538400831243e261fff328987f8410220a11056485d241b26089b064d82a6c2ce6097305b9832ac13560d6b0fb59e64c3fea17f5056a859b2f3270bed04c18590c47420a9cb8c9c20043d020981063b8e504186e089b054d859cc16e609cb0fb59c24af5271671042482cec2e761f3b358985e6c10b60a5b0f6d87dec17f60ae70f3d8301c1b4e0a670fed8321c3c4e4c62b849c292417da17ed33e095c842f861edd054e824f42eba6b130424829c416525db4b589c2cec2e761f3b065d85e6c10b60a5b06ad82b9c17ce1e27067392e8aca270bed0f899688ceb460849059d85cec3e760cbb0bcd8216c14b60d5b0f6d87dec17f60ae70bdd879ec2df60c0706d38299c17ce1fdb06438789c19ce4ba30be19318ccbc61f1d044e82b0c2d861ec30f49837bc14fe712304df996b43f6263e30b398272c2ff20919068c822bc154a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9033c835941e2ce6089b1cf95e41ee40e39f3044d859cc195623a0a883c2fb49c0e0b030fa1837ace992735aa703d9614e6b65b74ab03c296c18b659baa303d522c5ffe5a8b17405a81e189666910b255c81e3e860beb04b982aac47417c0785f69901c3e8636e90bf5827747431640785f68337415ba33c9045a5a01e17da6007059e85cf44bc1600785f685d0c8da217eb0f9a82dcc197a36d0abfdc2fb43e86254d06f585fac2ce60b7305b58592c153a0cbd066c5f7eeab9609ecaefdc7d0c2e867ddb0b81878cc830165fbbb7d927ec2d2e09570bab92bea93f7717b2f7d91cec1186175f04ff97deabdf709370bdb829dcf6f576fb85f687c4c14ae1eb7042f82dfcf6766cfaa57dc312417da1f132fbd82b2416ae64fb367dc7d0c2e867ddb0b819c742c9f70bed06f585fac2ce60b730f5582dac2c960a9d066c85cf4f6b55f7b8fff9c5ecf6f6677b067f9cdeacef7737b0fab9aeeaf6f71fff050b826dc13d2733ab9bddecec3e8617430b81955ec17da1f130fff8317c92f5557b85f687c4cd7761e9724bd565ee2f360d47057a525eefbb671d0b8bdc30041492176505f687c4c3c621f310458832c41a6e16773d9d87d0c2e867ddb0b818d3a4153a083705b587dac2ce60b730625828ac3e160a9b066c82b641b260b99068c87f643c6e0933051b85d1418ca0a1506c2835a441e21e070b6b85e6c16761788b5ddc2fb43e2609e9399d91cec19860ac30b6187b0c3d266f3b205d8336415b20b1924dd566ee180216e12f9d526ee10020c490bb287c0c3e860deb05f585fac2ce6097305b9829cc16160d4b04358202c11961e0b0b95859ac1636303105c091b743db208a10550829343e6a571b107887c242f9a0c71041482494187140bb8b2582dcc56f95f3b84f087902de771765068c8589415b24ad30bfc51cee40067b3b85f6837acf3b62bd0a59dc5f341b3d733b84008312419920c770b80879241692613b05b585dac446e167304b98312c1bd6084b066c9f76c14b1613b8bb282fb43e2674db054e9f76c1bd60beb0bf587fac2ce6097305b985dcc1a960c2b044d8232c1436099b0b2585cac1b16092b0f6c8336415b20cbd068c858dc3e6a1735061b85d14c7b60c930b818349499160865050a87ffcf1a60c550b3a833a42da6082d0f9158f6e72820833330d5f76e17da1f130fa185d0c2e06173d0f418c8ea8bb717cd04df5e76e10020deb0bf5859cc16e60a730b258336415b208591d2b5bb6e2c96354d18185db6e1a061719128859b6e3e86174306818e082b5b7080105b5833ac2ce608f30625834ac3ee65cdb866c87cd4ead22c0eba6dc2fb470420a9d0ba187e64c5e558db85899c36c2e2548db8f81879d2e1b717ed044985d8c11c67d0abfadc31543ce95f5b86f585fac2ce60b7305b58592ce505475b855283252f6b7080106248204414221ff4b9adc2fb41bd60beb0b39825cc3d560b6b055585fd42daa0a9d048188e82f2b71e910b9c5656e131a1e893ba085eaae2b7694104495456e14921ebb0efd85f243cca0b51053c5396ec4f26bb8bb2dc2d9c19ce179b06ad82e6c15760cbb3cb45296ef67a2c00b92dd69ac3cca59c0b12dc79043daa094105c05716e194a705ab62dc2c2cd636167323155516e11261ebb06dd8296c1ab6206104f395c0ae0b717ed044991474f67a627905a987e2415460b3b0b9d832ec2f36085b06ad82fec180e0ce70f7c85c4cffea5e810b825766e1492089338cd85f24ebf20a5b0f7391dcc16a617d304d69c612e3370893055d836ec2f360d5b05b38279cae060d12bb4dc31cc580217ef057387b9c13ce179b052d8356c16760c5b06dd9f26e10927ad905245b26e2fe63a7f047987a0c10361742a24dc319493a60c950fc48b244190d709b85f485fa43eb1609b840082fb43d2a09950f6f82e0c10da5e28ab8dc7ffc2e6a1f35062a830b2b63717210f285ac6e17da0b0b0f85859cc16e60deb0fb59a242ba3708930ff89ecf4699a1f8905a982cec3e76179b052d821ec190e1e272d3594fac2dda0a650be987b441929761b924083252ac370ae339645986e10020c4905f687c4c3d0209810498834c42e6208c904eb85cdc3c0217010f2482d2487d60ba30b19830cc1466174333e985fac12ee0b730b1b9f6a42c96093d045e8318cdf520ab731f59b0accdd60ad70ff887e22a7d7294d2d3558fae14c20cd8a1f5d7e0417da0deb05f585fac2ce6097305b9821ac16d60a1b0f058592c2e560b1b054e824f43d061637247582b5c8dd66c2b3375c5f34116d46eb8bb28298415121f0906729a2f43f5a496b055b9b3ac105a0976b675c2b8ce5920a5b053d969acab160a65040485b4412d148eb8484983accf166c2ab075c58dca2d60c3736b582984d2d6476b04bb965ac116d476b85719cb2414b60ad9066c87e641a321fd70beb831943ef259c0b6b5da5ac3fe21f89045b965ac12ee0ae337d4565ae3c461fe2b4b5c2adc92d7086d0bea82932a2d709f937d5825dcf4d63081052d87aecc2561f8937d482b8c96997a6bbe3592d32b4d70a49044987aec3c4e1ee70be48a8b42dd97c6b8600829243fe20ae337d496ea4e5921789052d859c43ce21ebb053d85f243c820a6504b685a8412d16fab8ff182f34114577ab8bb282fb43fda1f5d05bc946acd757097705e6822dae7570deb0bf5859cc16e66fc1058d87f8adb57089926558588cf89608050b398372c3f16089b04b990aac728151aba4559e2ac186e08993e25859cc3f16089b26558e5049556080506e5825cc85554aab85f6823742e46794b0fa150aae14960beb31e08d90414b14cab8bb2885043c4a0beb33c0958aaf15716372c55c5fb4ce560892a455c5d942fda089306f28e7cc1136167304e5958ac186e16373395cc20414b61ebb0f73984ac3f120b3b065d85e6c1ab61f47056382c9c19ce088d0bae9ffd419c60aa3058982d4c969a09bd0f3682d32c2570a4904f882fc42f9258d3045287854618d562b85f69a8ac17f1462b86f58a902f457176505bc9b0aad457) (ReplayFast.packedGroup 6 0x167304b9837ac19366d06ae5bdc2dcde6d6cb785248289c3c4e179b052d82aec3e7617c90fc4837c4b69970b784199826c17060df50fd69746c183d6f37862487c4c3ffe65370fd685bb4155a1e75246d825d416060d93044d8326c2ce609730579835ac112216493aeb594de3e260df505fa87e0c17226e370fa1837ac2ce6089b056f9835c1b256e37852487c4c3e060b0305178364c1936097304f9879442d5217c9055d85e6c17b60c3b059d87f443f1208492da682a44c4f20b70ac1bc29844bfe172b05b985fac3e860b033c6b5ff5e2eca1eb31cf98226c1936167304b9834ac195609f304d5835ac4bfe0a61067e9634c3ffe6ed70fd69975cebaf166d05c696d32cbaf0c49052485aa4175217c90bfa82aec2c86179b0f3a8289c155a16ecb76bc29241bea0bf50fc18590c17221e5106ba85aa42c2217c91c2087f42c5af4cd7366b50b5e2eca0b450fbe9b3cad9af0cfd28ab5335e2f9a0adeba6bc2c0ca9af0ae1067e89ba44bfd78d78f89833f44bfe0d2b395091b42a1af448b06005835e160616ad0f3a5fd5ee2b63e10afabc2004189208d106688784412224000a3abd1c2c19b27557056c5ad5e2ffe4f1138e487d9aa6af17b90f5c8e0842e3216d8aeabc783c118a0af6a6abc2c348c0d7557840085a243d1208a1056082e02b2af0bed0f8185c647ffe0d42a8abc20042eca0bed214b82984c4ae1fe5040a8e7cc113616730625834ace4ae6961310b5c95e1002709b05f65895e10020a490bb282fb4f32e621706f482fa42fd21fe9068b8375c3d1e0b8f0b2785d3c159e0b79057082ddc13d26597062285b941a8a0a4522608273c191e1f0f04879d00418e60b2d184087c94b1a64d97852d87aec190e761ab2cbc7c4cba2e1f58bccbc20042eca0bed0f8985a543d2a0d3505bc834ac2e5646d10b3982dcc113617eb249887d0af52f17650fff826dc129e17df360082de4ef0d4297840085d9417da40970b4a87a54153e08b50695859cc113639f305bc87c4c4a9a493123685025e10020bed2c8b82fa42fd2168f338b55c5e118a0c8eb38bc5d94a62e08151cf98226c2ce60c4b046c54c5e2eca1f1305bc82364ba2f0c4b0b25859cc16e6089b0bf59b41a8a2f176506a298502b22f17650fff9885c136e0c5f330b82954116a0d2b0b398226c73e60b7920655985ed42e176505bc9561cc08d6a178bb287acc1366081533335885e4fa25c16a10bc5ab4124616d2ae0bc20041892176520f3878c412620d31059885cc419920a1704eb824dc2e6e1eb70bdb829dc3c0217010f2482d24985609090f749979c14c25de70b59836cc3fca09770b629431abbcf40cb2ac387cd4ebcf0bed0b6a9c322cbcf17653113831142d8a0cc504bb830dc1b66758b37c45079e18921f132fb39ae84c9ce0903052a834d4d8020ce1047090e1c14e609c50be2859cc15e61f4b0655837ac1a86223f0b7a95d1ac9cf0bed3fb39b0043ee608f3067582a742daa0d35062a8367afecf7787360057d9ed44e08010bb282fb43d6609b306d987f94182a76a7333396b6c153a6167069587cac115616730bb9823cc14e6090b04a58336415b2085905c082b043d124c66b0b3c200417da08b50f9a8595417aa0cbd14ff82e02cccf080105f687c4c1b267787044d82a6c2ce60b73069587dac116a58c70f9a5319e17da1ec50f4b834dc131e169f042f8797c16be08df0b7b96b6c13d20b2d0b6282a74d74e08f9320087abc3e0679db1c108350ad74f7ed105f6834ac2e5608ab0b3982dcc11e60a730bf58252ce5060cd905b78f9dc2e7a1eaf06a187fbc3e06082f0f928d40414b60c5b2cdd8c202ed4f0801062482fb43ffe1fed048182954a24e08b5069582cac2e561f2b0455859cc12e60b730bb9823cc14e61f8b06d5821ac16d6161b044d85bcc10160aab0bd5879ac2fd6090b04a58e7cc1a860d4939418336415b2354d1f3b8598c14b217190f6e95d1c11420aa1044887bd42d120c4d0bba821c43e1a098d0f565449e100217652065822d4182a0d2b0b95859cc16e60a7305f983344684e08d0b513c2fb4c08e0d2b2cd085caac44f17653d1582cb42c5a08b704bb82adc18aa0db333e3834d413aa400904819b8b45a9950278bcd8296c3cb60b9b0f9d820ecf7014fc785858226c1b365ec6b3e3c5d94ab0e0be535a356f1e12067db2b5e3c3154116a0d2b0f95859cc2ee60a7305858242cd38d4dc785248224c3f8a0825064a5171e3df6515b05529e56ad38f74c70b445271e1126725b0b7682e4c12ca475b0bd657b1e18920a490f898224c169a1f4d04b6879b4174617c905a987f242ea616c906c982e0cc6f15cc784008312419e22e88ba63c200418921e8904d88979c649158c78b2a82a7417aa0b80b863c7c84170150c7840083124126217310b808792416924347056b55d1e189209031bc088e842c520890b5a3d7a1c17d94b4784008240c47420cc106ee50d1e8a8e0977059697f2ca19657fb283882c0cc7b545478bb2836ccf80e68072ce45251e10020bed26239a11c2ce60c4b06f585d0c4fe20983054e85dac19d6097304798212c3ee66c01045a87cd43daa7c4785c0829643d8208d8a623d511cd8024446aa23d45543c0650b0a223c2004116a6bd10f9a5a11e17da1eab05b590c1aa08f7c0733c35811e10020bed045a87cd414aa165526435de1ea1620b032dc359e1e17da68072d6d82a72b70f1f1306b991eb4a2620b730f4196fc2870f0bed045a834d4d80247ad059e944c2ab0f0bed0f89834ac2e5646d10b3982dcc16d6089b0bf59061e3e8609032f8357a1e1a56172b0f95859cc16e6177305b58226c2fd6171b06099b21c17da1f13069e85e8c6e4a1e42b643d28ac15394c878f6a9521ae90f58d33bf95521e2daa3040b243c200418921765054085a043fc20811050882b2416f25706bf83d634ce5e55f07854e87a0c6e494f0785819b26c1b255707aa8382fb4a20e39f3064d82a6c12e60b7304d587dac860f0a9d04c185b542fe96d078fa1924c42e857507ac69960caaa0f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1eb04fc2924e63e0a5b0f5d829ec11f61dfb043385f2416a24c9104b485dc41be266eeb98fc224c18b61f3b046387b1c3ece08490fc485dc4ca1a0a7f313c9ecf4bd52088d06f782aec869e6f3b0bcd82d4c115e1f070b5283252ec3f661f10789f07acc3f0801058587c2c2ce60b730625834ac1ae6621fbab49323c17017c1fb5e3826fab83f0b2d05169b7bc141d741fbaf78283c925e17650b0687e0c4fe20d430572830543e0645af0539879cc1ae6291f0b39825cc16e60c4b06958302c2d960b4b149087cd42db20ad505dc859442de16def853f9fe3c137d75ef848482cb4b1a65acf22e583034ed5e1f8306a187c0c115e1f1f23778296c3e761f890bb887fc4cddf650d053f51bbe14921ebb064385f1c2f925cef0532827c4b3821f632c9c573be3e4a4773064a92be4b3f20a6506b29673cb8b60b3b3a8585e6c3ccd50ef852485d9414c20ae136008283c14e61e7306b985b14165a58d30b39825cc16e65acf22e587d2c13960deb0b6587c2c16960c0d3337859bc3f0627f106a182b941bca1f03045785b6413720b590bfc87c7c1bde1f2526cb8c202ccdf0a49045c87b64f75e08af22378296c3d7608fb0efd8321c2f8e1e27043385f243cca4c9124e3511be3e760849055887c7c6102449b06f7828943ff1406f852487f6c3d760c8728ad85f2416a21e6533b987f42f75f0c49052485d943e061f4306f2820e418720d190f88837bc2d921f1f0b548c944610145af840092abc2ce60b0b06a582b2c2db224cd05dc82e042ca216551c698dd02ed5f080106f585fac2ce60b73053985cace5e14aaf84008282c1a561e89045a9323c5de15caf840087d0c6dd2254d06f5859543daa3830bc57c5d9417da1f1336e7877f417fa1e5705db820743c3a0b7935179acbcd8020a730b39837ac2c1a0d42b597c5d94fc5e1fe515a6837ac2fd6167305b9829cc3f16164b0b95858346dd24c8f3e2382002d25f1f45058f524be1bd617eb0b3982dcc14e6698ebf17c20042c1a0d4306f585fac2ce60b7305398592c2e565cdab517c5d94885e0ae50ff2858341a860deb0bf5859cc16e62baf0b2585cacead1442f95a6837ac2fd6167305b9829cc2c96172b360085d942c1a08b533e7823942caa2baeb3e7dd5a4606147cf8bb2823942dca748f15d752f3e2eca43cf181882394575d43cf8bb282c646a22748eb6e7c7ffc889e165704db8317c4fa271cebce7d873cee9d59cf852487e24b1a6418eb8e7c5d94c69e61cf8ff29073e2c1a46cebf67c2f6c1076179b0f2d82b9c150e4577064a51b3eae62454f246756b3e1492090905969634c92a23b2d1ac09642c14b60869062d9d7cae99f162105c05533ece9e1f12b267d3c44a7c22e80bc67c5d94b3760d4506e75233e3e6a16d535f8827d48a9e608f24a357d3e18020da1158853d3e2d8a1788bba7c5d9416f27e4eb3a7c29cc3ee6167304798246c19d60a132f50884a2c69f554f3f2750d3e2fda1e6d0bb183534162609bd39645553e2c1a654fab989153e17da6c01262387dcca26208f304c18a6dac29f59bb3cb45053e9e2217febf27c2fb4f09e39f3044d82a6c2ce60b730695835cc3ed6160d0f9a9111ce061524f8b18885348d1d424fa6e39313c3e0e38812cdd5313e9b8e1f0706439409c150d444fbc879b63af09f160d28235613e10020bed058c85c646081504f847c95d04161d404f97848e7caff1f0801224796e3c17020cf106ea8213410d6758f063556e3e1762095504c69656c6cd20baab1c7c2834cb426ef6bec7c3004dec20a48b6c7c7834c42d4d8f863282e12eb1f167304b98282c2e16760ebcc7d734c1929598f8f2c82e12d31f0b0b0f058592c9c1d518f850690bcac31f0a0d35d95063e10d217c8bf47c2dac3ed6167305b98282c3e163a68b347c27f43c25468f8524837b460d20a27049385e6c3cb60abb041d828c42c6209511e045323e2c1a5a28ba47c200418720cc1041c5123e14e6688f06b95623e3e4a0938b447c59cc16e60a0b0f859d83ac11f1f350b7a85b54d7e15f0f8400831242eca0c151cf98226c15361e9b0b3982dcc11e60a0b06b98222c3d12750f0b445743e14920893051690082ea1f0bb104d88c922ca1f5cc70b445143e2c1a7690bc87c5834c90d590f8bb28246c3e3650c10b39823cc16d20a73068599a82dc1f69772cdd5383e41e24756bb07c83c4b115560f85248224c3d761e27106087cb4115a0cecb907c2fb43e26091b058d9f03e2ce60b7305b58226c2fd641870ba15903eddee0b1b05b985facb78e1f42a407d23f4e01f7691377b5403e17da0a730fb9859cc11e60c4b06f5833ac7afe0ad8b3fbc7f34f7ed47f793db937daf7ef5ef7228b979dc12361f1b0b39823cc14e60d0b107887f348ead4df7911b947daebef0c010fc48f3442fe2364cbcfbdef4c2d9a1f430b818340c930951f790f98e7ccedb674dabf7bc2e843c815ef78fe69bbde14260823051192612adef0849317b97aa413761e5b04a387ad295ef0a4904f6831a4fa0162f78fc482124180217f12f54879041576175506e0965ea89ef0cc10b9082e02b1ef1dfd163f5a3de188a68e9064f5c3de3dce2c013b3b583de3e2626b505f685d0c3e861e83163b5ddde13da55a1043c59dde10020bed3dbbc5a543d2a099525bbc340411027a76a9bbc300416260b670bcd82e1c3e8e0ac7044687d3413420c34a2bbc224c3f660bb305a95a5de18b62e99052d87aec3dce55cb1c305f9de198a7c9aaf3bc2c2c9d82167339605d9de3d761e270f739f7ec70c17a7786249cedce0ee39f3044d8326c3d36167304b9823cc195609ab0445833e4775e0a2f0f819236c1aea16292ddb5c1de18920cf91dd7828bc3e060cfd0fa1916941bd61f110b3982c2c3d565bb78b6487e0c2ca217f4b9dbc7d44c5ae63b784fb85d94b36e173f2685836cc1a8a45b72c1b9e6da8b6f0ccd36795e6deea0e7f06acdbc2cb4d9ae0cfd3feb960dcb1a66cb70f899aadce16e5cb7065582aac2ce60973044d82fac90216ab78f8987aac1356) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6012c699172da2820a730b398272c1bd61f430ba189fc43e0616830b37822bc80de0a5b223774506cb5a0c0104499ecf4137e0c555e2082dcc2fd61f430ba189fc42c061f030b41859bc115e406f68c08296c18b6163b0f9d8231c3d8e1f670fc482124111a5ea905b890d3c15760dc10fe082d4c2f3616a5057d87ce3788308010b2585cac15b217350f6a82e0416321f190457837bcc4f245ff0fc471107cc027486c220c2fb43e26ad810efe82ff42ffa081d0f0e8ad34101eee0106f582fac2fd6081b0b39825cc16e608f3053987bcc16161eab055585cac2cd617f336009a4bc19b20ad90b06a76053702bb818639b400491f99b81840087ffdba0227af3a4382f8d07020c2d2b8d831543daa783322d260e0610027783056a96c6c2fe99d819d66993fbdb03747f51006b6062c1acd81ab9891dfcd802b581ce4082fb4a31e0deb0bf5859cc16e61f8b05b58592c19b20ad954c0f240414b20a9d0f6a829542e69d1818f929396c89361763382d7060617da1f13343f9db6cbbf665facf40c88dccdb5ee818bfb82b3417edce81c08082fb31d03160d7b40d143c8efed681b600a72043e26518f355ba02041bd60beb0bf597d6c2ce6097305b987e2c2c36089b0bc58286c2c960cd9056cb240578020c9306b19ceab3903747f13f87b20614921ebb047d877ec190e17c70f138219ca5a617c8d240c316c1a761f3b0fc49a74cab023df70bcd8782415b60bdb06a8836443fa1d081a2ed82b858101e08184168237b4103160d4680702069676bf00c040c7c0cd0fe1f42df80c2835ce01df01860098a7c10120c090f2085a44a49e1e15068a94004a381e70185f687c4d1a021dfd05fe85ff4103a1e1d15a6bb8041bd60beb0bf582b6419b2167304b982dcc3f161eab0555a7405ba03d20104006740610020a59055085c842fe98d01b50382b6419b20bed64809403df202c501854e969fc16d5f901840082fb415ba09dd064c8b03ca9adc901840082fb42e7a0cbd042c944c48da217350f6082e0302030a732898893fc2ce6173d17267b80617da0c4b0b25859cc16e60b6b0bf58ad341539e6019bd7833e44fe208af0bf582dcc2c963af2cd00c33e44f5e4bcf0b9772806118a0b1ec500c2b6550020cd8d900df7fc3e25d2019818833043d820d74d100c7d0c6c8209030581979f3780308010f89996141b26940105c082964193217a3045187f8b2803080105f687c4c14021721055085a64101a1edd051987f8b50030801344582fb310030bed0ff69b6ab60031fad345e740063e2a4a5ac800c29cc3ee616730479837ac19d658feafffc34a4adc16fff8bb29de1ca7fe0c151cf98226c3d3616730479837cc11165f56a9ffc7c4cd1fe3acd3effc2c2c11166c5b0b39823cc1bd61e9b2408517fe14920b3b0b9d87cec2f36085b052d82aec178e0c872e7785f22ddff0c99052c82362edff654f3ce785d92cdff0a7306b987dcca162167305b9823cc1bd60a9b0675983daf9ff09f1053283612d9ff08a513a5533fe15360b73376d553feb30268f6b27fc200419a244f70468563fea3420becb47fc7c4cef0e577f0b39837cc1bd65f570fa18222cd8b60b03104455dfe1616089b373f51dfe14e60d730fb9944c42ce60b730479837ac9e61437f86438789c70c209ed05248224cfeae3e1106599c502f2ff0a5b0fb385c4c162616a3055189d6ac2ff3acd2fab505fe141a7786bf3fc5d941b66640eb73fc7c4cbeae4f071163559feda1663a11d968d4f492a15a7f8b39837aca31d4a7f86528ff7ae4ff54e10518549fe141a47f6b13fc23143fdd427f86b988684a99d5c7f8625835cc98ff1f6b10bb5d1fe1bd617eb0b3982dcc16d6164b10bb5a1feedb67b3aa43fc59cc16e60a7305b58592cff7f470b10bb57efe17da1f130f8182c0c120616d906c982a743f325d80b5dfc7d143e3d4bbf85f687c4c3ffe78af04618330c158616c30f6185a4c3d260b570fab831dc2cee16cf0baf834fc16fe09ff067f827a4a97e1e79067c8debc115e72bf3d5f51afe1a1a70f6bd5fc58343f061f033b578350ae57f6c010539859cc1bd6160d0fc197a7ad97f3cd1387b85a44f69954bf8bb29ed7c188a0be50ff2908fc14c2523f319f82b84141e1e0d36008291414e61f1f06f7859cc61020deb052d87aec11f61dfb064397b7ac67f17652f1f8283c68e20b450b8482c2414e61e7305ff859cc12e60a2d05d5831ac137e0a7f04c6824d410995e3f8b1682cb414fe0bff0bf18246c2e3616730bb9829cc10d61f2b292f548fe2eca0c733a1f508fe97be543f0bb28283c165a743f86a282ffaa87f176505a282ffc145a09bf053f8583415aa603ea81fc37641a71603f840087cd41a560b2b0b39825cc14e6086b0bd5821341a120cf111e38263297bf1765326f825142eca0a0f2d6f966ec17361f9b062d85e6c10b60a5b052287c1c2bf61ebb047d858343e3e0def3b5797b7e2e8627f10b41859bc7f9a0c65064a9aa0414f15adf8bb29172cb1a677f30f06829143e3e0def2e578c2043e060a5b2377822bac9bf17651600831cc15ce1ee704f382ffc2f360a5b06ad82d143c8a0b3b062d836ec141e0def3c679f9daf6bf27d120af85acc3e2a2c01063982ffc1426091b0b8d859cc2ee60a73043587cacb2be725f04df5657e14c2354905079497c14fe162d3d9e5057e2eca745f05ff836cc1426091b0b8d859cc2ee60a730f2587cacd8026c5eb92fc7834fd15525f84008583415aa0d35207882132d8bf08010b069887ae8bf50ef2e0f9d27ca93e529f0507966ec17361f9b062d8596c2f36085b052d8796c16761f0705b3831ec2bf60907041387e9c3d7608fb0ffd85834bb3e177126865767e14924f4f374f8325416523e110be485b4412d24c9106b69dabc2cde59c10fc1822bcbd3f1f0306a15ba7e3e3e0a490532859942f925a6b05b6859c415c616f9382696ea2a53f160d3b0f58a7e2fda0ae32b0d82c4c137a088d0fa65d27ec93e549f846287c7ac93f741f0b3787834ec3e0a0f2c699827c18ca) (ReplayFast.packedGroup 6 0xb5f049f87bfc133a1f9d0bc98314d0622d0915448b72443cf2a710ee48c5d95de222e810bff8296c1b661f7d0f9d92efc105a160f0fc483114198a0bef05bc858348efe5f5b21796a24618e617ff0fbe92efc179a0dbee848f5c45de2217ff0fbe92efc105a09cd0b07859fc3fe2089ef788c290c18e62e81052d85a9c3ece668eeb88c5d943cf208955388c5c5411f20cf90f37832bc19fa8b110b07825142c1a47f6c588c5d95cf82414f06d9835142c1a36a16188db005830183118524b22842c1e88e14770b0444108e0a470bcd8296c3db60abb0fed8789d722294610be482254b601b9118600829243d92d11106d097d3c106208950454837b3a223332d0418858c411f21750e088c29242ecac1e17df087b257fc29a110f3c878542e2a08f90f37825150c22179b05b3b3584829d86118f1d835ec3c0e598f05046684618020a490bb28290c5d025ae1052d8316c1a760a070fb3879042c120a090648836fc2c620bdb0bed820ec2f36085b0f2d8791c2df60da70493827b41bdaa0610f26832a411060cb50506830843e720885065782fbc1af216457ff09053c118a17fefff0c7f34fcfdbfe1860085e0582c2b7e117408296c18b60d874cd06df862eca1e790b8a823e4829e1e6f05a2b3583f7c30a490521bf3857bc21fa90634827b43c4e0927052d8796c2d4e1f67041d828c42e2a0d130f7e6f78618020a490be482aec2d761ebb0bcd8216c14b60adb05ed8371c144e093b062d827b41bdad1e10bc087e841b425f4f065a820c419f2a360e8f0c30042c121e410f26ba28383c31765063985ffc168a176506df87f34141a0b793f3f63b8614fa96e10639823f42ffd96e1860082925c5c21ec9517082ad43f42aae10bcd82d9d8941aae18f1d858243c9a09ed0f138296c3ecec4a0f170ff38545c316470f2d8239d8941fce18600829242d6a0ab50fd0b13842f360a2704f6831a43c9a17c90b048e6a42d75c4e186008292417360abb05c3879042f92cea10be08ee4311c30a490bb2a29843cf208950b8a823e419f21e6f06578251586c2527f053eb128416ce17670fb38239c2f36085b052d8796c15760b870b6d82f1c3fb61e270b2385f2413da0ded0b5a859a412da08315c50a8d8611ea0d90e1b0c29243d928d610b238796c11ce414f6250b358752c20dbec6b0c3005e2c217810648836fd8ac2f96162507158752c2414f7cb0c2d9c3ece179b052d87b6c6d99a9618bb2836cc3f9a4f20f8b0c5d95acc2c16120a7836cdb9424f20e0b0c300416ce17670fb385e6c10b60a5b05cd87f1c130e1e277f5087903acc30c01053eb1284156a0b670fb385e6c14b60b9b0fe38789c3c82aea104f662987f8c21f9b062d8216c14b609071740824543e2a8e20fe30c5d95ff4216b3063985ffc168a08fd0bb2836fc3f9a0b7931c7651861492084706238291c2f36085b052d82aec178e1fdb0f1385f24146216313ec7859a42d2217ad0576681861b5a17550f5a8e18bff4308010624829242eca2e8119618296c140e0d87052385a9c3ece9ca135ab9933c1b660b456250b7285d5421ec90fe496b841b7e99a104a0832442c62083b0f2d8249c13da0ded0fd6832a4192a1f0506d282fbc84fe1e2305c08284c1236590f0b39824843c420b0b0b45883c4932199a1860087905a3420a310b1882e8413226a04e8d0c2f6c1076179b0f2d87f1c124efea184f6837b41b5a08d5065aaba863faa0b6ce750c292417b617db041d85e6c10b61e5b055d82f1c124e17c904f6837b412dab8a0f550c290d32420a4905ed820ec2f361e5b055d8249c2f9209ed04b6859fc4fa2618eee50c7f341b7d9ca18622828342eca0dbf625082de5c942176506d999fdbc94317ff5250c2314113dc4a1853e823f43c2617fedc50c30042f020a357450c32d42eaa17ace450fc2843e8a089ef850c2925a24208950639a34854642084975909ae0417b617db041d85e6c10b61e5b055d87f1c178e09272f54bec843d92172905b682bb3f6430a490be4831a4c5c20aecf590c292417360c5b0bcd8296c17b61ebb051897ffc2c61a321852482cec3e76179b052d87f6c146216312fa787ea466598d21852187e2416761f3b045d85e6c14b61e5b05cd87f6c2c8e1ea74c90c28c42c621efd060085ad4156a17c13f7b744862ecae7c106899053c1b660a0d7b1087e2492a20b3b0f0a85e6c3c0e8e218bc28227bec430a4347e0b88841092d421055d87aed8042179b052d82f6c134e0dbf35c0879e419f254ff0641823f4adee480ef110c290c16761f3b045d85e6c14b61e5b0fe38789c2c8e1ea704f687bf56f820ab4ea10c5d9410927e772f5482fbc2cfe1e454410879e419f20caf047e9e7dc1b7d882185249ae04b5c2083b0be48796c18d26820e010c2aec2f361e8704238371c144e6bd306f6829c42f598fc185cd8fa8495edb7c18524831a43c9a0b6cf3e0c29243ece0ce72b888296c1ab61e27065d98043d7831f8904249f9dcbd526bad25df6cf0618020a4905cd82aece895a3c1dee092efb87830bcd04e6b5a03fb831fff055f6f70610020c496860824c416620cc905db831dc3c0217010f2482d258382160d50e08cadc15c2fcc122e482fb4d756c501049e92d34831672c937d496ea4f6d1a1c18fa8b7b0383830c735dc0825dc105a0ad6ef60c5d943e261fff337582b5df98245c946608260c2e860deb05f585fac3fd6167304b982dcc2ee60c2b05b58226c2c960d8b04959d36cc7b60ad906748324c5c526f40fe60ddeac2d8a0cc504bba2004186dacc1850599a443c158cc185f687c4c153aee0105b587dac15b2167305b982e2c13960deb054d87d0cc7b61f53056985c0cae421698e860c31243e26d08175a0827141b8a165f06af835243e921f517da0859cc16d6e7410bb9b5d063fd6160d2c7f79d062eca1fff06c5824ac6399fb418bb287ffc13160a2b18e67ad0617da1f1342208330c3d8616930507aee058682160d46a070d06d8020a730b39837ac123646dd05ff943bc4fe237aec6a0daefd8882)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xddf18bb2833e411f20c2f04d79de1c3f0657310f81888dcd80251f70ff285b94128a6e0350c895c6b33e30cfd0bb282fb43e260b795a78b6dc43e3a0cc304df92efc2f9a0a0f4f788344c15c61f1ecf78c29242eca08934e7882d4c19461ed306e98274c154616ed06f7825b4148a17c95178a07443d220aa90538833e5606258d306cc966ec7102167ad178c2984b1a6451d0f0a87c7ce1b6cb70ce78c5fb42ec60b130beeaf6c507621f1eda78c2fb43e260893058e877f417fa17fd0b5fa67441bd60beb0bf5859cc12e60b73053987aac1556164b3600bedc53ee20b530f3685bb4155a7f5acfb8c20042eca089304e982a8c2dda1eef0fd68291415b21ff506fa87c64e18dfb71868982b8c163ddb71840082fb4f6eec57125df72dc63fe25938c5b8c224c16a679d30f3682acc3c2a58d2d1b8c5c4cffeabdb0c1b8c2fb411360a9b0b3982dcc19560aeb06f587dac153a090306a185bd4968e0c8d1bc0715c61126477f2b989b005ece208e30bb182b8c16a6c1715ac08e7cd30e2161f0b6a831544bfdc1718bb287f9495ea0945370182a8cae3675e70b8987d757b61f6718bb285fb411260b13068985f0c2fbabdb1049ea3ec41212cc715c3887f942dca4af537018587c1546571b28c79d79c16a60beb0481820cc12e66cd304cd9dc8358e398711cf9731c61492089341d882d4c2ea609d30b76825b42f921fc97fd8ae1c730e239f35ac0661c611360c9b054d859cc12e60b7306258212c3ed60ad9066c8f9dd3fa20a58ffd8c5d943fca5b753022837ac12c616730b0d63ec62eca08934698a0ec416a60aa37dd882914128a0cf6fdd8e74c415b20cd959d885f351a0208ef1cf98c684e505b3b1840082fdc19ee0c5536ba82a842e6983b18f36859946e21bdb18bf68290c2eba632104fe6b6c6180217630f36835342e9a1fa1061a656c618b61f3b06838231c3d8e1f6713e8833f5f5a286b105308200417dafeb10b4a87a54132a1f37054f87a7d0363083f67187fac773a2aeb10b3b82b85c0620a0ed758db00415c296b123bf85bddffa21feecb58c300414921f31042485b5b0d630c01052485d9579621f310458834dc3e6e1fb70b3b93d3c2dae0945065b85f34be1e5046c158c5afc2f9a080ede58f84c4149217650449b62c43d8a0825061287a7c12be175f0f7b825153a620cd905cc8c26c103dd8b1840082fb51262d0b10b4a87a54132a0a9f6718742c610020c010bb292efdae621fe504a282bdc2dee0a0f23bf98a7c1812558737019896cae35d731f398a5cc68bb60a0ef398c200418028d31314f830243c8209416698b3a0417029d31056c833657a6216730695837ad3fa21f6b05b982a6d9da1bd3185b5b74c6ae629fd0ce98c312c2ce6089b6a98734c6967616f6c698c2bdc2f9a161eda98c7fbd2a61d5319cf99a81b2a631fcf60c08e7cc11360a9b0b3982dcc18960deb0fb582b64b2ae0cd8c498c2fb4163a080f25df85f342d7de131e098bff44163dc131840082fb51c6216950f4a82654153e1e9f6718c78fc96ed8e318600966ec3f1208490ff885fc4111a1e4121a7879c41b824af5040f85d94977ed0c12f54b40c43d6609b306f282aec1376179b0f2d82f6c15f61f07067d87c7d28620cf90b5290c04192a52e50fe8650c63fde1f1306c98226c2d36de910b3985dcc11720d6f0fe787d2c2e960d193bd06c0c619f21f38e818c224cf67a0b52f018fff443e3da0318bf68238c137a0d4cffe8c7fc4c53dbfd1acdd96b3bbfa31f7d474867f4610020bed0550821642e6a09dd054e6df46f2fe560f387b65f463c1a176505bc82924136aadd10bff831cc1a260b670bb387d9c19ce179b042d8296c1ab60abb05e38321c3c4e0cbb0fc49aaa567821ec9307c6b7462eca0db3047e83514ef0e720f61e09705bcba37b3d228e9d96cb1b585d1867ebeb43f3a30d457b406e74681a299d0ece8c7a9c13f999d185f6963dc3e25a9d18f89833f411b20c4b0b25859cc16e6089b0bf58e7ccda0d81d185f687c4c3d860def379d822bbdda37ff538086bb4619faf2d0e768ce7cc85e58ed1bbc39c83c139ae6d0eb68c5bac2f860ddcf368c5d941a8ad680e368d581c3dcd86d1841382db3f5a31e5705ab9921bb5a3080105f685a543d2a0a9f041f9e35be5a31f5125dfbb14414c21765606887f9411ca0d4528c88327c1b9e09770eff8237cb3761f9b062d8596c10b60a5b0f2d85b1c3d761ee7066385834ae626e0328c7837ac2ce648fd05c687fc4ae360cd5044693f1b81a3176557a88237ceee60db30bb9823adae81af518bb285fb4112693510f2e8200c18060a030bdb8303c3bfe59bb06d9b6d4618b60a5b0f06b3a0548a21f2f067c9171d39020a6ec9a8c2004189217654328824c4166209d70b80825dc15ae0db304e6966ec156e0b9b062d9f7042f360a5b060685f441ba216d1057d823eca31e0deb0bf5859cc16e61f8b05b58226c2c960cd9056c824648b92b651045c9d36c1bb21719440085f5cb11e0c36db28c2fb43fae41c90ba998f6c3fda0a58c328c2fb578a239f3044d8326c1536167304b982dcc18960d2b0425835cc3ed60cd9056c885dc2c1aa980de28c5835b8a3477f4e28d5cc56b01ec518bb2b114413ae098f06e7836cc139a0bcd06a2a3a0348a366ff6188711462ecaa7914828bc1442f6e1e5f0eff836cc139a0bcd47407c1462ecabdc106d995f8320a3a0510b06a014340a31dff6028c2f343d7d80518bb2af7041b6609770f078237ce90e39f323bf823e419f26c0104b7887cc155da791840085d9417da0c450bf287f942dca0d4528c8825dc3bfe08df3a43823e419f2160d23bf95cc4dc06096f05578ca84446e9e81360087e0c1bd60beb0b39825cc3d561eeb0b0d8226c15160a1b04cd87c0d4322571b0b9a82b342caa0a5505c082a742f320a5125c8686462daa1ed52c278ff642e223534ef48c226c1536167305b9971fc2d5d8e9184169e2bbed231ebb0f1387b9cba1d96918bb285fb4112608c304e18370c178616530bab829dc159e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb510f789fb3c3c820dc10fe8601a6149208930be49874c15760dbb0bcd8356c3e0e09e7064a8259416a6eed106519516b8f530cfd056692efbf7531ff123706eea614166507566066ea61116b201047987a6c73e58ba985b587dac2ce60b7306f582a6c73e6518ee1d4c226c1536167305b9837ac3ed626c72c7f6b6a6171af0c8e6d4c200417da1fff06f482fa42fd21fe90f0b8345c1bae1e8f05c78593c129e0b4f0ba78333c159e09cf0639833f42eca27d14f5487f9473e6089b0b398312ce4ad9ea984f485d94ae2e96a9282785b942c1a44c13a0065aa62c1afca9392b8312c2c96167305b985fac3e86caa90570aa74395530b77059687e3ca2ae0b03056693304189e0b0f4f648323bf953176504a28291416ee0c8f0f8782cb43f1ea4a9062782b34a2ad94a986869b83c8b95a4a98ff882b8d1052bfc90b32966ecb1a65d9af454c231c3d8e1f677fe8622a61002176505f682f8c1b661f7d579482fa42fd2168f05a78333c2eca44dd49646bca71e5278dd25df63ca76e526d5d25df6dca7bfa2d3294594baca414ae4bbf04e682f342c1a176505bcaf8a3d653a32925df82f35fb818b298fff8217d46520c5ee994c7ffc3d6e09b75194c27a5fa52ae2905cf7f4a64fa2ad290b0b82b5c2deea128d694f54a5f2521e31060b834dd4a51d5298bf08285c3d2ea5298b069113c179a8ed0fc94fe8a51c52e129649485cdc2d3ea128e494fc4a4131ed128f894e84a413aed129a22783335bc51e1298b06beb4342534bbf04e682f342c1abe29fce885d93bc53822925dfbe0a5b991ae2985e69113b9c53f8297968638a62fda095d06ae85d5c14ee0b5f0b06a70a554529690fd14c3035f992f229053b82d7d5ba1aa29853085d941a8adc50f914e08a5f85208ed25df82f342dbe084f7c14608a780a2444efe14fb0a42d3ee2c94e14c3334889dec298bb2b50a42e6e4bbf04e682f35f3a1d429f164833342eca76ff045b83514e01df8299600b1b457701d829841690b5b305374cf0ba87a0a707924bbed414c2b8c3fe2bfc8c414c5fb415c61ff15fe4966ec3f12e5d1059d9bea41b7a5acadfe4c5fb417361f9b2dd485e6c10b6169d059d82d9c120ea3710bc482414e099c7c99950883c42eca1f133a3fa2b243e8617431b208360dc79221410569bb8044cf1e3c98f898364c99fe5e7cc1e4c7834ab0e7787436487ffcefda0b8d28c7837ac17d6167304b98586c19e6099b7ce49ea5d6b01f9c98bb285b94784e08010fff830b418aa7a972b8d9d79c2daa91c98f6a8240c842e096305c09811419320b11696467b2615c61ff10632a5b24b37658d32c9c984e4893596c98fcd96ea410b609071c0761b2617da1f1305359f03c2cd59ac9860085e14170a17a10f2c62b261456487f0f156cb26141a7a76e964c5ec4138192c986a29d503c5931f7d25df9e374dabadcc8fe64feb443efa08d6ee64c7df4977e082d79686b32612120cfd7d6892efc105ae08104bb857fc17fec4c9bbc395cc468e2a8c8dc64c2fb4153a75e718ff87dab519351914e98b64256b01f0c98400831242eca0be347c4826043c6208c90664824dc176e0c7705bc833f4977ec74905138789c2f360a5b0fa382b1d4691c749c824acd2415ce1ee704f385e6c14b60d5b059d8316c1b76ef88d9a4f752414b608c70f63a8d263ecec349845b85f3415aeffd10b1b775263d761fbb0be385f9ccdd60a49044982b5c116e0d0d062a95cc55892b149066a897fc14c258d30be49e74c12da0b932e8d858db62930a490449b492417361f9b0b2d85e6c10b61e5b05b385e1c2d8e0cc72c6d822359492096d0f3687db42f920b5329209634cd09a0dd151b882aa4e1b609890fa672926169aa03106f8ab6c4b4d5d24985249853cb3760b3b2c6985e6c2f921f470563825b41be2533cd624c5d942fda54010be8823e43e061fd70fc18350c1bd61673044d8e7cd7b820a45061b858dc15c6612b2c5587e242d3a6fa8c824c2c9c3e4e08a70bcd8296c1ab60b3b0f5d8256ddf1308b70be69853c15ad8f89cad88296c3d761fbb047d87bec190e17c70f1387b9c2fce0817648482d9c19ce179b06ad82e6c3c761e0705c387d1c158e0b27065d833f5f5a2b5890f6287a7c12be175f26e3879e5bbe1b5898bb282de57a12f989054f92efcc29ecd30fcc4c200417dac9890b4a87a54132a81b0e4c4d2efd6312614f41586c6272312614f4b98646274312e189a3bf9b00343130a490bf68224d551270db06869853d35120b530ba98328c13a60aa30bae85bb4127a096d0be487f24a2aaffb12b98beec33513089305c9a4a2355130d0d454472a26127a9870c544c224da9120b530bb1a4a263cda16ed30a7829242fda79d3044687b244136174d56d8820d42f7a0a090b3282acba91317650ba99853dfe121fe504728251415ee573128c79b80ccb0a0ae306f595c6c2ce60cd50b6a8586c111a0963580083533fe13ce8104008292417dadb090be492a842c069d31066c82b659202fb09054e8d535ba620b80fd84c2dac81621f6aed84c224c12da16ed0be982f4d3a620cd9056c82e64123283095a9882b8c5ed18309867c9271ca07dbd098600829242eca1f310458834dc3e6e1fb70b3b93d3c2dae0ae15284c25159d028509ce9895cc51a02d909866c82b6473e6a909e480a61c392130a490bb2a1745d4120bc9069b87cdc3f6e167704e482de419fa0d0d3bc395cc4d802b609068982b8c3c6db6098bb29e74c2ea60aa3065b828dc18aa0a453c6bad6042daaac70f504c31242eca17ed0f898224da7e21ec504e282f14153e165f06af82de419fa0d9f25df85f342dee0d0d062abcfc42f86bff16c0482d4c2ec60b130beeaf6c507621feeec04c29242eca089306e98274c154616ed05b7825b4148a6f3b27d185f24105e0ab124d26ffc617da17ed05309b0048a3ae5d1053987dcce1b617dd0b39823cd7b620aeb0675824f42d7a0a9d45b88240c1bba0aa3044c82dbbe7e30d13057187fbba7e317654cf887a7c12be175f26e382de419fa) (ReplayFast.packedGroup 6 0xa1704f48251419faff5925df7e8e748720d576d1cc20042eca1fff04a2833f4839e6e0323bf95cc4a31e6c0106f582fac2ce609730b0d833cc1336943905c695c6c185a16d55c64878d523919439862b82b343f2da43985f687c4dffb21dfd0ffe87edc103a1e1d174b827a41bd60beb63ac859cc12e60cf913d78232c8f9e172effecc5d94128a0a4504f4ab6a419fa78af48009561d37526c0163ecb9f662d6e0acd065b71f678eb217d1047ca2ea58752518f355b837ac17d6167304b98352c15961eeb0b0d82a2c1436099b52ec823dd8bd21f832fdf82b558f5225ff052a859551cb23fd9052894e434bb30bed57ac9eeb4d75aa5190fc18c20414b61ebb3f3b832ec1ab60ce70689a8dc417461f5d054e9d79c95e5fed98fab827a5edb1ded985f6a5b643e3a1f5704f49527dedb3ada9053fb1ea4137d96d9840085d9417da82d90b4a87a54132a0b97059b87cdc107e0d010440827a4f4ee16c504fb82b84f1ae09b33a6b60b6617da1f13786c877f42ffa0d5705db87edc13d20cfd4ce8837ac17d617eb0b39825cc16e60a7305558592cd8020ad96500bb565ba0227aef86cc33f53eb20a1725df827a5feb20ae133a4a17a3feb30ad70b62ab6a496999f59bbc39b005fe31af598b62a1c655b5208f93cd66dd662f360d5b059d8256cfceda759c454ba0a38eb30bed0f89b9ba417c6ed590f8e8227419860ac30b6187b0c2d260b57063b9355c3c1a0cfd2a5f9176c141eba1956d4996b3dab3080105f6aa56562b20a950b4a87a54132a0997059b85e3c153e083f0680822042eca0b7959646a5661bd2168f05c79355d9b51b15993e8b4566180217ed50f4bc9642f2a085506ce8217419fa4bbf1939837dc2c6ac658c72cc200417da0a550b2a82a7417020c59452c7196754b2ba5905718287b74b3d7990bcd82b1df7520a1ed52cc277d8f5216dec52cc260d8c31f259860085fb5be320c19050c858643c32091704eb87d3c3f020c4105ce8317527320c0d4bcc8293c19fa080105f68224c161a8ba93bc382b54ae626c010b9a829542caa0a9d05c08260c10b2c61905d182a3daf32179b0f0382b9c170aa19926c78369416a6170f0ba9829449a41d7998521ace632f33084f067e92efc2f9a17770b1aa9a6414860a8f70b487fc43f0a5377105d8781b67330aa705b397a132733437f052d858ec1a761f3b05038341c3eceec990484829242eca094568cc8e7cc11360a9b0b3982dcc18960d730fb58d1dcff7e170f05478319523320d85063487ea4eeedd199c14cb866323330c65178d78666141a8198d0ccc7d8c2cca0b84c0cce6a6414fa3477058982dac3ed60ceb0b3982dcc11e60a0b0f8587dcc41e2c698d34cc2b8c151dc699854782b8c149ea5e90f668213b3533bf19674085c3d3a62808145d4a28041a1e088f054787c9418ca3efec14cd1c2c3ee608f306758d1dc82fdec99852485ddd71320be10fc482124b5c2c16905b8959fc3c1258810fd49c9fb71330cfd154185835113280990530ac5a311330a490bb282914151e088f3e7f85f242ce26cfec04cf3a05fe33cde94e286fc679d02c7c8ef8cc58d42c1aa3e942e8a1c64116e9719056b85f35add19719867eb1ea57432ada9055b61c675bd29a190484bac655b52f6e8f58cc29242eca0cfd25dfa52a4ef0e573145d4a9464b37658d34b349e6b533d20a453dd69aeb461020a5b0f5d8321c2f8e17c905329e63c8ee5a519840082e6c2f360b676f0c878d42daab8c9056a87b543eba0903045f82e0546e28371064c85f0c73e64f49376e83773bc33080105f685cd414aa1655054e82e04127a0983042c96ea41746c619855eba5a4809e09eadd0cd0dfcac0e5acecd0cea865add1ea198686adf435433e3e9067e82e355b52437f052d8231c3d8e1f67044685d954a120bf7700c91dfdd03208012b989b80ca31e571b06f585fac2daa1ed55c64859cc16e60b810fc58592cddfde8198bb287f9473e6089b0b3982bdc1a56ca892b0d780666d42a0198bb2a67a43fca08e50b72a1b2544025587057b95c6c1bd60beb05719586c2ce609730589824f540620d4b056582dac2c36089b04cd8258c3f5a1f835c6497efc842e68bcf1f4cc03ddd01a3e9f0f4833f4977e602d56d490dfd3bd30a5b745482c7b5bd30cfd70c4737a673e6089b0b398312c1a5695e9866caa42415b1a5e9b2879fa3b8bd3f0c90bfb617a62eca0dcd786482add4a1199e9f6c08e7cc11360a9b0b3982dcc18964c7ee8f4c5d94128a8508f0f4c33f51261a1e984c785a7c9aae0d9f0b06b5ba42f9a69ad056685bdd2dd2f6e9bee0833f57fa1d6e9867e92efb2dd3f0c90bcf79ba756d20a6165b4b6ba4153e88a9046f76ba62eca8ce90b9f8273c11ae09770f9f857fc17fe0b794174830355992aed0c174d0dfc14b60c5b2cdd833f43c1a77872b98aa32319d308016a74836051151d4e985f6a93a43e3a88a8d274c2fb5f1d20b1d44547e3a7b2d2b0e95474a63a61002168144546a3a711d20cfd4874623a62eca17797bb46c3a6100209814454643a7115208010bb282fb42d2a1e9504ca8340411021e0d214b82de4105a63b6fbb4c2434ceee6fff3f5082dac3ed60ceb0b3982dcc11e60df30f8587dccc2fdab69c5b4b2da62f1ed668c5b4c200526d20d8144548273b26d317656cb4b35a43c7e173f06d987df416f2ad693a43827db5ad31e0d6c14735a711521765046b825dc2bfe0bff046f8583416f2aed10484833f58991d969854aa22a43e7de96984c182af42e8627690f757c5a71152cda8d8b4c213d6cd20a8f70b4c7fc415c644e8e0b4c2c34a1525d2924a88ecb414b61ff106f896b842c764a7f05b86d9a78f520a4eeb34e22a41b9d9669f6408296c18b61f3b0bbd8359c3ece08490fc4ac9a4171ae5d17864829f4b59db269e4348585598d2643904f882fc4157616bb2c0285e6c10b61f63436896b4b98d3b46930e987c954901b46985248224c16a21ef1063496014b5a6179b04fd82b9c88220b5306e9bbb4390d30c0124e9a01a43cca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b0f9d820edc68a8d4551a287fdc181a59bb523cb3603c68b08c5048f68d171a8a1ff70b06966ec3f120849523c9ae0548a20cf90697635162f9a0cbefaa2e7e15a30a0c4565fcafe1413d2790f0b1aa22a517f20ccd54a2858359009a945852485d941126d6450412830943ebe0cdf063982514148a1ef7040f85dbd6c8a59bb05cf82b343f3e0ae32fcc6d9175052f7b8eb22c5d9573720c735d22a5a44829ec38505b36e916149217650bf6b7c64128a0a45068aa911413a2c445235f8f34414b60cf7057b8231c3d8e1f6771f482234c53e434f05719586c1012719b0b4e9d22c2f91a445c222b1116141ae204c222d1afcd2ee0a5b0f9d8231c3d8e1f6758229d7dcd97e7bacd822c5fb419ee0af771f4ba864ac360ae306deb7c037f0b1fff0b2ba9d633f0b0c0d7d68ac614188acbf955fc827a4161a0d0d4454a2fe4199ac8056dc287d7dc409db85dcdc831cc2eca17ed0449b76142fa2ed5906e1826743f3ad79961c2c5e6c128a0b9b2cdd8583bbb0b176566c2825142c1ee204e6c2c24242fda08932ac3a1b24ef0efc795e7c8785411f20dc305e1826743f3ad7990bcd8227c1af61e074d646c61777f29c84e8c2f861597f2be84f0c2c20041902169704aba63a5c109be85e74285cdc133e163f5dfcb82139d0bf9055b4285edd7209b6858bf68224c3ffebbf94e428200c18060a0306a9823fc3bfe09e90639a4a1414c2a0810607b6d44b3759285c8428303c2d8a63e1067cac2143e5dbc858f5f82b3418fd9c85f702ae415e90a0de9048bbafe3e90b1fff704285a5c3d1e1e9f04cf8297c19be4bbf04f4831cc199ad0850b629093c19f20c2f5842c583548a1d0858f7ba421615c2a080f042c7ffd010a16577e026021613d2a705054a8365c171e0b3f0f9f92efc18e60ccd0b06a91442c5e0cf942dc69c162fda08936e828370c2eae0acf049f826743f3a17ff25df831cc199a96910530ab9e57a0a16c52cdd8e205af31bd05d0408583bba0be129040082fb58a0a16950f4a826541a0208810b9f831cc2c1af804e282c58d59b52ad80fc82c3334977db9058400831243ffe1e8104c08232413ae09370b9b826dc14ee4bbf04f483335478266eb5f02c2b5cb3767dc125a67b81610021fff0606beb450c0a1e8104eb824dc136e09e90586a20130c0bba0506f4bafe3740b1fff510287a3c3d3e099f052f87d7c977e0b0d068683335c40b6b0b7afc68817040a09e96e02608163ffefc0584a785f7d4eb1dc058586b36a410020bed66c082a542d2a1e9504ca824fc1a0208810b9f831cdf00b7a770b62827dc15c254d70581b6b43900b6b0b78bc6201610020c490bb28260412620d310b9b829dc12ee4bbf06399463d77520ccd7fac82fac15c21f0904b9a17a413ca0dcb6a9c82b142f865721061b6efe711527cdd0b069b3cbd7f3178f655c6afe6ef0ed678e5fcc58d5e2d18bf9a227a9d63e7f317e1050b87a5c1aae1f570bb282de42c1a7787445485d94d802c6797f8c85d942dcada38fafcc29242eca08937b7c8372410a60cdf0639827a4d802d1e90f7b85b14173e0acd062a87e7d5b52adb9212785e6c11f21f470563826bc111a99e90ff29561c103e1735066abeea3edf317655edcbdae418e655874364aebe468e209455ac06ebe613d2bcf936009755da2b22b1f05fbb8fa4159aada97b488296c118e1ec70fb3822354031bcf98b62b45643c2af4f93600a67a50102aab8fa7cc5d942fca08e50b72acde4d8020a454c7c966ecfb828ba9528c663e7cf820cf9047cabde4159a0c552b8d82004a31e75e70f6a82fac3eba090305c0825cd46e20c996b686bde63c5e161f047785ebc3e0622371840a880414b60deb05f58376c3fb61e270b39825cc13da0d4b05658232d5771b3798bb285fb55eb2a43956d4a88041bd617d10b3982dacd802a51905229eeb4d75a16a3184082a8c14b6275b0f5d87b9dd7829db9059d9bea5eb72179b06de8781cc2560844f8bcc30042fda1795042a8367410bad9697b5c831ccd8029fb906fb85b158cb1ae79a86b82e6c2f360b67525093c43acf317650fff826dd4eb2c6798ff28e7cc113616730625834ad8171ea7985248290c2e3e0ae30ff89aee43f121ec9045d983e43cb6d9d105897f1e6149208934c3c87cb4115a88a90bbf831cc2dda1e27052d9b0056b02a4798bb282514148a1ff705778c204123d98798bf68224c2c6a88a9310bb5ee5df72bdb90639bc96413860dc30629a5f442c1e34714fdccf09d1a01efb98faf8337c18e6ada97bdcc7e7c159a0b9eebdcc5d95b7720cdf06399093cd8021ef704a2a3403b773bdb94b48831cd8eb1abb98400a4ee414720d59058c89104a6ad93b98400858442e2208311348a60a3fb7308c50b8f6f6e619ae09775cdc676e6164eb75904536b6e61b8e0a270bd6837b3eb73730b05898339c1ab60cbb0424a74e43f1185b9e8ac82314143db9b98bff87cfc3bfe09e913e8bdae503720a61067e92efd78a2176504a2b38a4a32181b98bb2833f4977ebdc1062282514148a51913b4dbcb43ed7317650ff28e7cc11360a9b0b3982dcc18960d2b06b987dad357334770506b02e35573271f7b9c72ae6180217ed0fff83064143216190f0c82c5c17ae0d8f0f278353c119e1ecf0fc083104173a0c5d4a5c8333419fa444eca5cc33f42eca80b90606a22a41b9e0c7304f491dfcd802ff19062282515dab21777054785f45c2d2b6690427702e6d80295e8c05cf7ce5acd208c5054777ce7de720c736b347bce7acd20be35b9c879e5ee7309e976ac6dce62eca1635067eacce4128a17770f748aa0c977e8b39052dbda44149e0acd042762ce6140e0d07444c6cce613d29399067c823e41a1e170f0b068da84446e6c0128fb674e6180248e905246b4e618020a490f98822c49e9e16d6ea9cf64e43d2e168f054f827a4c4fef939cb74b1ea41b3dd939e6d4a17441002176505f6b7b64188a17e50ff285b95ec7216950f4a82654172e0b370f9b820fc3c7e0d010440827a4f4edf6398bb2bfb65f472) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc065b4d6bda4414b6e8a90ff777e96977e0ccd313fa87a35f4b17ed61d2b9e943cba15fd061f827fdb349e7a58bb2bee942f1e16cf74d27ee97d74a1f370fdb859ddb349eba58ffface943efe0cff0befb6693674b93a50faba3693274ba3a50461a3693474b27d14f5270e962eca1fff0bf08305c122e165704ab85d5d9b4b0b794f52636962eca1fff54d282e5c3e6e178f06ef85f7c187e093f05bcb3293b34b176505bcbb493d34b0b7944d26a6964fa2f1a544d2c7d3d9571f1a5e8d2857f5da49d1a5f0d287bfdda49e1a5e0d287eddda49c1a58fffafa943efeed24df52e7a9419faf3f8cf52e3a941bbe0d7f05bfbb4931d4b08016b528360597f1d6a585f6b72943e3a175f069f858d511520bff0639bf294141e1ee9059685b142c1af6d9067e92efccb5af691052dba2a43e3dfca5867e9176c977ddca58400b32942d021e5776927329617da1f13559282c743bfa0bfd0ffe82edc12be0a3f040e878757e4a080f0f74858d5115215ff063982cb42d8a160d067e92efcc05aada94ef4bda437e4b88a90aff831cc13d2160d067e82b841a864bbf06f582fac2fd60ccd0b39825cc16e608cb0b25b28053402d158d592e2c943d3eed24c592f7495da4a080105f682a542d2a1e9504ca8340411020cfd569277496100209817692c33f51249ad258bb2bd495e24a173efa92c2f8c18e6176504f4b249413ee09450570a721473e6089b0b39834ac2c1a1734e492c5b1565918925c892b8493e24b0d450bb2836cd77f19125868bbcfe3c24b1765701285acc1b661fe5060a8e7cc11360a9b0b3982dcc14160c4b0695835cc3ed6fa250f188305c1baed024fd12c58d59b524bbf0666a209413d2e2255112825dc11ae0cdf0bbfae6e3c44b0957481268897c252bc256e12829dded71bc258b9ba6ae3b84b08010624b409412620d31049b87add504a09090b6285835feb24b4d5f02bda45cf820a5b046387b1d8691a825856b8cadc3e1188258fff8595c136ed0258b06b02e3204b17b77b5c7809610021fff59e287a043c6209370b9b87adc136e17b7053b827a42eca1635445492efc12ee9c850666831cc188af2590f0a82514148a0ad70b1b830dd10524b4cd9e2c300414921fff58e28590411620cb106eb836dc10ee1e7704f4a22a4889e0d770666831cde38a16d7569c85b1416760cbb0bcd8356c3c0e0ce70f1b9c134df520ae373ec7c7162f9a0cb6d8e2c5fb411261fff4862829742cba095306a98255c2e9e1e9d0bce8294c11fe09e90b1aa22a4889e1dff0666831cdfb72176555628251415c2d1850606a3403558b0c0f4a62b46142eca0a43052285c7c13deb4c50bcd82e6c157659bb3f3bb9f0411761e5b0f53827f5a98a0b12da62f5e65a98b0ae35e4265316181a1ebf2ac39de1c159a0c55063f9b0044bfe0cd50b8fba9e415c609e16bcc85e6ce63990c585248224c3ffef5450f96822b414ae164f05ef825fc13d288a9222785dfc199a0c730b768289c3c4e09270bcd8296c3cb6) (ReplayFast.packedGroup 2 0x17650fffa29941bd20d1706eb85a3c129e174f0567b369314cb0c490bb287ffdb8ca1e3106648285c13ae09b70bdb829dd9b49dc658fffabe943d8a1e97069b8263c153e169f042f8317c2cbe1e5f06af82d7c2c6a88a9046f831cc19fa09e96fd285c54889e0ccd503292ced80ca16f6d032c3035f271))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 73, 77, 79, 90, 113, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h73, h77, h79, h90, h113, h145, h168, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b36 b38 b39 b45 b56 b72 b84 b96 b103 b106
