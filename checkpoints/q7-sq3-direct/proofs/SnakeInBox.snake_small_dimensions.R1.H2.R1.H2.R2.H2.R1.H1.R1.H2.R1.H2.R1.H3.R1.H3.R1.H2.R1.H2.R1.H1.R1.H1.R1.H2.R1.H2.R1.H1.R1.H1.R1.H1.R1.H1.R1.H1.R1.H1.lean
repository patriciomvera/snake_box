import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429028706310520840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 29139004465157) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964745)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61028197556295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232775720983) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123709890961617) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 136905775440087) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4325721)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2ac23ffcc4aa84d2075d03bbc1e8c07ac43d701ec70d0424f90ab08fff312522358129c0759077701e251e2e078ec3410fff3117a29d81d8c0764077f81e901f4e07d403ed03ed91f740fbf311d966047d742c58187662326d8601344b87607d842e201732560c3c9d173e04d0c267055870f221708c454875cc3a9093f71132256c1d9f864e0802893f42ac23ffcc41e8412025601d601e0c078a43c603c78c4228b1605cf02e7c1dd68689029b02868187782760f0a861eaef3618a02ac23ffcc4108fcf47eb03f6f0d0415611ffe61e73101231e8c3403fea0ab08fff30fe83fdc1f9d863e0ab0e1b630c8987b0c3e4e1f603cd618cb0c6215610ffc0a1ac25b055848e7985cd1fcc879c45cf611e85cf966040fe00fe6061ddbe4831101fa41ffd865217b48fff30d41876117f605fe031101dc40fd20ffe03fe38632e12587591eaf862a0ab0e1d247a701ecb0c3d87391e0c078c078f619487ff987081fee0ffa07e703f3cc30c079970c603ffcb6fa88861fbf040170dc210441d9e0ee72de1386e50c3c60960ed5619f1d6d055870daa1fb30d04156117b4e1aa45ff031e80ffc0a1a3090218781fcce096c35311cfc2e7619f0f39055847ff811100eb0075c076da3b7c1dcc0a1ac2e7055847ff986191d9e0f0607a701f941f9c87e903f60286b09fd863c2ac41dc418776f0a0ab087e1c31b0c3b050d6120850d616982ac2286b094c15610ff20a1ac2f10a1ac2fb11cf07ff985f4c2fc6125431101dc00f1985f20ff385e21ebd6a4e1f7607ea03ff184b47fbc3ffc1db4078807f7a3fd8c2d2876c078783d580fca07e603fc01fe8c240861ec0c7040070b2210301eb607b0c24b05ec465f3850d0bec0c7b031f01dc81e3607e007ed18560b3021fca0ab08b1603448b1f8b6f084310e7b030ec196c86e64374a346c1a4e0d1a06a383518c28c08861e6f5a5903fb22d5ee1dc1001c27e840a076f612582f6384a117d40f1607dd81fa8c25a079a4268166040fe08b9f2dbc2de791bce86f403a80402600ad66040fe0e123308f0558830f6120820038491102e0c3bc2410c3bc2430b9e2d06db78b08f8558b08de118829ae11d8344e06e82ac21a27064424fd12b60ebab7d336f502ac23ffcc21488d603c103c3c0f128f172cc081e11c12c60f1429a0eea849fa3ffcc2008957025601e291e3404d12cc0970943c2c32fdc1fa8cdac1e50fff307921db01eac07e607f7a3fd8b3020fde703836e03037473d81ffe60e5306d21dd80f4c07ac43d7166041e9ee096032c181b83c8410011ffe0408076703b6d1dbe06582cc0981b8b39ce0960eb560d843c160c887ff9834dc18ee0c842e6078987ff983211dfc0789478b81e38b30260c76dbc22218b70a3baa0cb183160cb059cb07ff982a50adc0f0603ea81f941f9c87e903f601344c1588b1605ab182b50b840b8e1b73a1e55b09e22432b9d8f1006dbc8569974d0b4e6dbb07e245ab8b152a40d6604c1428fff078383f3d1fac0fc670375c36b04ea1e200ff2606ec0e10fff304a21e291e34078545ab81732e1742e7c110d6de21ffe608f03f883f7dc0dd5de21ffe60886b83181e91e6c87fc45cfdc24b041382111fd685cab849606e299c607887ff81ff01ff60fb703fa381b80f328b97b4bb607566a41708db6f088860f390fff07fd83edc0f3285ceb4bb0ff62e1c8fde82ac23ffc123c05363030a1db01eac07e607f7a1fe01fec0fde42e65b0482f623ffcc0b28beb076f03eec0ffc5a491fef040042f623ffcc08e89a604d3813501e8e07a603d621ec41e9e8c3b02688802416ae532c6e1ddb3b87ff971841ff60edb07db83f3c1fbe8400449fa15611ffe0c3b2b8314d54b84487f466a396df508625d92092a9780010fc4005437821bc91bce8dea437b21bc41bcc06f406f5837b81bf40e17038e01c800e48073003810387c0e240e3e039c81c241cbc0750071b83a188be45d722fc501f41bfc007ca6fb6236b91b5e86d8468d834780d200d3a069f81ab80d820dc60373034f81bae04ee4810b7fc4158cdff50493a213c090884bc04af211f2c5741001127c8836025908eb8200224f90ab085ec465f22a680ab25e152efd8249d106c08eb4250149810cc0067c2dfb8cb6849f21561144e05122fd522a680ab25fbd2e6a2346c1a340695034f01ac80d700d7f06db81ba8969ea8922f0a835791abe86b04278034780d20069206bb836180d4406e82e513723412ff4a021ffe0dae46d7a346c1a3c0d3f035701b981a7c04ee4810b49b409c25dfb03e030c71124e864e05178cb682ac23ffcbf328dae468d81ab80d8206e6027724085a4da0ac64270814580f80c31c43270cb682ac373511a360d1a035901ae0969ea89206afa1a401b0c0ac642a08150813bf73020800893e42ac228fc91fc5a22051317e0583ad6e9a127c855847ff81f29bed88dae436d349f41a360d27069f8355c0d5c0d262f90213b92042bb7102a7014889a8826fa127c893f42ac232f9197e8fff043f01104800a86f043792379d1bd486f64378837980de80deb06f7037e81c2e0710038e01c800e480e56039801cd81d4c0702070f81c481c7c07390384839780ea00e370743117c8bae45e002f7ca28fc91fc5a222d1782898be408a9a02a702a7815365d0c0254233390f80892744af811c40cdc047004af3699019b688bb07b7a2a3c15b6851c43400136476f6902144fb17354234424f90ab08bda465fa3ffc158c85412f8301f01bdfe0adb6e860249d08e004b21a9c028ed09508cdb6d2c03268097806810300a24680b0a17060ab084e225c5013b937ee86ae42a32936849fa32fd0aac0555066db2e104af424fd197e8fff03e8377dcbcce5e6a2f71a2b1c0acc0aa702aa0257919b6847c05dd81930147c9b2344bbad4e813ee13820ab085ec45ed232f9bd7c04ee46af2357d0d60dcd5068f01a400d240dc706c301b800dd00ac66ed7a11f8bd860601430102fb9bd8a0cce4338019c8196c860e0c730cbe43304b4885ed21614195c0a5b430a5a7e82ac217b1197c84e12f422346c1a34069e06ad01b90bd4e10216f4b82b190d848d8646c3a34780d20069206e38373c0dc375fe17b48d5e46afa1ac11a3c069003490371c1b0c06e00374176bdbaf0847e03010fedc52dc1001127c85ec465fa4085967c5da7423f0213c14b68484440d2273d0cac097e04dd8307c19b6866e6727055842f622f69197c8d3a035701b041b7c0dc6037304085158cdd784301069840c0c06040300a32d90c728cae067b0296d199c847e02a31c1382ac22a680ab379560bd88cbe4375237591a360d1e0357036f81b8c06e60372813b92042dd7845ed818185142dd79196d093e42f622f69197cde152f1921384bc6e8d1b069d01ab81b7c0dc603730376c2042dd784301069840c0c06040300a32d9195c067c052da333908fc0ce75fef0927868d01a780b545df22efd89278200217b1197c84ee43572357d0d60dcd5068d81a400d240d1a034f035fc1b6e0d86037001ba0bbe410de0493a154909088428067d819f0184c063949660cb6849f224fd0ab08bda465f232fd13fc0550054f833390950866e04af8336d12bc8656048b8179014b6da5a461789d787ff8287c143c0f6f6d3e87c08200224f9097c084f090906a2434901ac009dcdda02043040042f623ffc08e05de50277240858e14083603e02206909cc5dbd17dd0fff0357235791abe86b0468d834780d200692035901ad81b8e06e00374176e0bb9eda7d07b7a277c931c88a6022a8468849fa2f69197e8fff03e0376f496c08c1b0300a2bdc19340b6e59ac0177012bc8cdb425e019ea934c24fd17b486020300a13a6ed9424fd17b484e12ebc218080c028cae052da245ee8e424f9127e855845633769d0d60869203515da2849f224fd09dc90216ed00249d08e1747e0bd88cbe469fa1a810d428d46468d834780d200d2703720371c0dc006e9baff05ec465f2351d0d4886a54e17aee0c1a360d1e034801ab81b7c0dc6037301b941a3e06d8027732d3cbaf08bdb030301810196c8639467b0ca782f6232f917dc8611060f9693865b43ffc0ad2056405671758924aa8d474352aee0c1a36069003e821ab81a3e06d805375a5e820021561ba688dae46d7a1b610db286da468d834780d2006920693834fc1aae06ae06bb01b040dcc06e503528375c0d740d26027724085ba7ad27e026e02069109e04e60493a1454145e0ac654fe4b3c820023ffc0f948a6e03e8349f476e25d0c25a809be87ff973ac0f948a6e03e8369a891fc5a222d1797430124e84702e9221698b9aa4bde8f5f093e449fa1561ba360ac64259012a1097858ae12bd093e449fa15611ffe0a9b02a701f010950895f023882579b4c808bb07b7a2298234424f9127e8558465f232fd1ffe047e047f812a112be095e42ca015e40b545cf6056322a7815360cce43e0219b811775b460ab08cbe465fa3ffc0a88054607b7a3339114c067a10098b368513814e9147e5cd4468d834681a8e06b2035c01ba8969ea89206af2357d1a3c069006bb81bb81b0c5cc04278349204efc1699e7a417b11a7e06ae036081b98969e84ee4810a1a3913740d1e05f7234f80c2204e6065b228bc0a2c0927486f04848200224f90ab08d1a034a81a781a8e0d7f06db81ba81bbc4b4f46af2357d0d608d1e034801a481aee0d86035101ba0b8fc85592e51225fc095084720493a10942425727db91ada4c51df0400449f215610bd88cbe4493a239c08e4081a425421544199cdb0a432292d1413740cb65fe4842a8200217b1197c849014478e7e00a34851842422154917dcc5ff25a2810a019f6309a0800893e449fa1561197c8cbf47ff82b190a840a87054303dbd199c84a8433d012f019b6895e45dd8114412ee84700493a23f8103484dc051b218c80cb2ccb217b48cbf461d97158b84485c22e11a2ff818fe06412df38fe6876383b381dcc07696862a169809a25c3b076b21710b88e8ad602e616de1b4d16936b88a05ccb6f104312002a69101bce8ebf437a028780ea0100902e65a1d82e51498adbc41db01e1e07dab8630768078383f6cb5808b9f0f2d0fff03c416dfc7f7c1005127e8fff02090255c0958078a478f94d5c3c2c2d5e15954946a4556b02d8243ffc861c464e2df316fd81ff60fcf2d2ab6604ae0c5355244111278526247a526a38dbb00f8087d06dbc22a98800a86f2437b237981bdc0e3e07431700424aa5be82538229b83e5417b11a8e9c2f468d91eac1b8c06e6032e232dd451406060c910bda465fb6fb517fc0c7f0320966041fcc85ccb7cf5be4458b01730b5816bfa0ee36f0a8beb2d3e85dd6de20db4903e8ecb05586ded83f180fe20fde03d401da414345bd4b5fd45ef42ac2286c0b5050c5021e1262e919c1708b7a087dc2bbc8fae88e796f0c0f0807f003b496f150ab085c81622a1a240a6d5c1a0ab08689b13508be8d4d0401449fa3ffc082004110222011200892095a03ac81d900edc8770077381dd0b75c85c22dd7a2c5abbcc17303b54156114345b9642d302d380ed4db594218dba4ad672fe8ea65415610d12053502688221886220eb66b8303b5db06a8a1f050f03af9b5a21d82b302076a6dbc216a4086204d12188815610d120535044303ad9ae0c5a23076ba1d81143d60d616ae04d1293112b050b881e1a173d6c120f308b9fb6090fff03fe03fec1fde5b651fbf0558465fa3ffcb6ca8c7a033603b980ee8078e078f81ec41f7e07ec03ff03fedb6ce8a1bb37b0b570268d01987ff816a8b6be8764077f953087db43ffcb6b28ee7078f01f80b59e3fea1ffe5b5443b801e30a9843fde0ab086892d9b8473c0802893f47ff96d1108900449022501db9119e8dfa46fdb51cc37f43ffcb6745b3e03c481e280f596c72127ed4c244abd34282e207a987ff81d60a9843b6e08008fff050b02b5cb65484090205011101db68558432c014d4187750e2127e8fff2d92a255c85641e2a1ffe5b102d8fa3ae81e8e4ace0f590fff2d8d01db81f6e0fceb60f0401449fb5309089004490225023391bf68de60398d34087ff81d641dfc4b4c0f130fff05ab8fb6865f235dc1bad350a0ab09cf60344d707ad7f23f79b60005a9a96f05a92a35daa3ad7da3ebd0cb166d26dea0b5602ac36b0da8680534026896b4108620c3b2560b6b549732a2432cf6215a020128e9e43a8a1d490de20deb06f7037e81c2e0715038a03858b53007be4279169988e220c672d3e818e51edc862960090a1f050f03db90f7cda66b4fb0c3bb44904d196990400449f21561b44447a160eb035790d608d1e0349035dea55c1344b53e0c3bb135040145ed23ffc0ae20572057381f580fcc0fcf440f03f19b55c07964268016a4b308888602b61aee848f0ee6809a2469f437a01c000e580e6f03a31241d1a2f0ba2127e8cbf42e801746a36c2d5c9698c00546f3a1bd00ea01009b49b093f45ab02ebcae20420721990fff075d83d691ebe0f6602ac36a091876053502ac21a24b30207a845cf817280f22d7060f550b56032c16604a9701ea20af216428a0a9b0b2a4311c440d5c8d5e4d870319c1a360d1e031ca1ac81b5c06b5062b0315cae52c6190935202f8352aee65dc1c1bd01bcf00160ab08562b45505584e11a6f200ab2054e054f1be1a5a787ca82d502c58110d5c1e122f4a0624ab66f2197e8674067fda5387ff966047efc32fd18dc068c466da670c757cb78431cd070dc32c1561150e064551d1055842f6232f9188c0c4703f5017b80be206892cc0830ec0c7287f065b0036f90dc085a929d52346c0d2005c205cf834681a8e06a120e5079a869fa1a891a360692068d420082ac2157824aa84ca1dd186da0dbb52e9e560d2f7ab90c1b051b0c8d1b03480346a3dad66cd086259b72d0aa3e9c0fa859812cdd0fae8200215610d125a0c420601e98b3020f4f42d4d34182f6368190bec0fda2cc0966e83f9417b1b4008bea03f516604b3741fc20ab0d9c82cc41672cb39c59f343f122d58804e0a1a1e2001e55169d5caab3020c3b02ac32b05aef0853625cca2ebc0ab08a1a05ab0890c17ae8e7a43788383c1c3c0401449fb0da88b40082744af30db010ae0bc62c1ab4cf9a50a08a602aa81f391edc87be5dc19521824ab2e2a0800840a2cc0876982002205cb3021e1208028bda6cdd215c40ae405a92a34322650c3206f403960590861dd48482e2107b0497c2d5c800a94de91330f4e2cc081ea116af52e217b4d9a447a7017e80bf8598103d4231b816ae3157437a01cb00e8c062002bc8b26820036679081807a62cc092b3c7a7c1561b30c59882cc7a3e9c0fd00fd703f121a2418740a1a2cc88e63c3cac2e388ced5cae0ab086892cc081da4239e1cf6061dd98282b7166047e342c58a49f2d321f8cbb9a8fa74d4190cf0b160200215610bd88fff0344830e8b2b684d204d30269c09a804d5075b83ae80eec0eef07a303d1c0f4c0f5603d623d6c0f5c07b003d8813440ab0d96003c8214d8171c0b4e7fdd091e08e782d380ab0d738a667055842f6232f91ffe5935463d031ec0c7c0664033281dc81dce0f1b078f01ec80fc00fda03fd03ff81ff4d93a079ba1340b27a46a642e10db89ae7651d6050d51e182ac2286c0b515cda0ab0853605c71104009a32b061ffe591d431103b780ee00f1603c603d781f7607ea03fc01ff81feed9262c4d879a82ac21340117c46a642e10db81ae7651d6050d51e3849fa3ffcb136589e2c5096291b22884ac2c4d078a849fa32fd1ffe58ee42e8017440ed80eda07ab81f981fde84d0045f11a990b840b8702e283f9d0ab08b5602f4239e90e7c8e7e437881bd01bd606f00382837f8788036de6153029780a700f7f43e4a285e607c15611ffe589a03fe03fec1db6076e07ad03edc1f9e58a523532267c0b840b8702e281fd1143405352c6c16355169d5c2a1ffe0538260787ca85a716311788086f046f3a1bc40de80e07070b81c24127e8fff260781f2908f4093a6c573132989e0ff209faa8e07438221bc41bcc0e0f070f01c301cdc5801049fa3ffc0f809d97660781f2908f458ae04af21556c56c2ee8ac6c24381176098e4233217900b2c0b2e1cd35277ac4c055887ff81e650f31626a1ffe07da2c4d0fb687ff83c3cb1341e26117d4976aef084d1b12f0a1ba4dd588c43b281e000f4a07d603f081e5117360558450d02d3a9164473cb0cc075a077501e701d6c0f27079b01e441dd607962bc012b055a888b4e049fa2d58804e0baf245f942d139ec1c7125e7015a00ad81009486623c991d3c875245e301bc41bdc0dfa070b83858ae21081a0802893f6c23960a511ac046e046f01d601dfe0f1a078f95e00aef28b8702e283c3916ac0558429a9613c1274853826078efa865fa381d0e0a905e437881bd00bc40e9e5af30401449fa11100890044903ac81d900ee2077405a715e00aef28b87076bb60dd16ad0c46b0680b562c18046882ac2287c1d7c8535a04b0cbf46fd237f90de20deb074f039fa3d242d58af4258182c11a1e080fa9605eb04087a407dd581dac0ba3bb81e2e578142d411a990b84573ba3af0b4ea18b040145ed35f3d0ae205720573818001fac526e2353217080b8a516a45a71601514bc053826078f8f82ac214d4affe0f7b4862071c65e7424fd143c57d86bf6240251d3c8e9f43a921bc41bcc0dee070381cd80e720e16285c824e90b68890e34b9093f5c32b40940de807b64382838d81c760e6f260783e3d08f40a8f049d216d1121c05d904af349d467386b2eaefe1034437a01c14a16a8e1646f701d482012b436169c577942e102e1c0802855845ed35e88a45884d604d7026bc1ebe07aa429a942d10acc056802b60402530060e9e474fa1d490de20de606f70381c0e2a0718070b14194a16a87a0421892f7877520c77431e231780c520a0f04fd03cf997be3cee15ad42d217b48cbf45ff02ffc0c820ee603c703efc17ec0b4e05cd95e09a1a645ef421f0f101170e06f043792379d1fdc86f106f301bd00e6c0729039c81c24175e2d9b42c4d0b9a9285019a9162170abbcc39e90e7c86f1037a0383c0e0b42d6117d17be0f080769079721fc40f0a07a807e303f981f5e076a07d7013400ab08a1a02ac35d850ad805352b9ca17089794bc404232c2feaba295d4d15ac1009474f21d410ea486f1037a037b81c0e0de7070b0f1024dfd5d40ae7285c28d1d0a5e0537814e00f9c87c86ba48b6920f3417089a8284311e7a47a182d315ce50b84573b2b9ea29789850c2fe7881398f5f0a48998804b45ae56553522560c17080b8b48a6ae5c065a43732373d39e08d1b0348010e28f241708171c522c1e6f531a1ed70b8e80170558465f22b190aa00cce462b818e537f642622180125502ac232f98ea05486031e231dd20a206312b89a41500ce44b602cc30cbe4667323e1ae041005127e88ba045d8209dada0257a1ffe0a1f28128f6f832c5705aaea55f4aae5959f116de565b061d8100517b48fff2b41a15b00aca56ce26a52319c143e0f6f6b7801e6569e8093b66f1cdfd849fa32fd8e222931431ca15e40c520c56258315a580b2285862b5021bc10de48de74378837980de80730070f81c241cbc075002ca02cd90b3288c602290177012bcb15019b70bba047bb59087ff9352918ce09fe050f83dbdad8c0579ad8b34f49ba305ec45ed232fd1ffe0c6e03ccaa4c58e220639431483158960c0bee460d95a580b228b2669d82161816f405be05bd81824ad4086f043792379d0de20de6037a01cd80e940eae03a802d9d0c6c05dc400f0401659da209d0e808742422801bc40de80730072f113d849fa32fd1cac8e574378837981c1e0e5b074f01cc40b280b3642cca114008a405dc21bea25790bc8336e1ffe45472b3f01e656279552a0af2567aaa030fff2b2387f4865f232fd1ffe06f046f3a1bd90de206f406f7037e81cac0730072f0a6a81d0c315603e02729c0b280f6f63888319c0b32863942ee0315c19b6867a06672375da9986c2e1ffe098f22f92267c1c1e8709438521e650de206f406f5839580e600de703a10397c803e86192afa137a83fa415611ffe0c3b2afca2b5c0aca561d42af157500f32d63b6703d5ff820023ffc143c0a1f270381f011ede9b6220bcaeef11b7c8dbf4370215e41a360d1e034801ae01aee069606af958180f9484da04ed21388108e2892043da105828c43ffcabe807996701015e4143c0a1f03e023dbd36c410c024950eef11b7c8dbf468d834780d7006ea06bb81bb8a49007ca423d012790e0cbab546f5832681cb54ec21ffe4150606a124900f80850e1edf55e944c783ffcabe8099f0f3305c4244812208893c065c465bb0009193e065103572346d23043ffcabbc55db03cca17109104449e14988dbb0125c848287e50fff2aea01e65abaa8e074382a1bc40de806f0a9a54e541277125542e20351d1a3606e6032e232dd193e06514471056902b502b580ac80ace08e79554d0de086f246f3a37a90dec86f106f301bd01bd60dee06fd01c700e400e56039801cd80e52074a0384839780ea00e37039a83a181876093e449fa156117b48fff2ac681f2914dc053803e8228980f32bb83092a815e4a7608b264304818280a3c847c04af212f00950a9aa18ab01f011ede8a9b2a43431b849fa2f69144e557d05ad015e43940059169d822c990c120b6745dd0257908d2845c0b150b6f049fa1561197c8cbf47ff831b816b605790e53872800b22858602ca02cd90b3288960229022980bb829aa0234a25791ede8cdb43e0218d8098a0542026d019e818ce2f0b4ca6a195818ae07d0429d2333995b0091e05c7a3e387ff954500f328a6f029c01f410f948c3b2aa4a15e6a80c3ffc0fe88ca622a3953490de8072c039a039bc0e84401f45ad01005127e8bda465fa3ffc0af21ca702c8b4ec10c04060905b3aeadd177405dc024c811e419b6cd4f42170217c08d28dfa46fda1bc41bcc0e0f072d81cc412bc85940e6022cd90d0808a6218c03dbd0f8084da02710319e6aec3ffc123c0c3b02bc953bc0fa08a6e03e53541124aa8d476a808346c0fe886e602e236c487ff953f00fe8d4d2437a01cb00e8454fa0b2305c4244836c48200a1618104e84501b27237e91bf686f106f30396c0e6337aa08028bda47ff828fc770612552a6a014e9a9a486f4071b038ec0e580a26059321645a760860903050147908e008fa0413a16180fe8890602e2489c8390a1bd00dfc07090200a24fd08d2c16c6c9d0690068fb6ec8473811c8103484a842720153838968514158d54bf2a4f21f56a5bc3d1c1eac54b8468b95265a4a4856a969b549a0ab1093f6a4f212b8a9648d17a94354a14268900d16dec874043788395a0c441a88124e8481047f82069095084dc054302b190a4014620ab08689061dd44caa46813440ab0d4990344d48b849fa32fd91a285d005eba39e90e7c86f1037a01bc00e80072c85f90d0e068b830eea40c3ffc0ff884d12a41d4828360b1c3c6c342d3e87bc15b216342ebe87b424fd197ed46842e801744174c078807ab81f98a8da8e7a473da1cf9a8d606f106f301bd00e80073103964ac282f422b685e7c39e90de206f0800b545b42b703c181e9c07d529a08134481cac0e4437a01cb00e680e6fa8ad544c426903bbc1e8e07a6a8690bda45d7815e48310d3b042c8a43310c12402942de0b5aaa23a29d81dfe07a403ea54348200a2f69a872857102b903c1c0fac05f905fb82ebc09a20c6e2072b3cbe8aec73d8a8668f1e03d901f80a6834d32127e8cbf69d5214f814fc0a7f02a003b1c1dfc078003d283eec095409560334019a809a211cf05ed35019800a86f043792379d0de20de6037a039580e600736073d03a3c1cee0e5e05d7815e40bd085e642ca0aa458a408608060b016410b7900a6a808856c85f55402456b42fa8200a2f69175e057929dc34f48164c85914304018280c1253e803ca314907f84d3ee437881bc01cec4e6f104f0dfa07038127912769d8245bdd161848f14f750de20dfa06ff81c700e6c364e451d02db908a023ee0de00e5b29eca1650e61c100585c2082743de21618526285c40fb30e56472ba1cb11cb486f106f301bd01bd606f0072d839d80e6206fe039f01c184068059402f421ef10bccaa9146338db780c52079463888639a9d8239591cae86f106f30396c0e620748a23f0bda463707280164c8601545306208200a2f6918dc5357426b013600eb807780207017e80bf80baf02bc94e50a7328ada29cbc1c38637103950de8072c03a34e60849fa31b809a2469f444312b050de807914380038ec1cde074602e2018800f54d15d69b782f5d6132d366473d239ed86be856403788379808a4046204530383c1c3c074808d68257980528bc605bd098e868b040251d3c87514378837ac0e600e8f072fd11f85ebac2651cf6c35f46f301148114c0748065fa31b8235a062e4b2ba33bc147423eea6865342a69905c6244111278080085585b7611d94854a534b103504d1959d487a42650132024aac1ff06a3a51101a3647b2a68284d1856504d183930baf02bc859a849fa17a51cf486f107078387a45bd4cd5173e0b960fdd0f2e42e50f2f829a8800d14de05381ff821e85467a3cfe0ab08790429b0877520128e9e5ea781bc40f3cbfe446fd010c440288469463381a4008aa0d6f140d0b16297934c51169c1cf60fbbbff0a988a2d386dd14a2a1ffe530c076d81e24a5f11a9aa5f653076862a16980b5117ae8d4c8400449f216a0a47a4921297aa235c08d80f0f251511282560c3b7c1e2e45ef42d4148f492421a7608571497292bc2f691ffe52e545fd83b7c1e2e07ae03f481ff18bded29c42d412486948d4b89169c5288a515040042f6232f91ffe52b5066721ba91bae8d1b034801ab81b7c0d1f2960a1348134c07a607ab01eb10ab08b56296494b200f4285327fe104312043055862a384024a5840790429b3fe78537a8af849f34ae9094c07822353216a0a52218f28d4c85a8294e34314215cbb7a0ab08c5702a294ab9a5568f0f07ab529d87ff81e240f594a76080085ec6952a269809a80b4e404b0400449f34a7511ae046c2353328a8a52c3baa8d4c85a82862902b40c78d23d175348c982d414314a510528a05cdcac1865f2315c18ac0cce576f210c4623e42ba0800ad420bd90cbe46c726af0364424fd12bcc36c05e31578832b05c18254211c8493d193c200436b90db48d1b069381ab81a4cf0c6197eb58e19b7093f474f21d490de20dee073d03858ce4c16a2869c408509dc90a704e3b49282ac21ab91abe8d1b0348035fc1b0c805609a22243800b055846d7280646d7c30ea80d436b90db48d1b06938349a4bfd21b08188c0c0023030204230d070e072c16a43f8d48c07f34100517b4857102b901f981fac49b61f8d0558465f21508158c8550054d8333951240c5703228527428d4351d0d4a8d4e468d81a401a4e0dbe036c03768589d03120ab0c9176464498d863d01ff80c3c043c936b0b5b2914a187a862c24fd0ab08cbf68f3a29d80a7c0a7e053f83bf81e8e0fbb03f001a2418745205290c2297a8f7547b10ab0856c029a82d58917e4c0f0e3881f19979c047a03de212791c0e8705437881bd00de006fe4069043128fc22b5839ec3c40437821bc40e384c0f03e3211e80a3884d979eb0558429a92fa01ed4bc40450f81bc10de20724056da14e0981e1f1a175e51ae598ca39e97f5c1cfaa36e51da256551d7868d4c2b82ac214d6641c1561197c861e285a219941e360535a17551bf68eb345ac804c2ebe87254724197ebc4043782379d448686f1037a011901c2e070903a8142bc66dc1788788086f246f3a890d1bcc06f404638387c216746ea0ab0868928d721a281a2d4652127e8709039f50b085ed232fd0c440626062783c5c0f5c0fba07ff51ad85d7d15e861d02ebca32cd1a3286022b580ad80b56189e105da7eac24fd16ac3c4043782379d0de206f40398039e80e120b3742f421148ce441561a1963fae080085ec68c2945fd134c09a707a303d1c1eb607b003d4b2b2918740b870218bfe382ac23f5c1f8e8c3a05c3814d5b6ed45dc95948a76077f03eec0fc007d9461d50cc8218945b514ec0efe07dd81f800fb28c3a05c3905422f7c32fd19b6be140ea1056e076701e980fac07e607eb01f9118740b87958306f246f3039dc2f3430ee8adc16a436381642127e8cbf6862944fd0ba20eda078783d581eae07da03f281f980ff007f903fd03fd81fce85e9473d21cf90de206f4037801cb0a28251211fbd05a91bcf41958200a24fda25e8448022501d641d740764076781dc01dce0ed7689081da90af205a9222b5114453b03bf81e8e07a503ea81f581f7607de03f001f840fb2d11e07d7b434c170f1a9a0b2914820b520bd7473d21cf90de206f4037801d000e58379e8043040145ed343c0a1ec510a2881a15c40ae40fc6444349b685ed232fd18fe064107f3300a50b533b7a08028bda68722207c0bf807a86460815e421c486f403950162a3e9d233e4dac2f69197e8626062781fc50b530bee17b48b162876217fa860543a109a407a603d8d0e4a86f215b81e9c07ec05ab11a7da18606f4210da1c165ff54344a1908b56234fa2f5d0de80e7b4737837980e620748899748bf085749b5863d01e381f7e07fe07f721561170e45ef429ac90fa560adb886dc142d21dbc07727eb90b561e202d2dc5ebc2f69197e8bfb03130313c16ad138a0d13310a127e84980477867205bf4c4d449fc22f88d4cd0484218d0a78d2e05e9849fa32fd199e05d8200422f1812bc8a976a891cf6285121e901f74506b1e4f055845ed232fda11485fe0313031380c500f17079b2f1010d120b8706f3a3fad0de8509042d34039a5ef140940f728a1f1fd412f383e15420d1ddc0eea45c38f1010f0c8b5644870558434481714a0d0506b16a222d5870ca86f406fb02d38a04a1c4c03c921005175e08a605eba39f91bd60dfe02342215886d4221e78808de7437a469f83c8b4148169d4186127e847a247f8c4c849d540941e768a1f05ab0e1950de80e3b260782ebc114c07a045eba11e891fe0a8f21f50538053781e810f44c1d623d0aeea40d5c8d1b05a748b68200a156117b4d024426b026bc1ddc07a407af8207c0f22868905c3814d40f54d03042b482b38169c5025079da2d585abe223f3a3d0b4e281283ced143e0b560d55ab7f959341adb04778b2ea419d24867e0c73d816ac501c45ed232fd0c4c0c4f22710f3682ac21a266a0c2e3a339c2f69197e8c7a063f819000c820642066b03b980f1c07b107df81fb00ffc05f805fb019a49f800fe667f013fd09f9805584816a1bd00d120c3a038291a99171c05c503ce224ed14bc053803e62286a607c100515ac056c061d11a99171c0b8703ce23fb91276b2d85fe40381d178c0469423521bc40e701aa9421705c0a7e613920187446a645c702e1c0f388fee424413f5115ac313c6dbd04014816a1bd01bce0e6f1b6f2209d0932b5de142c0a1e050f83e1d1eec861e02ac21a240a6a4e100862071c65f4424fd9cbe079c677ba11f818764fa0472b21cb10de206f406fb8383c0dfc073e27d693a6112bc856c39450401449fa12a49f48885b22f1a23390ad804ba17af1aa90467211a9143c117a127ecf5527bea12a49f164f9042b2815a4143c4f944378839e96aec1c040e22071e2189891a8200a40b50de80de7273c88278200a21789d9e059267c1040b55aac06f40737ce648637015a41974062067670746849fa31b89e1ccf6c42610261c17ac873e473f21bd01bd60746074d837f808d28569065d06208200a24fd12bc8e0f438421c250de20de6037a037e81cf4070206f382f5917aecf59442f0216c9ddc16460802891b4413a2decd2b424fd0ab08c6e0687015b01a2e0536279fa1bc41bf4073603a2811a508d484c227a0825790e1286f406f3ce30849fa25ba73241005127e86f007078396c9e5a095e679a8209d355339ca08028c6e042f1178d0b2486fe437a01d1831041001127c893f425e0130808d286fe437a01d189e268422048b012281fdc8fa642e207319919c06e6468d834681a8e081a492a812a108e2125608028c6e0413a18800af82c9a0802893f45932164910bc4f004378839e817ac898705bd82579123695480e110401449fa1bc01c1e07280413a25799cdc042022f105586766228580ad80a1e07c3a14d09dc20c3b9ddb0b2f119d093f42ac21a24526285c407f733b8d178c095e61760e0f85eb2435c5bfd3b759ce885d921538e6e8200a1561187606891498a17101fdc85d905eba39e90de206f0039c10bf4413c3a6d0de8073e5abb4eb4437821bc91bce86f106f301bd01bf40e56073d01ca40e7207090234a11a908a4093f44af21170098a0b7f02f421628165e16469cb88d17274513a609d4c0c6e2753811a508d4c36c6717a1bc40e8a188285e037ee0802893f440d82bd808a005914235237e90de20e0f039401ce012bcb31a0b150401472b2395d0e5886f106f301bd01cdc06fe0234a11a986d88420041f0b6b849fa12a40802ce790413a6b751bf48dfe4378837ac0e700e76073f02ed80bd0ce6f02e005e6844f011a91bf486f1072dce7282be017645b3c2ed815ec059435eb05860bcd093f46fd237f90de20deb0707839f812bc8bd645e34e6382ecad9b8200a206c0b14695a0c402c9a9cb28569056b040b50de80e6f80534e2b42b60345c9c7cce48024f339447f90760a127e86f046f3a1bc40de80dfa0384811a5951e11aa127e8e074382a1bc40de806fe0234a11a98bc604c235530c6e049da381d0e0a8706437881bd01bd606f0037f039681d1c046942352188008028b2642c9210820b3d383c19744e23049da127982c886f048644161849fa31b81c0e8705438321bc40de80deb070781cf81cb40e8e05eb22f5d0c400b2645db02cbc22d2257a169c3f9a127e8e9b43a72b5d50de80dee039f038396b343ffc1ff60edb03c4873d81ffe4d5603e03356c9bf4d0161276870642bccd5587ff8287c1edecdb15a7a0c4f06dbc8e07438221c190de20de606f58396c0e620e5a0200a15e40b229ca702c3016509ba4209e1c0e87044383216140b0c06f106f3037ac0c0286f0072d81cc41cb4057a0413a1650394e0450166d090e0244137190de206f006fb8383c9aa2045e18b891484467424fd1bf40e07072b01cc0093ccdb843792379d1bcc06f4037e01c2408bd17920802b1714413a1c29107c0deb072f91ce87ff81fd108028c671fe4015e49b20cd9826d08209d0de086f24378837981cac0729396f093f4228011e4119c849e42610381d08bc86f11bef0401449fa216c10bc048504672164508a46f820802893f45ed232fd1ffe093b4703a1c110e0c86f106f3037ac0de00e0f070f01c780e500e5b073381d001d3c0731072d0165016b41ca7200fa164539400b3642ccb35500c02858a44630177012bc860203048217c19b6898e5d5aa341808f40a5b03e521f4109b404e2065308cf936a52b961ffe05c226ab817387efd2fd6353427fa6a54d0082c8c23bc093cb9a56bbf090e02441aa98200a379c0e0a0827423c849c87ff828783e042e6d63b43ffc1fbe85c90fe904a8423889278ebc8cce8200224f9990688d702360236811b6094e078b03c6c100c040602508251c0f08ccfc05a7133f536c6887a058b9334c9a4c856905c381e1916ad2e9a0bd88bda465fa31b8731e8b8702b28287873900786477b22fb969e8313c1ac704a8d18ce09c7060d818056dbc8dbe4703a1c110e0a8d1b0378837980de80db7070781d241cdc0ea7039f030997584063603270336d0bc48962999f33ea95940b8e1dd50558465f23ffc7e840b8e07753334c99b44c966657018c018ee8dbe46dfa1b810dc28d1b068f01a400d240d7f06d701ba81abe0d5606c38eeb877da89de42660198029e280560ad20a6f077db32b896c004ee42714cd09d56214e0959a1df28cf43bda0b50406f266503ba99595331e95968d3f56d106a1848f132b514de0538077da1df10b8a4acd02f62ba787e844cae05f732d801b5c89de468d813681a5e0dbe063bb2fcc089c0b1b42d008bfa45230b5865f2eab05d3c4c96431802bfc18ee8b1b46df236fd1a360d1e06cb01b580dd406c51df6a19801ffe0b2702bc3304d170c17860bd88cbe45f732d801b5c86d844ef2346c0d200d5706bb036f81bae063c5df6a33780ce40c57145c09be849f232f9974e4c42453b814f014f407dc07df02518094a0fae4793b2b2898b84c64045f131991a360d1a06d7131a90d2406b02222398f82ac23ffc1aac0d8734ef055847ffcc5e82ac23ffc38e2843c068d2346c0d5406c134ef0a6f029c03e690f8acc534e38a10f01a348d1b7f9741d623d0aeea40d5c86b0468d81a480d7836ca42d4031dd988a4b60464741b282f632290183e149a0bd88cbe6614231ec0c7c07f2479bb2b289870bc4438e304006614a29bc0a7007d247cba32d90dcc86e8468d81a481a3406b08c9f06a50d3b48e9a5abb98f82f6232f9979acc114623018940bdc05f10d33a1e6996c00dbe46dfa1b811a360d1e0348034680d6a1c7125654b6c83180da39a9bd2f7498072fea169c2e9e245f871c47752063c463bb22d997e63c86068d92ff458dc2d5881ca86f40382919d10ad32ea20d5c05801a4909de85d782d5884369bb945a74be3821e016a20a8410010bd8863c463bb22d9180e0630068d92d800d884b6613bd05ec465f31d20777c3c7478c710c40e26271c48e901b6277794b650bd9056c0804a3a790ea086f1037a0381c1bce0b4e245f871c4979c0b560ed21072079351d40951c1fc01e5ccaca25df215a414de07ce65e22169a33a522fc8ea48c67063ba36f996861b82731e8acf050f01ef9975810c4050f83db936c441795dde236f90dc08d1b034801ad81abe0c678e9505a62072a1bd00e0a492d093d4b5897410cbf564d113c884368bd642ed1ac0a5ca215b02012cb9b45c707f0a5cbb2d263dd42e380b881fba171c07be45ab2cf485c701fc01f5c05c425c711eea3a94169870ca86f403a14b8382ac22a6c09c40ac642a201508dfbc11f1a9c51d490bd88bda63888319c0c728baf031492db8960c0bd745f7239e91cf68c1b0378837980c028e5b039882be8a874315896ce3dba96d21ba4233d07c1a31301ee1143f19da083815e21a34ae954e112346c183e693e0bd886ae46afa346c0d200dae03700699c5f742e383f946e95143e12a343dd21b810d200d5f360d0836124f09de65a284ee837a4035a5a3215b093c440260b4d151e193c0648196d0b57850304005b8105ec868d81a400d6c0dae06afcad0868d036ba3854329c65b410050bd88bda465f22fb9183609c70300a2bdc0b22857e02c30209d08284b135b76234690d1c8d1f4348a346c1a3c069003490355c0d5c0d76036081b700d4a0dd7035d02769184c8659064f0333918ae0672147409be8200213b923a686ae43480346c1ade0d1a06db82069184c845a064f196d82f6236b91b5e86d8436d2346c1a3c06900693834fc0d5c06c106dd834f80d4a0d26092a8dbb009dc89de42710181008008cbe463391864897a90a7031ca20d80c58892743393c4182f622fb9160e0c2646dba1b711b748d1b068f01a400d5c068e06b7cad083692369d1a360692068d01ad81b5c06b020dc47af85ab9164217d417b117b6e8567696156215ac1009474f21d410ea486f1037a037b9feec15e60d9d219d1a1c0566056b015b020128d17034503a791d3e875043a921bc41bcc06f406f7037e81c0e0e5603a2838f81bce0742070b129890b4c0b4f255231a9a483d2a851ddc4a288a8f11cf049fa1561951c87a407af01ec88d4c07a8615683cf993e8046a4234a14d493e29aab449da25b96abd151d08624a88254331a98800a1fca8d4c40050fe1055842f631a98800a3c4007d703cb90a6a4251624f122088eca47a503e7329c124aa8d474e17a346c0d5c06e6248584ee85ed32240125cc002465ba197108fc06ae43270346c14b686ea02748dae62ffc15610bd88cbe6520231ec0c7c0664033283c6c0f640fda05ef019840cb486e6468d834681a8e4a442353073d80fe4c00524f302d5c3b480f3747c324954142f22420ab08a1b0d3b0711247b41001127c855865132235c08d808da046d825381ddc0782078b02018080c04a11cfb210c494508a1b251503ba993db24360ab08997913946a62002878482f6232f994188c460623819981ebc07ea031c236f90dc08d1b0348034681a8e06a106af822f80ab0c6a603f83001493cc079a429b0286a0e54473c93aa49df250331a987735241e0ab0c9f0635301ea116ae42ad079f2431021801cc824fa014d47fc0488220e5107980f229abe0f4105584443014d452621e4693d4c0052339c9ec829abf909e201278479752795123c46a624dfa2d5e0ebd27848d4c0f2e45abc54782ac214da46ac15610f4807d424e611a981e4e8fae429b02d5c855b1ee60ab0c9c643d201f5093980f2744cb814d891af22aa7f56855842188de781f5c8535929949b54218926f010ee49bd24dfb043a0a9c1ea07f563cba917e42ba08028bda42b8815c8936c2f331f8d05a981b7499e1f9d12300080085ec4230222bc08b2404724d0a346c1b7c0c7756c0218c01bb48bee46938fdbc1a9d263e08008d1a06a3c98f8200215610d1005620d872d0940dd48dda468d8349c0d340d4e0230222bc08b2488510350c67140d0abf0298497d82ac215800ac4495f02ac21588361c86ea46eba346c0d200d1f034d0363a4b0c10010bd8c0c21fccafcc492c28d8e46c7a1b210d94ae3d468d834780d200d2706ad036b80d5806e00358818f192c68bdb03020276d084c273e0bd89c3463730b1f64760b1e8200224f9128c0fae5ddc924fc928a8d1b068d12389926c8d5f4358a1a401a4e0d3603650118508342c7e0bd8bbb924640f360896a0bee64520cb7869781a680d5c0d8e0230ac61022746ff8926c8d1a468d81ab81b1c09de458f226de4544100191c4881a46afa1ac50d200d27069b01b28e6542ebc76d2a34117af06c146c3a346c0d240dae0370bbbca49087110829305fe1a348d1f46932baad1a3606900693836f81bae06da818711c8021e1052434ec3f606037901b480f66c3a0ab086895bab07821bcf0784832e232dd0c0c061117dd040145ed231b80ae2057202fc82fdc85c43f1a0a906c560dd48dd7468d81a400d5c0d1f910f0dd743483bc08373237391b9e8d1b068f01a400dbc0d360370100f646c4100108c2c88808c10400469b01a9408c088af040d2d9f6442c100113bc84ee646da34d90d2006c8776104004230b0538230418b031e41b0582cd22d6893c1f772441100620e5500bd6ec0dbda917e71121a8c8d270374832dd910c19725eb2564e1a348d26468d8349c1b1c0dbe036d339482d487a8a0af1a76868d2347d1a4cae95468d81a401a4e0dbe5d41098e12bd415518ef06c146c32361d1a3606900349034680d420d37049732280497c24f96de832fa0bd88bee5feda1848d28417b10c1c06111b728c7782002118508c0841831e70558429b1220824ac1c980e7c10e245eb224fd197ec004489d21a14fbf41b990dd086e9468d81a481a4e0d1a0358417a820d3f9a836c47af83292575849f212a1169e418a1a7e8d4654460346c1a4e06e9032e2a0b1230424f90bd8892f44972239811fc04a846a3a346c0dcc1589065ba2fb90c1c49461b7c86e2468d8349c0d3900f608028bda445f11a988fe48826026b026b8135e04d8077701e901ebc07b2040f817e80bf807a845ab873d80ab08a1a240e01e45110c482f18aba1bd00e8c4844079f3060118dc05390310403482ac227f8906c8ace0537814e00f4487a043449182809c4233e426d11fd879dc6aad5bfcad56049faa2c9447e04c208d3056502b4828781e7c855843449205d1b7c86e0468d81a401b9e065c465ba1938903c460c0f450a575e138e3f848f10c3890288a1e14988f3e8633818e50c52c266197e8658224f0a4c46dd84765079f31e940f448aa623fc9023081ca8a0e437a022ec1c0c0e3f052ba29595922091b61568336d5a643b9410648adb940ca29b88f561e8262ac88a606fda42a027e424f98fce894e03c103c581e36078445ab873d80ab08a1a89db040145ed31c108f80857102b902b9c103c05f905fb8ee681f8cc7d30637103950de8072c03a30164185d41882127e888602c8a6bb91cac872c472d215a40de206f406f58383c1d3c073e087121c1817ac849e425c1b11a3b4229780ad2056423cea2d5e3db51c4482fc3ddd366c471118ef41c98f670dae06afc7af98aba1bd01bce072c8f5d3b730bd90401627a31c2610dc10010bd8c60a026e026e86e0013ba8c26edd617ae8bd642ec1ac082772277909c804e56925055847d701fc00d12055863c3828688f100f2e4537814e00f9c87c8630991e240f7c84e2119f213688cec3dba13fd1d4a52631d4a0ab0843123be01ef9142e1a440797229bc0f9c84e2230984ee82ac228680800c49e23b903cb914de053803e7318183e4519388ed486f406f391db10b4d1d7a8b4011a98e6d475e42d340e582ac273d814351d1e1b5c86d8468d81a401a7e06ae0352c1ca82f6218f118eec15543180346c1a7e06ae20e5227790d4a86045a7507be450f467a86df21b811a36069006d70357cdb8506e08d261f3a777cf0b20ab0c71707d701fc00d12449e05ab11cad6dd843ee2128b1c588300c5a008d4880e5158e2d0e0200a24fd1c1e095e445d811a108a008a60413a10b218d43cb9804e40e55e2001bd0731e8705056782878143e417e08d221ef91edc87ee4228040c80f9cc61320ecc1da85abc2fa86f3a1bd08008913a42ab1f9186df21b811a360690068d036b81abe36ec36e10bb6059781140235241680b23055842f6232f918f6063e033283f680fe48b57237011af108620a1a235b2287c374a87ba429a8156138b48689032d21b991b9c8d1b068f034681aee36ec079bb04a40e0a101e024f23e5d08e1076e0ab08a5e02b4828688da08431236903cdd0ab08689032d21b991a360d1a6dd90a6f0e2d467b8200215610d12065a437321ba10dd28d1b03490349c1a340d4703580351883940f37429c029bc1f2ec64f0fa50558450d11ad9143e1ba5634f07ba82ac21a240cb48535037321ba10dd28d1b03490349c1a340d4703580351883943ffe1e6f05ec465f22c588ce68c7b03b903c6e347c2d5a072c10010ab08689029a819690dcc86e8468d81a481a3406b036b30b5608d23039508a0d3ae39ed1a26731ebc4046f3a1bd016ad0046239e05584344819710dcc86e8468d81a481a3406b00364871c408008b4e8cf10f8645ab1009e0de4c61083f0206a16ac08a689e90baf8437055842f6232f98c3e8c46062383b781e2c05ee02f8828688c7e46614e38a34691a360dbe05a7063a82ac319250ac01a6746df21b811a360690068d035681abe06c802ac22d382b26853020fc0fdd0200518104ef436f90dc08d1b03480346a186c1001169c063a46df21b811a360690068d0357c0d90eec60ab0c63242ae01580169c063a46df21b811a3606900dcca357c0d90c61234ce8dbe43702346c0d200d1a06af81b2038e21cf608e9a2d398c2415618c4411d342ad1b9982ac226d8228507de1ffe45ef076d81e241f6c11cf8c0705ec44e38271817dcc4420c0f8dae835721ac11a360692037401971196e86520328246083582905d0d2406453939233d0810afffc277415618b66856005a745ed82f6232f90d5c8d5f468d81a401b5c06e011450a29c5f741ac10d2406a27f4b093f4267026684af4134416ad17ae5d3c45148bd51cf68bc30b1e457f8be490b40451420fa3f8ba112895e8200a216c8ad5079c0802893f62de116e111ac046e046f03bfc8ba88d0e02ac2286a2d9415618b9e88a603bd214322d9d17300ab08a1a8a03055842189170408d486fe437a01c148b868a1a8a0d049c043d0eeb850b028781dee9c7145a7108b83ac81d900ab08a1a8b670558450d116c51e1e07da228b4501a24d44c1849f232f98aaa8a76053b814f014f40a7b03bf01e900fa80fba07df833188b24c59522ab0f278200a1148176c0bd7473f30d7d1bd6041e06ff0209d10ac11a2123c3c406246c02785a7116390ad845472013456e0793b1234804e40e5437a115f50ad20a6f20de03e697f968f774d9b013881a3606b62ae104015cc7a2b3c143c11a447bba6cd808a008274819010881f3484e222ac221d8ddc432fd8918456322791151c84368bd642ed0336d0bc4445b0fb105ec450f071291eee9b36043d0eee48ab089c705f72315a28e413b9373055c288fa15628a348d0e056b015b00d140d16229da10c48a968efe8935453e229fb151d0f051476127e8e9e43a9269350de20dee06fd0385a109514f624d43bba28b43c5c0f1c4026197ec501477703bf80f040f1703c70336d1d3c875043a921bc40de80dee06fd0381c1bce0e162293af102292c69357f6c41eb1dd50450023c811a922c8127a18dc059a610e059985a72f338633872a1de0512d98a0c4513477f02d385d3c450e0bd905ec628421e08169c2e9e0e38afdc41a4cae954693818c0db2d127d1ddd13b68919128e09dc89de48538271e221417b1897c9b0e43752375d1a36069006c70347c0db00b4e058f2fd9d748411a934a3086e1cf48e7e4378837ac1bfd0dc60800893e446b811b011b408db078b81e38100c04060250b97885d782f5d1cf48e7b439f239f90de20de6037a037ac0de00e0f039881c141bfc3c4002cca2cdd7f568afb0229015a486d811a608028bda42b882b9815ce05f902cca166916ce88a6235b0b4e20f4111bd7cfc2d39fb0410011b5c86da468d8349c0d5c0d2623a10b4e7f210400437321ba189560d1b0349020691b5c06b00364c22482f621b990dd08d1b0349036b80d60431217dd41e722469127d17363baa864c71c6893205ec469325190db342d39712c17b11a348d26468d8349c1b7c06e6036d032dd0cb8a28a0603136685cd8f27849f21561197c891e221f229dc14f40ec603bf03d181f4e07dc07df033181f5c868902f622d3810f4446b468d834681b5c446f05f72fd9d2ac206c961a1159382f622f6c15fe3fd7163d040046bb036381b7c0dc6037302c7d163cc1f8063ba19712ac21534059f816807f18206a15fc087a02ac217b1163c8d8e436421b250d948d1b034801a481a4e0d1a06d701b800d4406b12001213b90ac40c775e6c1c34850f06dc07bbc10010bd889b604db9041a21ba3d6c0f600f4f42ac22d380d12ffba0bd88cbe620ca17d017d40ede078b017b80be20662066381fc10ab086891b8c0699d1b7c8dbf43702346c1a3c0690068d01b901b8e06a106e784848196e9a600cb9441543b90fd71169c1da60bd8c40042fb03c6c0fe4855843448d47d28b806e64374a55d91a360d27068d0351c1a8c125504972fe7c0b901fda0ab08b9a21a001f880f080faf07ef01fc41fcc07a803c283f180d1243ee87db040060f710c048782206a143d0f9a16b605c805d781fb9877c43c921f290db6128c10055a721da414d5217a90de80bbe06f381d08104ea034445d037e90de20e2f21e601f39120c1cc6465301b991a3606ce0368016b02dd42a9809d0424c863504310d2210c590800842221488206983dc0d1a434725192197c100517b48cbf46370206c08a00afb21c1210c410764251618ab0d2086be05ea61ca02ce90b348594472da1cb91cbc8e5f4378837980de80deb03a281ca40e8807420a5021d440b100cea060b0336d0c02862103420341809d21862127e87314399239991bcc06f406f5837ec29408e1b0234232181176065c44af3079412ee85480f911af54235237e90de20e5b0b290401449fa32fd0de00e0f070f03a7886d8082744af2336d122c42ca08d2846a42280114a1b6471d43df410055a8c24fe0802893f4228010781076434821af817a9178c05e221ae895e873d2551c73dc32fd86a286f1072d83a780b280cdb42cd22a5c1ccc897746f58e1b865fa385c0e60420244bba397d152e0deb03a88cdb8707a1c290de20deb03980397c8dc41a48180c72720ab0c331421a810e886704329020030c9840d41001102e39c92199817203c342d3883d0dab20ab0c32986570d1b068f01ab81ab70c9e0ab0868983d7068905a7400b84e784ee868d2347d1a4c8d1b03480349c1b7c0dd7036d02d3a05742a9852bc15105634389c1c5f07721c4e0e2f6b1f41f1080307ee60f707ce84eb8a57827304ee82b6040257f5411a2861415621a8e06a106afc1ca82b106c390dd48dd7468d81a401a7e06ae068fc002a10281971845c32de784e379e0b0c17026ded007e8550aa46175e0bd7473d21cf90de206f4037801d000e58400580430de607374029a002a1bc10de2073680530700073790b8c175e42a245b3a325847dc114888d418802c850b510de08de7437b21bc40de80dee072b01cc01cbc0e860e5381651548c100518dc0827501a222e81bf486fe437881bd01c5e0749039601425394018d617b48cbf42ff01898189e0f1a03f8aaa450b98057905d781cc10e6286f106f301bc01bf60e572002905a82c8c1005127e846e046f83c7e1514100517b48c6e074fab3b1ea7c1cc5214c2f5e143c80d208e81576214bc29d85d7817300af205b44aa090e282f6219710c8c064405f72a67cab2436b90db08d1b0348034fc0d4a558a17b48cbf45d790a1d18fe064107f32173017ae926380530558613c2287884f64281213c87be82e610045804e06f4200281cb20c4415611e7c86893489040142ac22f6984aa89ae04d7817e80bf807a842e6015e40d120bd76008b02301cf48e7b437a01bc41bcc072c03a30383c1cb60731212b224fd18dc06200593216500b349aef0231420f8d220f3e82ac309400d12424e0d2207be82e61072610dc15610d13090a17b48cbf44530b8d518b40c5b0300a336d0d0a06340a150401449fb08140cb88cb74327108b80fdc85c81121900e517aec1bc4413a1bd01cf48e7e442b0215c10b5083608008651064f8918144700d1b092a834fc0d5c567208a4233a080085ec4d308277909dc8bee420e018482c742298317424fd17ae9556473d239f90de20deb0707837f808d2846a422e12c484af2155450741ce80de20deb02e0a383c1bfc0bc6096204688200255d9106c94ee176c059435df06b076eb0400449f2213c11fc04ee425426cbc35742d3989ec100109f2841913df0b1e459f82bfd7c94221d104e90230df537105dc192559fcf892ea0f4032dd169cfcee169cb692169cfd7266bc19720ab086e64374a808d1a360d270264034681a8caaf609e2283a839815626d3e156209b404e2467d41c8801b05ec468d234991a360d27035701b6813bc84ee44dd2d7a82a10136851bc49560015009e002c2b5820129aab449dab54874f424fd197e8709039f041a10ba005d1179f4183555c080d13f74b52e080084e204ed2c549105c410e394eaa460bd8c19b20d2106990d5c8d5e468d834781b5c0d7705f7226e828cc13b909c8d3aa0bd88d1a46932346c1a4e06ae06df01b68382a277a38888866068d2d2481a360d760a33093f465fa1740174c0bd7473d239ed0de20de602bc81d000e621ca70b330baf05eba39e90de20740804320345370ab5588d4c287969bc69da03041005127691a442441a4586a340028d8586c38777ceeba0802893f4703a1c150de206f4070781bf808d48469422901140807c10053986046942170827868d834688ec4c1f9805290c61caf093f45eb2261ce4bc351d0d4a8d4e468d81a401a4e0dbe036c037696c0c36b80dd4b602827c9c446065c0b882ac21a260a641064084c206a0a6a41490d3b40a886a3a1a951a9c8d1b03480349c0d5c0dbe068f81b601bb504b2824a8d474352a35391a360690069381ab81b7c0d1f036c0376839ec0c3b02f6232f982588c4637ff1b0e063bb04a031e41bd2072c17b1385e9c35627f1a762090015610d1205358151055842f6217c40d120c3b029a86d591b7c86e043712346c0d200d27068d035681abe069c1db53b6582ac303c50c44077003c603d781f7607ea03fc01ff80f34868902d486d59804e0dbe43712de781a360d272065903911a8e069c030c869d808c088ae029a9c12a0669034434ec40d4049f2118120ca08ae02543011c20c42c4e2c9f075081ab402f6013840251d3c8750437881bd01cac0742803f0591472b21cb10de206f4074f04026008c71111a4c9c412189069a48e2a346c1b5cb13a0d4ac0c521810558434486d591b7c8d1b068d1c4488f02c4e831e302e465f44714817e1182810b02b6127c906504571011c36d010c08093408532c90d1a468fa34991a3606900693836f81bae06da0db40b60174ac32f90d349b35468d8315d015c10010bd8c06d20379014008c28460603d81164115e40470db41024d0c602d8045f7270880dc0881a43480357cd30c100118eeae950370220690d2004192ba90e2f438c21bc41bcc0e7a038403a7de4f417b118ee863c462f9b6986eba37690d200d27068f8353a02a41ba91bac8dd7468d834780d200d5703570356c1a3e06d80db44003834d2f901eedd0181361c86ea46eba37691a360690069381a681a3e0d4e0230b01502304f76c08c28460602d06da0777cef920db086da43480349c0d4a0d260200224f91134044c38790460449f24194115c40470db406dd82c9e906209510400449f21b610db48690069381a941a4c04a84831081a8230a11811134044c3881093f438481cf86f122f5e0e58dd9a175e057905eba2c9935d81cfa0b5237602008b009c0de8072c803f0baf02bc8b6786f3a57e90de8070903a80e644871415e4394ec26608028bda4593216490af40af61c9e060186a3a83011a3682a26f3c85a906f3a1bd00e12073e03a80f27487142d5c76f8dae20ab08536061d36dd865fa1cf80ea073fa6e241006770844ea7ffa277a6dd804ee5ffa89de826e371984433e7c8200217b108c2b6ab1b3a0ed9508320bdb137d04004497224bd109e0836103504005db085ec8200215610bd889a604d388cf91434ff82080085ec44d321dd8d22079e82ac2286813b68558429a9f7784b308eb870383859fd5c10010bd88d1a06d73f9c82f6236390d9086c9468d81a400d240dae037001ba017dc93c518ef06aa0360a89983080bee86fd21bf90de206f4070781c15f3ec2e6c0bd08e7a439f239f90de206f406f581bc00e0a0dfe3b090cae0c030401449fa11a908d2845c042d8257912dc24de0de206f403783fa985cdbe7d8ce18dfa8382b6de87170eded0a94ee16125c892f4200224f908e408e727970400449f212089c0c2fb9160c206a109c206a7f1a9a7646a3a1a951a36069006c7036f80db0ce520ab086891e6c3cca9f9884609fb685ec8200215610bd885301fb88fd911a3606ae06df031dd2546063005f7236bd0db48d1e06938356c1a4c1c71058fa2c790b00081a44e7810704edcfdbc38e2fd9e684a862a5d57068e4693234781a4e0d9b036d3f61820022c7d5d042c7a0bd88d9a06d70fbf85f74f3600bd8bcc91ddc8bee8200224f90ab08fff02040102408140444022281118111c088f04a781d600eb80ec7076701db01db68edf077301008080a04a2025202869f8ec1af11af48d1b068f036f81b5e0dd65b0339937e67069a434e2346c1a4e0dae037501b896c0cc32162befc9e0d348d36434e26cd51a3606900693836b80d9006e25daf05ec5f900b8f418ee8b1e437021840d56c17b15dd20c1e34af3e1642188fa0809a20558465f2fc010b840689029a8cd517dca30c85f74019807d4e0ebf45ab0769020123f01561da21e80eb48a6f029c0cc9c5b48cd126d90b0ee0ab086897df90630057f8b469f7b215b020128b5602f627691f7642d587d8e3ef0443d01d697db4e63e0ed28558429a8fb69f6ac3afd7dd00bee5f3f8dae84e3818c439a631de7bec33545f53882a10ebc8d1b028701ad81b5c0ebf484c0a06850f071951d7ebea71db3b5c085ed2fb21206886f403a10fb3461908c1b7d5905c4076b255610af2058635dd3e7c0eb505ec465f229780ad23eb505f7236b90db08d1b0348036f81bae063c463ba18a453c6bea71723875e85ed2306c7d46075a443d01da5206886f403a10180515ee1aee42bf018c0b26415610a8a371a462b9ee6848f029bc0a70076243b0a13940ca40cbe5f482346c0d5c0dbb06df01b98467c863c465b2136819bc18b20d3c06bc06db81ba86bee0558465f233395c428a9e062f8da750a5085b876dd05ec45ed81809f3dc346c1b7c417e76d2127a6d1ada9e0ab085ec42688f9ad0b840689029a8c0300c788dbe43702346c0d200d9a06e78bf382ac4156117b4be2405ab0f9240c788dbe46dfa1b811a360d1e0348036680dd406b506e78f92838ca10345f1f21bd02012872c03a1076900c028ebf429a8319c25963e2745a322c5c32e426dc27c415611a1c0abe0d872f8f90dd49c65468d81ad027cc346c0dd46c3a0ab08bda481a21bd00e5807420300a1a240c788dbf468f036d87c50be27443d01d690a70076157eba26e8191c058c181f3e261c6b8769843d0e63c3ad431580ebc9c6505ab0229808d48dfa46ff21bc41bd60e9e073f0402434a22f5e0ab085357c2506f406f3bc4082ac21a2479fa076942688566c7c04be0942e13d4982f62f3f80c7886e043480357c1b9e54ee0bd8bdb71ef90f7dd0d5c8d5f468d81a401b5c06e016ce8bee8277217b161908c1f0308a09a82e10f5450c523dd242b4040251d3c87515ea781bc41bd60ebf438a81c50775c9b620279036b90ebc8d1b04fd21ab809b2277a0d348d36434e2346c0d200d2706d70357c0dc470ee117c159b1edb8f6cd159c3dc103af2f7211a3606ae7b870dae03750f70d1abe86905b3d09de426cbca882f62315c7af004ee44ef2136813d625315ecb213956a047195143c0ebf4db13bae82f6232f9197ebd7003af2315c7af004ee44ef2136813d607615ecb236f91a360dae03750a3bc17dc8cce475fa13940cf43d4f03b12336d154c05491dca203982ac217b1197c8fff063baefac2afe0bee46d7236bd0db086d9468d834780d200692035501b041ab60d7a06eb81ae8139e8cce428802a7819ec0ac65d8121248266417b10d5c8d5f468d81a401b5c06e01df58bee84530f55c7a209112426c82ed813bc8bd74357239ed1cfc8e7f468d837981bd60dee06d701c581bfc0e4f1dd7027ed08d08adb42828ebf8200a1528152c10f8489581bd1e91c17b178dc18f2080287504ed221bd00882087e2a81040142f62eef80ebcbcfe031e236f91b7e86e0468d834780d201c650375034ec0daa06ee03508357c1b9e04d10acd813b913bc84d904dd018180ec28a8f04530f47c7a209009474f21d410de206f406fd0379c08d0846a442b371182ac232f91ffe2531429c01d69196c865002e301490199c85d60ac30339d0abc249e22248bb605eba39e91cf68e7e473fa1bc41bcc0deb06f70389c0e2c0dfe0727813f108d0b39615b73cf60bd905ec5e672eef80ebcbcd842e10f3c90c0809de43572b6886afc18f10dc086900e328357c09a209de44dd02d58114c076145478f36879b29009474f21d410de206f405c7037e81bce075a5e20046a829c3cb188d23cb182f62f3480c789593437023038aeac17b1180e06040a690b1f9e3c01d79797c85c21864217b1798a8c1e060f911f82f6231dd5c7a06e0458f21a400c2446aa0bd8bc961e58218c018ee8dbe43702346c0d200d9a06af813b90c242d1a171c1d6a0bd88bee46d72346c1b7c063c431481345e4e42d58114c04fe438aa1c590de20de6070783a781cf60bd75cc88bd685ab02298175e0bd7473d2b8c873dc2b5815b4100943a821bd01bce3c6f031e231dd790c30c845c702e1c0eb48ed65e20358e82f6232f9183e0c5f0307013b90d5c86b0468d81a480dd406e806672337865b417b1197cbc635e37818f118eebbeb062b833e8e6f417b11b7c86e0468d81a401b340dae06af82fb909dc8612060f8b46849f217b1197cbc4d44a781dc878b0063c463baefac18aeb9660bd88dbe43702346c0d200d9a06d70357c17dc84ee460fbb989e090f0b5786804ee44ef226d80800bc3f040d234691a3606e66a3f288f09091fce0803040042148f0dd1a3606c406c702c6d16b615e21b2c0d9a0593bbc3835821a480dd0d47e080084ee44ef21390dabcf0a50bd88dbe5de691be863ba18c1e1341bd1c32c10010bd88bee46d7236bd0db086da468d834780d200d2703570366c1b2e0d26027722779164e09b61de1881a8200224f9197c846c046d025381e3604061dfaa36b91b5e86d84db10346c1a3c06900357036f81ab60d7a06eb813b90c788c775df58315c139e9057467b3b0282f622fb977d68dbe468d836581b340b276a6f1057433d3b5f82f6232f90c788c77462b8307c18be6ca20bd88bee5de6818f118ee8c57049f215610bd88cbe45f72317c183e04ee43572357d1a360690037503618199c8a77029e0ac68200236f90dc08d1b0348034681abe04ee44ef21398dabc1001084c04290b450d5f0d3091d3862b026dc8a0c18f118ee8c562131040046d721b691a360d270357036381a4c04ee458f2c610dbf417b121300bee463ba271db72c36f90dc08d1b0348036b81abed9f2127c855846d721b611a360690036081a9424aa5b7616ae3f1a23c06da20800893e42230223c5a3cee3815b6893f465fa2a5c12ec685e197e87244727a1bc41bdc0e9e073f8336d176e2f5e08a227ee3f4e32fe1a8e86a5468d81a400d5c0d1f036c3b7596ab1aab849fa1c240e32095e42aa822ec284c17b16dd804ee56bd2100109dc9a616e3304004294230990850241e34ecdaae127ead72663110514abba8ef82002c4fd38881cd4139f09a604d389da8200224f9197c8816040b8235c08d808da046d812981ddc0782040301018094209471da5219f019ec0cf76d3b0997124f1da642f6236f91b7e86e043712346c1a3c0690069381a640d780d9a0368036b81b6e0dde06e381a841abe0da606e781a7017dc8c1b062f8ec081df6bb0407752ec3c73e6babb42e3032d9171c064843c22289c16ae0bda5c32a1bd01c6c0e3f039601d080a240601457b816450afc0c2644e3813841dec8aa610afa16f852b41005086204965d5d01e19171c078445ab821f808822243104f091e1d802e2182ac22a7852743bed7570077c5d6b210c475768fff05b78122475860b8f5d75a1bd01c6c0e3f0289013b9138e04e1077b22a9852b424fd0ab08cbf4384838680e7c0750066da17600bd28bbe05e3033f912bc8ab702a80db9111de1ee404bba694c45bc2f69197ebabb42448d63869e8093b466da18051c0e87044382a1bc41bcc06f40707839b81d4e073e75850c8f196d093f42ec017a5178c095e44778da25a9d41e19177e0b0716ef0a27755d07340737baaf8703a1c110de20de60733839b816b42dae196c8b5b0c91055842f6232f9197e8bdb0301028680d123a1503be2e9b41df6901e437a01c980e7c075003aa0e9e90cf40660066da1524750e1da642ac236f90dc08d1b0348035681abe39ff4633015406b588bbe39fb0c9f03c3212241276870446f3039b808f4386542ec0193016dc85950cf33a2e5d3a041502ba68b871cd3878486df2346c0dc80ca745c381e1116aee19617b48cbf5d100e8b90c9c0ca6032c81e196b1c34f40300ae9291b7c8d1b035e01ba820ae866e066da178874ac0ef642711d4f831a0155844b08686437883ab91c0e0de6024f224ed0de4070862e3055842f6232f91ffe1054031e2333918ac0604060381ba91a3606aa035701af80d820d9e036901b50467c89de454702eb8148c0ac642d90133108782e3e0bd88cbe5d13041500c788cce46030d780375436f90dc08d1b0348091801b9e32da0ab085ec432802a78149c86bc468d836f80dcc063c46030cb684dd0e810191c397c451b2346c1aee8d5a03750347820ae8dce1b48035781b7e233e482889cf82ac24151150e0dbf4ecc39f8877b2273c154c09da44db81de50a1c774e0bd8b9f40a310558450d39f38303051a8200a15610bd88bda5ce003ba9739239c542b304025623e8e9e474fa1d4117b60602029b0b81c5c2286f106f301bd01cac0e3e06f381d080c02b98b1ce081e115b481ca0465ba15f00c9c30c703280209d0f0c8efb42460275852dce6802ac47135143c1b621ded1b491cbc22d5c0f089b637349398e42ac217b11a1c1009588fa3a790ea087525ac702f6c0a6a06f1037a037b80f0cafa058638381c1c2c209d065bacb9c0dcca9f71df705a970cb064c16dd10c60e09055847752e67d733885606f510558424a22afc24b434fd0d4286a2468d81a400d240dae037001b259ca415610a6ce316127eb755197f368d6d7d055845ab014d5cbc415611dd485341cc2a6d8c16ae1e12092c91d5063ba18f120a805a903c22bb780c64415e0bd88d7606df06d1851b4156170b838c302688e1950de80de7038281cb00e84068902f62e4950ad2393b05f7236b91b5e86d8468d834780d200d3f0373035e81bae3955429c029bc0ef88efb465ba19710c8a065020af0eea58388125908621b6303c22e514503284ec183983bed14dc38d703be2decc6d881e1a17b4b6f61ca08d488593410053940b6f602be01649161c209e0cb03936429c01df1137490020bd88eea540ca18181374065c43be21b990dd28a6e068d8349c1df686bc06a30c1c461e4125a0bd8b8d607752e458092c8d3f4351235191a3606920693836b80d6006e90a9d8bee82f6232f908621b6303c22e36817dc8dae46d7a1b611a360d1e0348034fc0d5c0d7606df037180dcc0d7a036881b941bae2c355838832dd0cb8b8ea4276093940c9086601c6b82f690c028af702c8a15f850408ca61b7781e191dec8a1e6fc30bda465f28cf960e638d70300a2bdc0b22857e141021980193e064843c321368389adf8617b486020300a15e4e5041561712e07845c63a10c4093cb6de023d01e195c58877c4e26adb1109b40542445f0b4e1864255845cf6564e183604d105ed2dbd470ca86f406f381c141c4c0e3b039601d080c02b89a42b48e2b80f08a88c1c4f03bed14dec1e615ee288c1c4f03bed14de0a6e077521df1092c843102c8adecc0afc078643288da3db62413940ca430b448d80cb79c442e24c0f08b79e024f224ed11deda6e0bd8b88903c32db7908620b4e0fbb813b9183e06126dd3058170cf0eea5c42a6d8dc40c1e1115ee388042188a23024b4100517b485914593215f80c1406091c3381e196fc2858602b282b3c143c0827431803bd913ae09c70aae219380ca40efb50afa23e851f4e0d50ca2e0d2127e8cbf438481cf80ea010e245eb217600bb2dd520ab0b7a502688e04d0d12383842188e10970968b4e02f6232f966a89f770330013b939b870920f08b79e4afd2890c177c078643288df79208a16ea0bd88bee46d72346c0d880d9e036a01b98702e8b4e6191383303c222d39837419445bb4695065bc2c58703e8c1b1bef2346c0d6c06d003750dc840f0ca24303180de440ab0b7ef5bf0a7135143c37e5085b0ef682f622fb91b5c8d1b0362036780da806e607ff819710c880aef2a2305ec47752dea070180496469faa2308df4156108621b6303c22defd448637d3460d8a230586ab07102af0df791a3606b60375037786fde872c437a01cf821c4902d45eb22e9c389a8bbe0d79a18c8a01418c06fc29c4d450f03bd9138e05045bf28cd51167cce4e197c8660062b8737031cc40b50de807426f6705ec46ab81ab80dcc065c465ba323c0c22060e119f2dc804df417b117dc8dae436c2346c0d200d5703730375c0cb88cb746478191020aea99f03280dc801df689be0e26a88683c32dca91b5c86d8468d81a400dcc0dd7032e232dd0c880c9f20af040145ed218050af4059142c30209d2aac845005db046a4235415610ac437a0361d06021bc381e1909a2379d6ef506ea4a9cac359bbc840182ac217b1181c0aea030281e116f2237644218827790d608689393b093f472b21cb10de206f4070781cf821c48bd645db19c882f62ddd46ef48c0e0302827790d5c86b0468d81a480dd406e80d87065c9b7ab777843f81108413c19186e561972086204d102f62dd4c6e8a8dae436c2346c0d200d9e03730375c361c1a624302865c83a103a6db7f42f690ae81ca00300a24fd197e874043a121bc40de80e7a038481d4021c48bd645db1b0f887a895e82ac21a24398c8ca60373237391a360d1e03680367c0b748b764d3122cecab0c15611df686891b9e27135143c0c56077b273d4af942f69205a86f406f381c140e5807420300adcb80f089b63453786aad5aa8cb9e394085741b79a46c8d31415610bd88bee4344819446de686e6468d81b41858c1945858c1b101b3c06d406df018e518aea19618ae13e609c8206a197c8666076f03c5834ce9b2524ab087e022088278200217b1120c092e469fa1a891a360692068d036b80d6004ee427201394db5c13701374081a42730bee85ed2dbd862aa865e42c922c990c2c0c1a0c031b7b17b506890ab1053c389305ec465ba19710ca26a6a0ab08a9b027130738200210d00872206a5c7a2c7a0c64b8f60fc48b871f8f11ab0dc10630057f85a483f922e1c3fb41fc1170e3faa209c1006080085ec465f22b7815be0fa703f401f891634ae3d46c721b210d928d1b034801a480dd406e003741f6c86ab0361d44cc17b1604aafa045edb11f865f21971196eac5343228327cabe42d582274adfe4d55a46a58c641808300c24fd16ae31574d55ab7f90de80de70382876095aa00dfa4e5a913c98638cb782002c4fd388804e438050b57089d21bd01bce07050396012796d3624ee153604e238df0c774abbb3938200a24fd08f22d720413a257910bc0e0f42c8a1bc416cca9d20ca032da34a82dda404c366a127e8558425481a25b36c24fd12de0976025c812790e08870546f301bd00e18073e0f72097788571b2e8200217b153061c7105f7213b913bc84e652e305ec5a752c4fd388804e604ef226e85f7424fd197eb5fb44b7825d80a90054a054b812e4093c8e07438221c150de20de6037a01bc01bee0e5b039c01d001d3c0def0398839b81d2c06fe039f0336d0cf4364d42d5046a82ac23ffc6c289ee407fb83fe81db607ac07db03f381ede87ca47efa143066b20558432c0299c17b48fff02ca0b6906c5c07c05b12219380caa0cb64300a2be8190c2dba08028bda4233222e8104e8afb05b7216710842860c1937040144ff0319c2546b505422f236f908aa042e042d8346c0b828d9606cd02ef8164e2d1e0ab08fff1afe03fdc1ff40edb03c481eb01f6c0fce03fa23dbd0f948fdf42860cd64170e055842f62299c5f408bdb1801a315d9aa42d599a5ccf4969cc35dd1afab5ed83228b69065b47a9d1c0e8705437881bd01cec073e18e0334687ff81fd1170e0fdf4477812791c0e87044378837981cce0e6e05ad35df88d88cb682bc82ee82da4100516de34f41ac70d6f5091035c5056dad2e108ec049e4703a1c110e0a86f106f301bd01bee070c037f0d655197e85561ac88cdb83932d4650de804760382849e865f233392afe809e12768e07438221c150de20de6037a01bc00df00df7072381c301cdc0ea7037f01c986b562b6e66ae32fa08028bda465fa23bc6b348d07066da2eec12eeb53a0300a32b8185c06160557a229c684e209e0802b59442ab0d46d1036089e699b0cbf466dad625177608a712ef04f10a110e9e58a7a1bc409100e0712770401465fad2e812768e07438221c150e0c86f106f301bd01bd606f0037c01c680e3c0e47039c039d81d0e0e9e0386039b81d2c0ea7039f03a38104e8cdb43370d5946ad0b5666a910fff07fd355685abb35382f6232f91ffe0c46062383fdd66a6b54842d302c580c7086e045ad81a401b4c2e3e1ffe355147db2cd4d0b52d52217b4b5351aa4023bc1776353a0300a2c3c0bca1706176e335342f4ad50c11de25de127e896e16c5216f06a742d97432602db90b3019e623b40c9716dd064c14770630057f85a187ff82c580b0c05c145ad823bc17760b8f44bba1b491b4c8d1b034801ba80dc00cbe46672473c6a42179615ee18065aca85a63b4d05ec465f231ec0c7c32da197e8d076a2d04014392240e839341005197eb504049da381d0e0a86f1037a01bc00e7006fe03930209d15b6868502e0a10b808a4119a0802893f42440209d0de086f24378837981bf40e07039201bf0093c8adb44b701559a66c1d010e848e86437881bd01bdc0e07038481bd98c041bd0819410013888081a426e09de9a21a10056990881b023b012791c0e87044382a1bc41bcc06f406fb83a780e1806fe039302b6d6998893f465fa333c0aac318a425d01178233432fd19b68bb70d548977865fad1a469888ccf6691347c5a47232fd696c9032424481bd00e78073e03a81b2d8200a12206278209e21901bc20802b4af42440209d0de086f1074d34ac8200ad27510b6d2a60ca80cba43253348849fad268093c84b804b7011991bf48dfe4378837ac1cec0e7e364904014413a5524247432fd1c0e8705437881bd01cec0e9e039f1b2d8200217b1137404dc20830cbf449da381d0e0a8e0e437881bd01bdc0e76074f01cf80e9c0cdb45db817a50bcc865403250cba85ed218056826874043a0a1d091d0c8bb70378837980de80dee0703839e81cee0709037b01279665a24ee17b48bef1a290d04d0c920bb71a308ccf065d4d080217206794d9183a991d4e87544378837980de80e0f074b81c1065ce3422093d093f465fa333c66848d07068302b6d0e4c8e4f437a037b80e0a0e7f024f212e02f4c1005127e8fff07fb83fe81db6078903d603ed81f9c11cf1a1482b6d0e488726472721bc40de80deb037801c141bfc049e449da11d812dcd0a211ded006684c209e117410c268281006197c8d1f572bae95849dac5c4657c10051d34874e4378837b80de00e9707070209d1276848804878caf842d84668200a32fd19b68e9e474fa1d410de20de6037a0381c0e980de708190d011854c2d387efc24ed616032be1bd6396a093c8e07438221c151c1c86f106f301bd01bdc071a074f01c301c7406fe03a70cd64197e8fff19ea81f2967508558465fa3ffc0cf4055402ab0341c0fa087c058b68297c21160fdf4e388138809dc86ae46afa346c0d200dae037501b80852c325814769b02144d08ef024f2381d0e0887054378837980de80e9e038601c580dfc0726056da2a6839ec040042f623ffc676889a604d38135009aa0eb703bb03d180f588f5b03d8200387ff8ce541fee0ffa03c483ed81f9c11cf19ac832fd671a33a5066da177808a425de1ffe067a02aa015585f4087d043e021948139c71ae197e855605530336d144c0ceb1477050509e50b5666a72ed70c7905ec465f236b80dd40dde0a018bee82ac232fd1ffe0ff707fd01e241f6c0fce19bca285c0a1807c047b7a155808a20466466da25dd0a0a0cee13f705ec465fa3ffc66b886e646e7a346c0d200dae0370018f118eeb36445ed831585f408f6f433d0115019b685de12ef0cbf47ff8cd512130066e088d87c08322832399aa41971196e8c8e664f05a635bb0bba16dd0c775995057786df4b885864432fd1c0e8705482f21bc40de80685074f1fa6849fa25bc12ec7232668a86f402ecb18a83829ea794520ccac3e2424fd6152b17e037a012790970c62a127e8e9a474da1d390de206f406f701bc01c1e0e76039f03838093c893b425c0c5c4d924178067f4b6702ac431dd19fc9b041b7d0bda465fa3ffc0c9c313118af8cbad17f405fe066d01ff1662e31be0fa30bc616ff0b5617af08ef12bd32ee19868c0940fe2afac432883fad0912093b585b870582ac217b10acc056817d6218380c220651063ba3fad0dc084890348024ed1abe0dcf0703a1c110de20de6038d01c781c74052c4289214d40cb88c86023d028f909b2276a0ab08b9619060feb9937a15980ad0328065cb049e595b093b849fa32fd62ee32d642e881748646231be07cfabeb10ca20fe74244824ed60ea2dfe08028bda47ff8cb25135c04d807ad240251d3eb1be06f301e891c7c295e651a32b54804a3a790ea08752437881bd01bdc0e0706f383858093c893b58b88cad8637c2fac43288f9e9947093f82ac23ffc637c07d057d5a100517b48cbe465fa3ffc18360651064f01fd1199c84890337024ed1c0e87044378837980de0071a038f01ce00e800e9e071d014b114b68601466da14490d0205c1442f8326808f46c6a62e440ca0bd8afac4307018400ca22e3d194122e7c172c07ee476b2e9687ff83b6d91d4156117b48cbf47ff819081ff6b1be07d32c9d5172c320c1fdd2fac432883fb90912093b4d39052c85ed232fd1ffe324643210335c1dcc0ffb59240beb1127c893f42f6218380c220c7746df2346c1a8e06b618df019441f4c8fee4244824ed1c0e86f1070781c780a588a9a055382a9812bc8f8744af81411116c12a2173e30251fcd322c591883ffc646c0edb02f623ffc5f58860e0308019445c7a07f445cb83f7d5e4a2c7a0ab08b9f05cb0c09464181fba0ab08fff07f7a2e5864183f9e127e8cbf47ff8c85d0ba005d107ab83fbd0bd2873e437a01c141276b1be07cfa1224203c0fe743e4a156114cec31e08028bda5904a26b809b0321018df07a29905a12240f548558429ab0c7849da69c852d424fd197c8cbf47ff831b8638231be03e82c78812768e074382a1bc40de80e0f070f01c680e3c0749074f01c985f588c1b0328832780fe88cce43370336d0aa8052c456da14490a90095e42f2042cd34f8063644b1093f42ac23ffc090c048903fa21944618e8a6703e5240790de80709039301d4012bc855842f6232f9197e8fff05f72c3211b5c8a67068d81f291b7c0548063ba2b6d19ec055462dd31bc5f590cbf46679b2c82ac214c989f4306c0ca43025635d040042ac2c4fd38880a660230a276d08c084190e20222684df432f90ca20c9e0667219b86340b1a358d22c55d16aec63a634424ee093c8705437a31578200a32fd0f9c87ee4244824ed1c0e86f1038f01ca00e700e9e066da17880aa805c1452da217c2c4cb558225606f406f39d82865fa1c980e7c0750056da440c2f4c100110ec0b1f420e09de824f2c5c449dc2f691c0e8e0e4378837b80e80074e614d05ec46932ba551a4e060e36cb048662810401449fa12218a1443146674383962d08dee061f01d3865dc2f691c0e8e0e4378837b80e80074e0300a30fc65dc17b10dd48dd7468d81a401b7c06d80e788c7785ab903482d51d1e874d8c2a5187c32ee0ab08a9b0a0905e4131d0401449fa3a790ea08752437881bd01bdc0e0706f383858093c893b4413a243808ec257a388813ba0ca4c3220b002c7a127e86f046f3a1bc40de80e07038481279127688ef0487095e852f029bc0a7030c842f62183818ee8dbe43702346c0d2006ea06e7832f90ca40c9e032e254483e241001127c8fff046b811b011b408db025303bb81e1e0789478b81e38100c0947183701e110b9830ef452f0c41914de0efb586421949878c17b161e2b0c843070184418ee8dbe43702346c0d2006bc03508373c60e20525077da29b80ef8ae214322865c8276307398340557465bcc31520128e9e43a821bc40de80e07186ca24ed61c430c8586e8b69065bc15610a640a67077da40783be419480ca20efb4244878682ac217b11dd4853616d2032dd618e30c85710a18380c200c9e10542346c1b2c0d9a036b30ab98320cbe83288327d7d0417b161460c7746df21b811a36069006cb036680dac0dae06e782fb9615ec2ce16ae06f4205b04e5183b855882ac214d465bc2c1c5bb41220413c17b10c200c9e032883ffc0bc26afe17b48742074d8180519768609197505ec58482183817dc8dae468d836f80c78862902d482ebc0af20bd7473d239ed0de20de6072d81cc4a874c2080c78b08a02f626fe55cb032fa0bd88cbe466f018c017dc8dae468d81b9832d417b11b7c8d1b06d71bf98200a15e408f20591442f0827877526d8c24b414a50ab4293e0e7086f11c0f05584298852582ac21568156eb0d60bd88cbe58282beb139ec30425c430cbe452f07ddc60c42fa04330300b82f6232f95c42a0a7062b833780cb88dce46e7a34780d2006ac06bb81b800a340c7744df0307c4ed417b10c788dbe468d836b817dc8558429a817b1197c8bdb1710a198060628cde0338819711b9c8dcf4374234780d20069203628367c0dc006c902d8031dd0af00c1e163505ec431e2b4f81b7e86e0468f01a400d8a06c806e7832dd0c2052a6127e855842f6232fd5ff6853e053f015001d8e0fbb056da1a240e4a8de6038b073d860268bdb60150cbe57d0219806016b00d1712ae8f82f6230197ec4b8682f6473d85c42b00343148315c1ed488a613f705ec431e21b810d200dcf065ba18405c4a695e0800893e42ac217b15f488446044783b381dbc0edf0773010080d122fd745ed8bf700c788dbf4370234780d2006c503640373c0a6a05ec5710a32dd0cb88610032214a9865f273d85c428cde16d2065c82ac2bf200c788dbe43702346c0d200d9a06e7814d4197cafa0465ba33d819ee2d1e0c52055842f62beb1180e062a0603031580ebc8b560453011a91bf48dfb4378837981cb6073116d2076c00b28065c476b22cdd0a6c0bb603ad22e588d4c15610bd88bee46d72346c1b7c0c77429aafa182ac2be150fd4bcd24150a67e5c0eb8465f24863217cc017b134ae8b1e573dadfc857f0ba3d0ab0adfa576f014c9708c10010bd8ae3d174a831dd163e8b1e46df216001a36081a46d7015d85f7415610bd88cbe5749a1888188c0c470312018941ebc07fe02f7017c40cc40cc7031d21a241b7c8dbf43702346c1a3c0690068d01b900d6a0dc703640373c5eb08a2705338bd6c163c8afe07f52172016ac2c9a17160b1a4299e1e6a24242e2e0f352f5408010f9657a382c7d5ea22c7a34ec1ce9420d04618200215610b000afe040d22bac0c90065a432e214c8653c10012424079a579ba109015fc081a47f521054105c0b96027c01ee1151e08a605ab11a4820022c69105eb7820d122eb157812bcb51bae8690068f9c71978d217b1197caf1943070317c199c8cde5e230400457f818c05c7a0c77458d236f9105e0d1b16f023658593cbc605d2a71c60bd88cbe5788218a8180c0cce467b0b84c32d417b117dc86da469383498e38c100544b08686437883ab91bf40de6023521bc8d22c17b15cf62ede176b0bbc817dc8dae468d836381b7c0dc6037302c7918eeae64457f2eb882f6232f95dd22e3d063ba2c791b7e86e043082e4382f6232f9183c060e062f82c79199c86c9466f01a480dd0196a0dd48dd7468d81a401b1c0dbe036c0b76063bc17b1197caeca058f236390d92ae3d468d81a481b5c06e817578bee8200217b15d848b06060f0b8f45d2a1b3d163f05ec45f7236b91a360d8e06df01b98368a0c775759a1561197c86601054214c96fd415610a6aa67e5d561c715d1f0c5f0307033390c88196a1a348d1f468d81a401b7cba86215c8438068fa73a40d201c270c790dd7036d2d8086c721b215c7a8d1b0348036b80dd406e05b011c71163d0d1a572e8d1f85ad8b8d85d02ba3e15fe2fba0800855842f621a240c789a574ac9a36f91a360d1a06d702bfc17dc857635f5055842f6232f95caa0689173aa17b10c540c07060302c7d5bd6b8f617dc8dae436c2346c0d200d8e06df037180dcc0dd7058f231dd5cc886601054214c815fcb7ea0ab08cbe46672a67d19ec0a670324065a868d81a401b7c0dd75c6f0bee436c21a401baea78e0bd88cbe5722a31bc18be060e060f02c791b1c86c9468d81a480dd406e85bc50baf04532e35971e82bfc58f434780d200dc706e7819695148b7861b1c86c8468d81a400dd406e00d870c778e7b2e258235237e91bf686f106f30396c0e6272e217360b560816a6aad0de808ef06f381c14447eb5720ab08689171025190e38c4ee969fc17b1197cae071708a19805c2e0bee54cf880986d7417b15c248c06032e2b4ec37344d98e38c17b1197c8cce50542346c1b5c246005f721971237641520bd886ea46eba346c0d200dbe037301b60259a18f2205a916312770bee48de8d8e82f6232f95bde0bee46d7a1b611a3c069003728375c194eb78a0bd8862a06030574c32d432f91b1c86c9468d81a480dd406e80667233d832d4491432d433783244100118ee8dbe468d834681b34081a44230b4682f622c7d367e2c7a5b5a843816e7a346c1a8e1a765b970d8e06df082a02090b4fe0bd88cbe46d70b6ec163e86c84364a1a400d2406e00374031dd196e865c467b01839230410010bd89561020d02fb908c28d36434e21a401a4e06c8037102c79183c31de0bd88cbe4e78073a40cb8863c463ba3378180ca67e0dcc8dcf468d81a401b5c06ea03702d8183180c7782990cb785ed232fd18fe064116d5040145ed231b8104e86014289018845b1a0aaf44eb0a5a8275010c10a0c186217b48b6a42da230685b08059612ef0cbf433b0152064dc31dd0bd88cbe4319018c0199c905417dd04e517dd10e242ec0cdb85d782bec2da424fd1d34ad6f2279040146f381c14e87424fd1d36874e437a037b80e7c0e0e05eb2261c49dc40ec24f424fd12dc04ba024f22f5d21f21c1608a208ef5ab705d917af1d821277046a46fda37980bb27d620984257a127e896e51690e0f449da1bc41bf4760a127e9aab449da25bc3b048cbf46ff244ad1bd60678234b06f00707900f85c702e1c797c2b7815be2c6a237c36fa533e31de0ab086890e6e063c8a2a9c7188f00bee873d2408d55c440d135b62c9a037a0379d694c32fd18dc0ac7033c02f5d1cf486f1071781d24d7cc24fd197ead0316860336d0aac0adb56898b4611cf68e7e46f3037ac1c8c0dfe02a6212e4235424fd17ae8bd644bb02f1d673424fd35a4054804af2383d0de2a9d6175e2f5e127e85da05eba39e91cfc86f106f58383c1bfc6b8208028bda44f30b3f159ca84d604d7acb4865fa336d0aac0adb45478b1a50f482ce00f41040145ed231b80acc068a0804a3a7d3b488de604d7026bc0bf8071803a51af9962b895e955c0804517ae8dfa482129f68200a156117b48c6e164521358135e0f4e07af01ec8103e05fa02fe01ea11e7685cc081a21bd00e0a072a039601d1814342cb9031001a2418760b2642c92b0d10b149aab449da2d9816f610cc0d6d8b2685968b29e1a2e1adb164d0b2d0594eb24e127e8a9602ec0803417ae8e7a473da1bc41bcc0e0f038b0257908a213f2127e8cbf466da15580bc40adb45eb215281cf4912b0378811a51c1e780a1d3c87524378837b81bf40e7a070b102a82c5015e4d77432fd0aac068206830283d17ac90c81c5f1da408048b1a5173605c816268b11558a82c7e02ac219600d12b1f60b981fca0ab0ac7543732346c1b5c2c4e050d2c3482e60f2e865f2b14d0db0869006eb8b1ac199c863205df8327d6264191418761972127e8cbf481a26b6c588806f4066da379c0aac2ab8056da2f5d17ac897605e3844ac12bca0110707a15310de21c8a0b981f8a0bd8ac4e032e232dd191c46ea587a17b20b981fc20ab0ac3f46d7a34781bbe0cfe455b2c4082e607ee881a21bd01bce2ab840750c3b586905ec50fba30dc0c342fba0eb8076943af276900b9810094ef1263c1dd50558465f2a60456b28660033702a1c0c8a065c4373237391b9e86e9468d834780d200d27068d0351c0d640d7f06d701a600d6a0d770377036180dc00d46145c024f9127e855855f683c991d7e04f0092a8aaf5158c9212054d01ef957e40f674453011a91bf48dfe4378837ac1c1e0e9e07270402415b6854a04af244ad097805ca0254215491efc847204830495862b813e513de84de086d089b8200a17b117b4abb4431802fb90c04062a0c2122e9c57b68571057303b3809e01af5444b013e489dca6a90de80de715e8011a940688896045301d701e7684f009f3093f465fa31b81bf48dfb46ff21bc41bcc0deb07078396c1d3c0e46039881d201c9c0e7e02ca0402419b685ea42ab02f1c15b6895e55b6815280c5c2cde0bd88bda463ba18e5169c0629062b818a817dc8c1b15b58ae900f2c079107972ad983c94156124aa0ac6454d0ae4457169009474f21d410ea486f1037a037b81bf40de7070b011a93b2e88a61e77040145ed215c40ae40fc642e61aee85ed231b85354ab7f437a017e80f50872c03a3018800af205cc164d29aa437a0379c40688dfa46fda37f90de20de606f58396c1c8c073107270165015b6ab6d05d78b378453011482a642f690eb80ece03b4a1d79535488a6037a011a90e840dfa46fda18050de20de602bd0396c0e6244f6197c8cbf5271090b05554aab208048a7c4569a0cdb557b219e8aef432f9557c8b4e157b2346c1a340d470354836b80dd40dde145da33391b9c8dcf4374a34780d200d27035401b540dbc0d860370035180c72ab051592a1d701d9c076954d5217680de80de7101a237f91bd60e7e02e60bd7849f215610bd8a9f0492a8ac500c588c8e03020a7f0158c8a8602542178019fca20a43280511849f215611ffe0542056322a7853f8855102888323c095085d50239012d909ec14620800893e42ac217b111ae046c046d03ba94c78849642af0939551708606026d062c82ac21ad00d820dbb06df01b980c72865c465ba32380c58854215738ab8909b491460800893e42228223809b427ba127c855842f6232f953e0aac60667237591bae86ec46ed28f8c1a3c069003490349c1b3606d803660353817dc8b27092a81840158ca01e4260025fc2d2c1561197ca1f7433e01b61158c86900352925590132ab18200255d9125ca02344739b03873d239f90de20deb0707837f8ecbc6b9849fc32f90dd428bb46672373d0c640690414305ec479323afc1dec0f7b079f0aa411a2c10095539a3a790ea28c8e0378837ac533e0730072f8165054360639463ba18a4169c07be42bc9adc952f0a9cd190c0c8e14cf8aa151a360dbe063ba2d3852a21efa0bd88cbe465fa36b80dd40bee466724ee80cf40c77466da2d381d3c87be437881730175e0e7a17af0558465f232fd0cb886e646e7a346c0d200d4703750361824aa0cce433d0a7f019b68ac6474f215080de212c61ecf0558465f2a88d1cf48e7b473f21bc41bcc0deb072d81cc41d4e0dfe02ca011a95480065c43732373d1a36069006a381ba81b0c125506672a7f0158c854204530f6782ac217b1197c8c8e14cf8176054540bee46d721b611a360690036081b980d4a0dd7065ba4954199c867c10c52150456344ee827888c77431482d380f7c85790b3305ec550ca3238533e05d805eba1730534a1efa1b7c93ba237d093e42ac232f90cb886e646e7a346c0d200d470375037781b0c06e0092a833390c6429fc063ba2b19169c0a8603df212a10bb405e005eba33f90b940c9f1efd093e42ac21564153c055151c511af149d093f465fa2edc0cf0200d12bd29e9197d0cbe43cb01e441e4ca9a807972a789533e8c8e032e21b991a3606ea03190cce865f232fd538c8d1b03750a2ed53888cce46e7a19e80d2006e0031ca18a418ac07924453011a91bf48dfb4378837981cb60e9e03988165019b685da166f06e614a9065c82f622f69197c8cbf46d701ba817dc8cce460d84f110cf4062914d521bd01bce0742101a218051bf48dfb42bd01bc41bcc0e5b074f01cc4a8841bf835ba78160bd8a98e14cf8a6811a360dae05f724ee8951436f8951417b1197ca994066721ba91bae8d1b034801b980db01cf1196f05ec465f2317c19ec0bee54510cb7865f232380cb886e646e7a346c0d2006ea0370033390c644a8a38e209ba13bd040049310726c524224e2120b890b052602946077501e580f2229704e3a0429c204284dc1035093e42ac217b1197c8f2e54a9019710dcc8dcf468d81a401a8e06ea03700333918cc0550031caa37d17b609ba0acc04b5d467c88b60e4d21388095088ea02889d1f864301730206886f4039a039bc0af20baf0d772555916ce858616b529314200224f90ab085ec446d062b94c78855e1272aa2e10c0c04da0276055fc52668d1b03590277d017c36ec1b7c847a38ea69120800893e42f6232f9088c088e1477a346c0dcc065c4647055fc29100bee4971957c8200224f90ab085ec465f21980150e0645032e21b991b9c8dcf43742346c1a3c069003490351c0d6c06b806d7035dc1b0c06e0069701ac0517028fe42230223818ce06394503218a8138e2fba51d028fb4e3a1b7082f62319c0c72862a0cb402fb9138e0a0642772276908b404dc10f70558465f21ad80dd40cce463301540503c24f90ab09255056322a6c153e05110254211c828d424f90ab085ec465f21b991b9c8dcf468d834780d200d47035b036b80dd40dde036f036180dc00bee4667231dd0c728550064f033f90c588b3e02f0015082af68504425422b1909e809ce0258100a865f236b80dd48d8e0800893e446b8236828d412e03a3811aa11de223f0d8004698200217b1134c09a7026a013541d6e07763f970c9e199d07404378874582ac2299c65bc46c46d7417b10dd48dd7468d81a401b7c06d80da88639849f232f91ffe053c04a30129409987126127c8cbe453d0511849f2156112f44f7e0bd88d46492fa349c0c1c06e9196f05ec543c832dd0dcc86e8468d81a481ab40dae035802fb92b4c09cf467d05ec465f2327c19ec0cf703c32a101508e84e114312346c0d880d9e036a036f81b8c063946030192110f4286305778b5f87ff8bae8200a17b117b486c606cb036681b5c0bee443d018080b08078442e402d5c2068a243037a01be40e5807420300a161434ac08274246010c108aa698e0bd89f40468d836b80dd40bee541692e082f62a0d11a3606ae06df018e5180c0bee46d7a34781ab609cf13b505ec46ad036b8139e0bee4603018e542781b820bd88cbe469fa1a851a8c8d1b03480349c1b5c06e0037488a3465bc32f9199c8ca7466f082a10b72859e0c73040042ac217b1197c856405670909109c2267c42b702b7815be057003b301e041e9c07e802020203c17be0be613e6215780ac204ca0264049551a8e86a44352a1a991a9c8d1b068f01a400d240d27069d034fc0d6806e606ad81ae41ace0dda032e232dd190c27d04328073180a480cce47e3a19140c8820a847c7223ac0b4c05c8024b210c410f404e203f123de909e01c2807b5a89052cae847c2353225f44e7a1444406668560ab08cbe53a383e6d44be8a6e050d09d850c8a278f13d629ecc199c86ea46eb2375d1a360d1e0348035d81ab606b904e7a403508e45e3a0ab08cbe42a8019f0139e8cb748d88d5a849f21561197c8ac64360a1b091b0c8d1b068f01a401a8e06a906ad01ae00dd40d7706af8373c139e851106672146120428cb7448f811c819ee04a8445b04c1849f21561197c8559054301508145c0f6b53c2a9e1102946df44ef410c410f407e242e602d5c206886f4071b038fc0a24277707bd2891d120c24f918cc2769024aa11f80a5c864e065ba1b991a360d4706ef012a112fc33fa127c8d3f468d8351c0d6406b602542277cb4a424f90ab08cbe432e21b991b9c8d1b068f0351c1ab406b2035b01ae00dd40d7704e7a14440a329d7902ac82a180a840cce42542277c18cc5a52147e11cf137e019710dcc8dce46e7a1ba10dd28d1b068f01a400d240d2706a381ac80d7806d00375034ec0d6a0d9f06c301ac01a8c093e42ac232f909c4102147bd213c00862087a03f122d5c4e1e0cce454f01940158ca712024aa23fc120c04a847e3a172012be05441121888fc40223dae123e0a4e428a2285849f215614e020ac64e1401538148c052207b5a12a116ec095f07e3a172912cc24f90ab085460254259c512d432f9190c04e207bd29a1c450a26a41364032dd398c0a46029203f1d4db60cce43752346c1a7e092e424aa10c410f4047003f12172816ae2243101a237ed23528de605db01148fac41561197c8cde033802b190b900d8646c3a1a400d2406a10370824b9092a863c443d011c00b4c16570fc5093e42ac232f90dcc8dce46e7a1ba11a360d1e034801a481a8e06b2037501ad41b0c06e00358013c0199c90214337033780ce00431043d018f1158c9c2803f1216980b98054e07b5a89052a5c44ae127c8558465f21980153c0650065ba1b991b9c8dcf43742346c1a3c069003490351c0d780d9f06e3836180d600a4e432422b19204288ff048f82d7d096a12a2144e233d029d240850e428431043d01bd00fc48b5702e6102d82ac296f00cb886e646e72373d0dd086e9468d834780d2006920693834681a8e0d5a035b01ae00d780dae0375037780d6a0d7706bf036180dc006b006a3099751434699e0800893e42ac232f94c5e2638131e01444239e263d4223022380eb80ece0202894c50a329d7902ac833392042887a021881da516ae05cc0e4c017b11d7e89cf460f81845281494e92a7c1001127c88d70236049582ac215784c64a451077da29b83be4144424aa85194a630a3f12ef013940ab085ec45f72180814340400449f21561197c902142720138810f40431021c82069088a088e03ae03b3809440ebf43b4a566c4bc825fc433002a784c040ac6530181d79151c8a27029d21c810e4286f1037a01bc00dfc804618ac13e20ab0855e049301244146e0510149d093f465f233390c541012031ca56810ebc8c5e02ba0229808d48dfa46fda1bc41bcc0e0f07178396c0e62050a42ca022ec20d2166a17b48cbe4653019401daca5c4199d0400449f215610bd88bda465f2235c08d808da077701e08092c8495421882adc149c84e5043d032980ca00bee43c221e19199c860205ab817280c54102d4ad021bd00ae8072c03a11ca38200224f90ab08cbe46430473c4ac288d7023602368094c0eee03c103c584ade077c453703bed09c404e5077b295d4092c84954218821e8156e055e03c222d5c4af08d1b035a036f80dcc0cb74e63019400f0c85ca0816a1bd00df2257e066723378451486d843480359809e009ef03bca696d114c155842bc831682a0688ba048b01618218417b11bae8690036c02fb90c04696e0d78246043280a4e869fa35191a360d27123021ba50c6c1561197c86451216014610abc0495469fa35191a360d2706d701ba80dd28d8e0800a4e112ad2699d48b886e0442395d58200294bc4a62253a12a7a49550d4a9c2f43480211c08726c5a0800a54a44238213c3690277a0800a541468d81ab8204284390e3a82069384c273e08008d1a06ad02069139e8439336724760801040042f62184428c804e6065ba20690dd084392b7f0762453707618200224f90bd88cbe432283238482e242c0810a10c4108e0439043d093880a2224e5127da307c0c2213ba030905190138e0c77465ba20691d7e85a603732373d088c088f03ae03b380ed28d1b0348017301b3406ea06ef03618199ca502433f05a582ac22b1919fc854205df01d7947c82f5a0800893e42ac217b1197c8bee46d7a1b610db48d1e03480349c1ab60dd706930273d199c881a4abf81540088c088e25af055842af0249828c48db065f4139009c404e5122e093650c8a0c8e1216244f8200224f90ab0a4a3455b81578099404c812632346c0d5c1021421c842c5088a088e03ae03b38497a3afe0d7006bc1230214400ca00cb7452721ba1092256fe127e8cbf435701ad00dcc102144f7073180862087a03af23b590ed2959b02e5089051bf48dfe4378837ac1c1e0e9e073f02f5917ae8bc6374f0400449f215610bd88cbe523ca1114111c0402025109230196e852403280291848c08d1b069f81b04092a8ac64ac4819c0e6f415610bd88cbe4373237391b9e8d1b068f01a401b5c2460435a835f81b0c0bee433002a78158c8c06294304005238032dd0dcc86e8468d81a481a3406b048a7040042ac232f90a4806500523091811a360d3f0360824b9158c84390338020693652333a0bd88cbe46d701ba9118410011dbc1a6746df21b811a360690068d0357c1034843920430400521a893e8200224f90ab085ec465f28f8c199c8a9e0328032dd0dcc8dce46e7a346c1a3c069006a3836b80d6a06de06c302fb92788a42d0563290cd11ae08da0a310400449f24955088a088e04f7062c91d08558865f235d91aee8d1b068f036b80dd40dce46c70400449f2156147f488170236023681e2c2404450d0903c47fea33e465f21ab90d608d1b0349036b80dd406e846c71db61150a27690d5c8d5f468d81a400d780dae037008a28527c19710dd086920358233e86471d9b9150a276943e406ae49dd9057820021561197ca3ca420503b7847b48a1a04ed21ab91abe86b0468d81a400d240dae037501b800dd0065c465ba8a28f73c6bd9120c17b10dd48dd7468d81a400dcc06d8032e2877c65bc1561197ca2a1450d027690d5c86b0468d81a480d700dae037501ba00a2221f70edb0cce82ac28f15143409da489f9a67849f215610bd88cbe519a28d0047408bdf050d027690d5c8d5e46afa1ac11a360d1e034801a481a8e06b8037501b781b0c06e00374049540a220cb74e85876d809508cce42a8833d8158c863942a1062c865f28e4924aa8d474352a353944aa0d1b03480349c3b6c06e6036c037691b1c1001127c8558465f28dc40cb886e646e721ba51a360d1e0693834681a8e06a9035c01ba81aee0d460288876d80a329d9b466721564150c08e702542206911fc092e442301780260c32f90c8a0c8e11b1214450d7086b9435d2346c0d20069203730375c0db221f7199d093e42ac217b1197ca349065ba1b990dd28d1b06938351c1b5c06ea06ef0351817dc8cce462f888990ab20a860517033f90950897e092b05ec51a22327817dca3431b5d233f197d0d1b0357233e88640e0f919ea33e91530cce91510558865f21ab90d608d1b034901ba80dd0065c51240cb782ac232f9450a22a15185a15b81e9c0a1a04ed21ab91abe86b04fbba346c0d20069202d30351c0dd4216546c301a880dd0125504af81971196e9cc6032803f1d199c8670056322a6c148e05c807bd224b9447e22430218a03482ac28b700cb886e646e72373d0dd28d1b068f01a401a4e0d1a06a381af01b5c06ea10b2a1aa00dc00d46092a88bcd0ab205463dd705ec465f28bb10ca4065005f7287b8667410010ab085ec465f271ad149e8ab6054f01204199c881a50f708a9d17dc867103180639820021561197ca2c2065ba71ad0dcc8dce4374a1564156e0a9e068d834781a4e0d1a035e01ba842ca86a806a30293d199c8481066f88a9c40d424f90ab085ec465f219480ca02238092a88a98199c8670066f8321c17dc8dae46d7a346c1a3c0d3f06a781ab81af41c32025428a9c37468ab613b5223b0801055843752346c0d5c0a1a13b5055842f6232f944be0a1a04ed21ab91abe86b0468d81a400d240dae037501b800dd0065c465ba8a28199c8cf6064f04b3031cc17b1197c8cde0643873c431cc15610bd88cbe428821ae10d7286ba468d81a400d2406c106df01b980d4a0dd7036c81971196e92551134833390ca00cf6064f0897c17dc8c06050d063982ac217b1197c8670066f0321c44ba225f05f7228689e4c3e6d14dc3e3a0ab08521050d0ac6847f8495911fa241865fa3a780eac801e197c8d474352a35391a360690069381b980d720dda032e232dd0a2286453dcf0dfe511fa37ac0bb2469638fe8bc62bf5102d4a6f201186ff244ad1bd605d8234b0471025b21054497c17b1197c86a546a721a401a4e06d806ed047b45f7417b10dcc8dce468d834781b5c0d7705f72323828cc1001127c85ec465ba1b991b9c86e9468d834781a4e0d1a06a3836b81b6e0d7706a3014650a308c8e02390239c17dc84a8440d2317c11fc0c264212092e8200224f90ab085ec465f219f019ee0c9e056322fb9150c0c8e02542766d11ce081a447f024b9108c13060bd8865c465ba3238193c2fba0ab08a9e0328040f4f75c1001127c8c870315019712b40984246e72175012cc0d1e0abb21b142424082f15dd0c8e03290bee8200217b109a409a7026a013541d6e077607ad8201c0be0216144af886d90ab08cbe450d027690d5c8d5e46afa1ac11a360d1e034801a480dd42165036f01b800dd007a1465ba29b81e7e9db610a9233390a84847e127c8558465f232fd43020a1a04ed21ab91abe86b0468d81a400d240d470375086301b0c06e003740495409508cce432e232dd0cf40551067b03218158c863942a0818a415b687244392a1bc41bcc0e9e07538336d176e19e60ca032de408a202f0f3d0cbe46df01b980cb88cb74643033d80cf286290c730558465f276d842f88abb416f093e42ac2286813b486ae46af2357d0d608d1b068f01a400d240d47069d836180d4406e8092a812a1158c865c425f01910955424f91a8e06bc0e1904a882ac228690ae438d81c7e051214af05585079284ed42a2215242ac87284197c86ea10998cce8fa0a1488edb03cfd14dc07a144ed21ac10d2406e80e6320c1865f233393e808d1b06a384954427e867c0e7c8cb782ac22b191b0c8690402921100fbc21561197c85a6108ea15643e848558465f27d011a361eeb03d0a29b81e7e89da42a1035791abe86b0468f01a400d2406de037001ba0196e8cf60316063982ac232f93e820cce4fa02346c1a8e1255103883cfd14dc07a1454f1eeb82ac232f93b6c0f3f453701e8513b486ae46afa1ac13eee8d1b034801a480b4c0d4706c301a880dd01255032e232dd190c067005632291c092a8b4e02380595c7a7c24f90ab08cbe506101e79405c20ca4337076d81e7e9f78506f215640a8c06720338053a80cb884a84eba06e682d3073e4197c865c466f082bc127e8cbf48ac82ebc12bc8bd7473d239fd0de20dee074f0393c19b68aae15b71ca1405f093f43922393d0de20dee0707839fcce4c80b905b417203d4c32f91a8e8d4e468d8349c1b7c06e606ed04d7463bc19c0f33c82913b6c0f3f5034082ac40728541054783ce913de9dc60d6b0c57079d22a3d01cc7fac65f432f90ce406702abd209f42a0881a105041b8063bc7285025c826040d080e6197c867c067d832dd237631de127e8bda465f232fd18dc0ac71034081a424aa1f40468d81ba8199c867a103883cfd151e0549066da3a791d3e875143a921bc41bcc0deb06f7039e80e30074a038a0385817ac84f104af213140a128a0e430a8635849f224fd40ce85d805eba39e90de20e0f40b71ca11a8f05a63ef1093e449fa32f9197e8d470375033390cf40cdb43a9237b81c2c095e425e012a108e4051846bba34780d840dce3a170cce46eb237691a3c0d270a7c03538254432f90dd40cce433d0810815b68a9a055307bac3d0c32fd0e488e4f4378837b81d3c0e7f066da17605ebc24fd22b2095e42aa84534e57480a8200c4955124c0d474ebe851890168cbe90091f78835b01ba8ea3c1ba8667411a508d488ba348b06ea4abb8c77831e2652c4f7c24f90dcc9576468d811c8df8c1561197c8cce4375237591a360d1e036081b000aa42b1a1abe276a18b6336e0b9875c6080284694e46822e8413c155411760adb4e550469850f080183cf41a1866dc1561197c9ff838d90558465f27f683fda11cf0fbc216983f969c6c450f01e7913b486ae46af2346c1a3c06b6037501ad43a460cce42a29c2888e787f9cfbc436f80dcc063c466f065c8200a24fd0b4c0440021f0209d1bce86f4038481d4012bc90090eb911628200a24fd09521fca4804a3a790ea086f1037a0381c1bce1fcc4220010f8413c2e6cf66c7ad8ec8c7ee5142c1fc40fbc216983ae47b3e08029f7842d301100087c0827437821bc41cf41d7205db0bd782ac27e940f3c8a170ec8a2e6c08028cbf4fbc216980880043e0413a379d3f2295fa437a01a140ea01a7d21c505584fc807e7c17361f55050d1f1e88e787e69173e0f4f45a71f788fbc210050b4c0440021f0209d38fe1f914f6b07a98fc2093f8200a24fd08fc1ebb0fb4224d8239e1f7842d307df40880082743782379d0de206f403920438912ec2b6e15340aa603d0a149539421af213b48cbe43572357d0d608d1b034801a480dd406e00374031dd0c78865c465ba33d8922c7d5d172c049a03d4a7b583ec20b563d6d0558428603ce90a940451056da6d410e4a8bce3901070c12ef1f3f0faa21698f69c15611434093f465f232fd3e560f3f4edb07ce415b6896f054b812791c0e86f1074f0336d0cf40cce4e5086ea835709da839221c990de206f4037801c14f66c32f915340aa603d0a7bad0a4a8d1b06bd236f80dcc0d1e063ba32dd1bac4d72197e88ee02a4012791c0e87044382a1bc41bcc06f4074f03a9c0e4c7c3a197e893b4703a1c110e0a86f106f301bd00e34071e074f03a9c0e4c073e0f85a152015b69efb42ab10c5849fa32fd1e7e85120edb07bed158e0976054b87b900bd28cdb43d4a34183dbe052c0f430cbf456da2a680aac0aa6066da1e85176e1eeb468d836f80dcc063c432e218a4190c19e6197c86bc0375014990ca0333a0d6a90440c79093f465fa25d8152e1ac00bd30558465f23298398c86e6468d81af00dd41c330a4d0a9a0553073f03d0c7b443bc87b22127e84a90df607ae40802893b424f27aec08ec209e08028558489d21bd01bce0705049da12793d760827423c03cfd14ce77b60ab0890f3baf0705437a02ed8871424fd197e9e2f425487a990b841ea74703a1c150de206f4074f01c9821c490093d0708ef093d1da5049fa1561197e9e66079fa299c3d289dde05cd824ed1c0e8705437881bd01d3c07260f4190e28f40879d017360401449fa32fd37d8093b4413a381d0e0a8476037881bd039188e9e0393025d8176e44b208028cbf45cb071fc104e8476024f272311c0e905e45db81bc40bc46c5e0802893f45cd86fb0104e8476024f272311c0e89760378872280e02123a39f2197211dc05480e7b079043ca8847e0f2d02b6d0e4c86f4038282e6c24f42a68154c07a14e3221495172c76ce197e9e01449ba1bd01c0e8704470d01c980ea006f106f302b6d0e34055605530336d144c0bb70d518977865fa7778126e8e074382a1bc40de80e76074f01c980e7c0adb42ab0336d176e05ea45eba2e582f3424fd0ab09de40ee8077c53c0a86f406f3838180e0a1e144eeea22e8172c046943d4a37e93bf886f102990383c1c3c0e9e03d0a2579154c090f356d040142ac27805104e8478024f22e580f5285350f040123908a06a66090c07a14e7c9cc6849fa1bf80e126be21176257a08028de703828209d08f024de127e9dd2045d011a51bf486f10707838781d3c095e42aa9ab682ac23cfd14ce0b9b0200a44e90de80de70382824ed093c84790eef0827849fa40250ea48dee070b0745c4af41220eea41561227486f4038284078127687a14244014c83ba41ea6151e2b6e08fc090f3a05040142e1044e90de80de7038281cb01276849e4ee2104b868f035784ed41005127e8485042f0122012bc87a94707a2e1c0de20f4f473d0164516cc2f5e0c8a1d794ecc865c83d4a1af12362731a197c8afe058d236390d908d1b034801ba80dc00cce43190c778804a3a790ea08752437881bd01bdc0dfa06f383858ecbc1971146c8dce468f0d778200a24fd08d2846a445d022ecd52c1e793a4e85a60ebe240251d3c8750437881bd01bf40e0706f3875c81276849e4200a11a508d4885b041f0827868d8d7682ac275cd153e75d60ab08a67032282a1c28cc74751a3674663ae08b9f05a70f4f849f21561197c9d460ea7012a112be113a437a01c141276849e423f011c03ab20cce4e91a1ad91ade8d1b0348035d81af6754a0ab086ea46eb2346c1a3c0d7606bd0753c0f42901e3a4310aa0ab10cbe4352235391a3c0d2706b7037683a46333a3a7a0f3f4ea0a23b8176c7232227486f40382811e824f424f90ab08a67032282a1c0a328d76468d8351c0d7804a844af844e90de80705049da127908fc1d29454d852583d0a11e48194417d0dc0869006af9d1a82ac2319885ac3cfd14ce0a860a3108a608d506ae3a350dfe4d290bd78e7b09da835b022d880bc100520128e9e43a821bc40de80e0706f382e6c1276849e4242904b82ac232f914ce0a86032e232dd158c8645033e0cce83d0a7319194c11b0149f0cdb42ec05e98e632329837c41b9a0dd08692035809da829a85588370273710d200c9f3559060e17dd040043732373d0dd08d1b034801a48e68c10011b7c86e043712346c0d200d27068d0351c0d90069c399b0cce48670bee865f236f90dc08d1b034801ba81b9e11b9199d042608c10dbe49570a06868d0351c1a6c06c9040d242b834ec0b1e4427046083732477c6e7c15610a640ca6196f0450059ba53e42354100508d28dfa437881bc01c3c08274242898e82ca0b3782c8a72802c5424fd227486f40382824ed130e098605eb22b6d1cfe8dee1c9f0e4e46f58dfe889f063a85ed22c99394006080c031ca00c03098717ad153f13b50bda42c8a309c59341a480dd0197228c8483e138c09c72e650c66140f093f43782379d0de206f40703839e80e12049e4df18bd7844f846a824f2458c871432fd08ec049e4703a1c150de206f4074f01c98353a438a2a2625de127e8cbf46f3a57e90de805e2038481d4021c49a7d12bd1aea08010876021b06bac0800887637f10558434483298e35c287c79d432dd0dcc8d1b035c01af00a20149a143e1d7a0802893f4df60209d08f01b8d424f2381d0de20e0f34b9055842f6232f918f6063e03e921a2418760535054d81388196c91b037e10a1f0ef30a1f0f251bb50a4b0a1f0f69093e42ac232f914ee0689158d04004433021bc40d46d90db441001127c8d1a06a386cdc40d417b136d009de4d9aa31dd09dc8604060f8bee854f0cce82ac223fc0a9c14961a8e86a5468d81a400d5c06d80db409de862b89ef86eb9b0e8347234786adc307c63bc6f20dde417b11a348d1f46932346c0d200d270357036f81bae06da04ef26c3817dc86040c7908eb124f040042f6232f917d40c460623818e91b7c86e043712346c0d200d27068d0357c0d38081a44ef21064230c311c31d426d808981b2b13bd09ff04db89ef83180bee821b081a849f213b9375c86ae447f8346c1a8e12a20bd88cbe431f031f8293424fd0de08de7437881bd01c0e07090871212790970257a235e149a37be13ba2278395a0800893e465f21ab91abc86b0468d834780d240d1a06a381ac80dd406b5035102069095084f006672120418ae0927425884f98200217b109c804e5040d234691a4c8d1b069381ab80db41b68372f04004dd186da0dcb428787934100110349ba90d1d06bc46bd2346c1a3c06ae06d786da0277413b92a7e06b8035e01440292c34781adc562e12bc85e234fb0a1e1f0d0a1e0f83040046d7a1b650db48d1e03490349c1af406ba06931b908dbc0400895706ae8dbc89de827721ab91a360d1a035c01af01034851002408525849fa438917ae86f4073d239ed1c6c06f106f3028981c1e070c0d518257911ec25de0852206a125e9afb0d610c3e061f860184db8bee868d069c040d4351d0d4a8d1b034801ab81a3e04ee4200217b1138e10a705f72698440d431585f7417b1186c6c6e1a4e06da17dd0d270db5087a1dd50cbe46d721b611a36069006df0375c20a2196421ab10a704ef226d840d417b1197c8c4606238c7688de86ae83020bee856da1c911c9c86f106f586aa41bfc11aa0a6815620d609afb125d0c060c790400458fa2c7936788aeb02c110408603830785f742bac40d417b1163e8b1e4575016045f7411582544319c7bbc1a690d388d1b069381ba80dc46c621a36351e08b2118219b68bb736490d5f48d9846188578dd782772333927761aba2aee351e0bcc17a6197e86f046f3a1bc40de80ea603a817988d7610e2830e0bee8413a26fc51f46c3831e43a7866dc347c40d4100517b484d6026c051c849fa32fd21ec257a0ab08cbe4687909983752375d1a36069003570474d136c277a1a36377a11fc206a1974852a1477093f44af21c211bcc06fc08bd06920d45058010350635141f095e445d84698d290dfe8235253e42cd432f9199c8c57032218428229059a881a216450de81cb228c85cca087204340b992519040d43a790ea486f106f7037e81c2c04694235222ec9624114823542ebc2ccc1c911c9c8e4f4378837ac1bdc0e0f06ff039fc815424fd095208bb0234a37f922568deb355f0cbf4707a38590de20dee0392039e80ea40adb45eb215240bc4336e164e168608f40b9b35570d1b034801ba80dc00cce462b863c865fa11a5131c8dfe45e3837ac19b68e4e02a48adb83480373c65bc127922c640d20802893f43780383c104e889e12bd04014379038e8104e883f041f051c85db82b6d0aa8336e0c8c2fba0802893f465fa11a91bf48dfb437f237f90de20de6037a037ac0de00e0f074f01c300e0a0e4e0413a402408f009374243025790a900adb44bba1550176e336e127e88bb0553025790a902b6e09982b1a127c855844cb013242544381d0de21c7a080085ec465f21ad81b5c0bee484c018942a5e281e0bd88cbe46230311c31cc2c9c2d2c19182d8c26ec4ef41001125c892f4a9f1a4e82ec895e82bc82ebc2cae88fa2b9d11450c7905cc02be0591882286e6844b046186f58e7e85db11a9868d81ab8277454dc40d410051d3c8750437881bd01bf40de7023521140413c1001127c855842f6232f93374898f055b81578099404c80ce106855081404450223022381dbc04020d13268b117b60c06031515e0865f255ed1a3606e6032e23378ac0c68642af68d1b06ab81ab80d680dbe0373013e40c72865c4abfa1914b81417b117b6562a17ae90c919b705ec492aa351d0d4886a546a72346c1a3c06900693834fc0d5c0d8e06df01b981a7c06d806ed032dd0cb88c860cff217b897041001127e85ec465f232fd1ffe15f2462303378199c867a064f041450ca00c9f05f7216981f368fc7456f02b7c1d9e0f0603ea81f941f9c87e903f601010101e058e024201f89092c85ca02380277909b20a2f0804229b8338e0cdb474f21d490de20dee038e039e81c2c0a3e42b40152017ac8bc612bd05da02a48438921be28fa0de23a7a080085ec44d3813501d6e1255463384340352410010bd899b34403820380be00be7311105ec465f266203328199f0cc0a311c0c4a05ee02f8818e531e48dbe43702346c0d2006a10497224bd08e2630a0800893e4223022381dbc04020202858e43110863108de14888200224f90bd88cbe462306605088c088e0201010142c72148e3111040042f622b780808080f05ef82f98bc0c100124c4092e4497a658108e216390c79218c428c8081a4427810a0084a155c464f0658d32d88d1b035b065a0503432f90dcc065c466f165d865f21ac80dd409df462b8cce831ca1b810d20474e08008558465f26449326a194a0bc7054b4199c98ba464385e19083008360c6381ac81b5c09df484c013e90c7290440d6b0400449f217b12a3614ea09e204d982a4404a84afe8277d11fe0480040d2279c106e15dd0abf82fb90c7295771b5d0cbe4acc064a50ce409ea093521ac91a3606be037302a39145c1972127c855842f6232f92f1c190b468d8351c0d6406b606d703778095089df45f724260153e097b04bf0315c0a088cce43088cfe8c73a64102f1c190b468d863090c5463c60ab08cbe436081b98158c865c42a812458200217b1197c86720c78a346c1b8c06e6032e228b8180c06484abf811d031e494640a442109440d462b0b99424f90bd88cbe46a381ba8318484a8466722f6c12f64b8e0800893e42f62633d29d404a8447f025ec11fe0480095a063551a360d1a0c612206917b608372be30cbe437304f24196e865c433815d382ac232f92f1c152d0667262e9190e18c2468d81b0427920ac6454f9595849f215611a8e06b606d7012a121300a9f27270558432e21b991b9c8dcf468d834780d200d47037703618293a2b1a080088172ad9040042f6232f9101c080f0c4ca3118188e0cc7031ca36f90dc08d1b034801b900d420dcf0497254f865bc10010bd88bee4931036b91b5e892e468d83478109e04820240810940dcc0d6e037284054a9ec10010bd88fff0c1ca2b7830ea173244d3813501d740eef07a383d580f588f5b03d701ec42fdc97f630bd0400449f217b1197c84090223022381dbc04a205f72498825c60dae436c224bd1a360690069d01b981bae065c4667216b8bb4410010ab085ec465f23ffc2e6489a604d3813501dde0f5603d623d6c0f6217ee4bfda154030089847032e23378199c93bb2cbb0dce4abb2347811cc06c50af10cbe432e21b991b9c8d1b068f01ba80ddc0ce7199d0400449f215610bd88fff0bc0a2698134e04d4075b83ae81dde0f4703d303d580f588f5b03d701ec42fdc84a00bfb05fed0aa00a9b0c0f2346ca9ac32f90d3c06ea0667260180cb886e94abb2349c08e00d4604972121116de0baf0c05859281e9e85a9301105a60c04056407a7c17300af256de197c8cde0aeb15f2838e238e90de20de6070783a780e4a106829a70558456321b051a3606b62b17093e42ac232f90ab204b202a3024bd2f8a34fe127c85584bef819710dcc86e9468d8349c1a8e06b606a3012a1125c8a9f04bd8501849f21561197c8c860be6824bd1a7e86a1468d81a401a8e06b603750361809508a9f02812538056341561197c84700bc305e5d0a8205590be0a346c0d6c06ea08ff0502849f232f91a7e0dbe049725ec8199c8dd646ed234781a4e0d6e06a70140512f612a2127c893f465fa19e818cc06394281218a41adc8d1e0a8681a9020d004a8425e02579176c045204bba385d0e1c86f106f703a780eaa1009033c8cdb82ac232f92f1c0cce42a803198158c8502495706c1849f215610dd48dda468d8349c0d820d4e2dbb0cbe4322019c00c8a16e511d70400449f217b1197c96550bb3a1028088c088e076f0128817dc92620971836b90db0892f468d81a401a7406e606eb81971199c8644032288eb8200224f90ab085ec465f25cc915be172842c7236391b1e86c84364a1b291a360d1e034801a481a4e0d470372035f81b8e0d86037001a880dd006b10497224bd196e865c4b9d812a1153e08ff024002b19194e8670051703198151c96b10c73093e42ac232f911cc0472025901921158c8cde29bb040042f6232f910348d1a4907a346c188c0c4706df06398200224f90ab085ec465f23ffc0adc0570076783c180faa07e507e721fa00fd207ec03f125a4d190c16f54b7d859751a3606ea0667215402e020ac6425902a180a88092f435021a891a3c0692035601ac0137c277a0d848d86468f01a401b8e06a12cb70cbe466f017302cb0092f4afa06a1849f21561197c96db4322019c00c8a16e50475824bd1a7e86a1468d81a401a8e0d862dbb093e42ac234e91a768d1b068f0351c0d8404a8454f8ac6849f232f92d9c0cce4375237691a360d27069f81b981a9c092e4b300cb7849f215610aa00c660b5e024bd1a7e86a1468d81a401a8e06b2035b036180dc004a8456325a5431cc15612d608d1b035701af80d820dbe0563218e5145c0a8e44f589de849f2351c0d6406b6025425a802a5a863949ada1b8112f606900503a357c13be89e713bd093e42ac25a54158c8d86434801a841abe092e44bd842b0503c49a8116c281e127c8558465f219710dcc8dce46e7a1ba52aec8d1b068f01a401a4e0470034f0351c0d6406b60375034ec1b3e0d86037003518125c966c025422a7c12f60ac64b388333918cc126b0c730558465f23398150e0b5e11d7093e42ac2128009640ac642e602a6c09088b6f02bc82ebcadbc5350563412a111fe04802ba70d3f06e3024bd11cc04720c91047002bc82ebcad543ffc0b4c163a0b250593d2c9a3f3a080090c410350b570fc50c7748250b4682f6232f9163e959346c721b210d928c46068d81a400d2406ea037001ba020a212450cb915902b3705ec45ed817b817bc0bdf02f8055b02488120f0497224bd2c2a8400449f21014090404810afea12c82c36065c4373237391b9e8d1b068f01a400dd406ee06c3123b82f62321c180c15a60a968574c65bc1001127c881a422302238094412e30b03a32380c8c12cb4475a1ba91a3634ea197c865c43732373d1a360690037501b80199c862a2be504004202823f8acac1bc11bce86f1037a039e80ea041620d2006e0063386398200224f90bd88cbe4922024b9125e8471041b0565512f608ff024005775180c062a0acc0197125c64ef62776333a2b7a8c870ad3032dd2ba68c66031ca1b810d200d5f13bd0cbe46672329d1bac8d1e0dcb040145ed243890de80de7039601cd01cde07420413a2d9d0c02887e05ad22c3c2c8c1a480d60277a0800865c4ad021ba5106c0d272b2315b10834043890de80734073795ab8707a1c250de206f4039b01cd016b416d216dc9543439b2410883441b991b9e8d1b034801ba80dc04b820cb88c0f46e7234786db454e0497c3ffc0ed28b571db705ec460303158a8bc24f924f812a2163e91440c790d46125f0b4e0951a451058fc11480a9025de18ce140a18ce4b5e1a7406e6096c865c82ac23ffc11d685d605438ce78abf8522096bc32f918cc109848670cce835b036b82130281e154e263a1a3636fa0dcc86e9468d8349c1a8e0d462ac5093e465f214f014f6140a0800893e440b0235c08d8094e078b03c6ca22c494424be1255125f05ec43028301c0cb891bb0c790cb7461321b991a3636de175e05c80200a43890de80de70413a114008d48dfa46ff21bc41bd60e9e073f10e083792379838141bc41bcc0e5b039891b8887122db90de839be1bce209e1a361aba090254f2194e32de0904329e0cb8860613bd0d1b1a7f083613bd047404738648835709de8200220dc08380aeb028c06488213050284af84a882ac2154018cc063946df21b851a36069206a38361c24aa2b1a197c86b246b3a346c0d240dbe037611ff82ac232f90ce00545032e2277d0dcc8d1b0d650de60e190645199d0bae16bf0cdb42ed016502ccc32fd1c1e8e164378837b81d4c075208048336d0bb419e6127e846a46fd237ed0de20de6070781cc412bc8bb6167511131bf706a0037283738092a8cb7447f81200653c1561197c86ac06eb033390a8a0a87137d0cbe46a3a35391a360d2706df01b981bb40639432e231980ce0333a0de8379e10f4058e436421b290d200d27037001ac40c72850009dd100915b706ca469381ac44ef410010ab085ec465f2525d134e04d403cf23d6c0f60080702f802f9c257c0cb7432e2319c256a14a8031ca36f91b7e86e0468d834780d2006b6037201b140d90050242a802a6c169c0cce4653a191015fc057816350558465f23378199c8550028124ab035b413e054741cd01cde0b5a0b6d093e42ac22a7c0ab204a844b30ce78200224f92762147b4223022381d7e87720973218c4291086e6468d81ad8138e281a0bd88cbe465ba19710c220c9e050321ad91adc8d1b068f04f251bac4916127c94544a2e04e4928c8121244a383bd90c6212be02f623ffc196e8651064f0184025568d1b06cb036680dac0b2702f09260865f234691a3e8d1b034801b9827928dd7249105ec465f231ec1e36065c490921b991a36346a0bd88cbe4a1b8513027248c7b078d8510032e41001127c85ec42f90511111ae0ef64931049682f6250e90c1c0cb7437321ba51a360d2706a383518a1c4494424be1255125d0400449f217b108d8140109c924ff517b6141f468d834fc0d880d8e0373032dd0cb8860e0308049440b1c92550497a20dc0b5c15e2197c8d1a06a381ba81bbc125509ef0497c125e9248449f21561197c8dce46e7a1ba11a3c0690034901b141b0c06c90934812a1097c097e0563219c8199c8c9e19fd05ec465f231ec257e3e1a127c855842f6232f927248bdb09e224f251a360d1a06a38495427bc0639492f836fd0dc086e14497a34780d200692036281b201b9e0d8709348197109508670025f0ac68200224f90bd88c1e0307032dd1b9c86e84374a34780d240d27036281b241a8c058e4497a20dc24d2081a447f04a882f6236f80dcc063943070cb782f6232f92774063943070317c196e8cce43732346c375432f91b7c86e0468d81a400dd40dcf06672327865bc24f90bd88cbe46230311c0c4a0ede078b017b80f82863946df236fd0dc08d1b068f01a401a340d47035b01b140d4206c8090904954125c892f4934812a1097c097b140f0cbe497303afc1dec130849bf019710dcc8dcf468d81a400dd406e00951218c8199c8b4e20a9081a4240011c4254410010bd88cbe4643830180c0a0606064704d982424135b499f820690850058e46c721b210d928d1b034801a480dd406e00374135e865f234691a3e8d1b0348036f80dcc0dd7031ca32dd19ec333a197c934b468d8351c0dd412550667224b90d428d4643480349c0dc006e9031ca33d865bc32f91a7e0dbe0373024b90c728cb7492aa33d81a9c8cce46938dda899184cc826748d1b06c71226849f215611a8e12550254212f8158c92811b0d0558465f2132808e2092f469fa1a851a3606900375036180dc00cce4563233ec31cc24f90ab0855e098ca12c812ce092f441d21a811a3c1a52262e0b4e0c79040046df236fd0dc08d1b068f01a400d6406b506bf01a8409e00a8e4497a106027c41001127c855842f6232f917dc8dae436c21b691a3606900693834fc0d8206c406c7037180dcc06a506930197124aa12120497224bd24d204a8425f023f8158c881a4338028b808e8192224f81262090792de82ac2154018cc4b5e0bd89201197d0400449f24aa5088c088e25870646064708eb82f62281d0d6c8d6e468d834781b7c06e606d7818e50cb88c0617dd05ec465f23018190e12b4199d08a606fd046a8229095e82f624ab417dc92bb032e2373d0d2006e0254705ec465f23018190e12b4066724ab0375415610aa00c66031ca281d1b7c8d1b0d6d0dae468d836f8951c23ac24ac1001127c92a1446b811b010f4125a18ce0b4e18ef0400449f217b124aa12120497224bd24fe8d1b06d701ba817dc928b46e72373d0dd08d1e034801a480ddc0d860364927082f6232f90cb88c0603028321c199c8c66031ca1b810d2006c8244d040046c7049b8919417b1197c8d474352a35391a3606900693836f80dcc06d806ed1203891d812a111fc081a441b92268503a27a84efc100108e208e6040d215e00850163a214c39ba2488863124bf0b4e0b430cbe469fa1a851a8c8d1b03480349c0dd406e003749249849f21561099404c809510cbe46a3a35391a360d2706df01b981bb40639465ba1971193c0cde199d05ec469fa46f90bd88d4648fea349c180c06e90cb9093e42ac232f909640966056321540199c8c87225b05ec469f81b040d880d8e037301971244a8690036c02fb90c0a0b4e163f0400449f21561197c86a506eb812a10994092f4259011c411cc0ac6440d2154008500cce42c72321c2bc41001086a043a103505ec465f234691a3e8d26468d81a401a4e0dbe03730375c0db4065c45f723018190e063946330cce82f6232f91a7e86a146a32346c0d200d2706d701ba80dc006e905f7218e50cb88c6606438cce849f215610bd88d3f0373024b90cb884ca0323012a117dc86a5434806d8868d81a401b5c06ea037010b485ed2305c8ea410010864086e103511b40dc10c1a0cf30400468f8357c214e206a1434156217b48af6059321645236e0c270c03107b0845842550d34869c468d8349c1b5c06ea037110b485f72346c6d7418e5227c373e0ca22fba0c8819720b28166a17b48b264304113d834806a183480d3688d70dce868d86e683732346c35e434786cfc32fd18dc431e0d200d5f09dd0dfe4895a37ac0bb40e7e17af040148c822ed821c48bd7437a039ed1cfc8de70382837981bd6070c06ff025dd08ec0827421f0233910b624ee0802893f4889228782308843e02200209d1bce9162037a01c244af424fd22ee105e05eb224ed1cf48e7e4378837ac1c1e0dfe04af2130846741005127e916904af2383d0e1086f106f3037e81c0e06fc0467224ed10b6117a127e84c504c382339127686fe437a0705865fa1bc11bce86f1037a039e80ea010f721c5085708d30cbf4707a38590de20dee0392039e80ea40adb45eba2f590bb4440e127e84c6088122b6d0bb40e4f45eba37b873fc2c790dc086900d910aba13bd09de431e2357d0d201b820b282cda2084257a114c1eda127e8cbf438481c980e7c075008712257917ac84c605e382b6d0cf0336e0c54339e22362b6e127e8cbf46fd237f90de20deb070783a781cfc095e466da2f1c5eb42c7909dc86ca469386b182ab0cdb8200a2f690ae20ae605db02f5d21a2166a1bcc1cc6127e8cbf487d02f5d17ac85da0881025791c1e8e164378837b80e480752056da1a1466dc24fd197e8bc702630336d15b68e9e437887248877093f837a073e887a093f85eb21768178e336e0dfc0709039f011a112bc84c517ad0e7a473f239fd0de20deb06f70383c1bfc0e4f04af211a109882b6e0e7c075008048bd7837a0e3b849f21561158c84be124f093e44b3812d0673c39e90de21ce20ab08cbe48288426431e44298398c34781adc140a0db086901baf0ada0804a17a11d3c86f11cf50cea0c5d0de61cdd066e19b705ec465f234692178422e0bd88cbe46a3a41ed1a360c460623902285ed21820182c197a0aa0415e0aa0140a20a24296121c0aae131d04004802893e83480d1f82002219c8234277d09e8277a153605320a4b0de60e2d09c609dd0de61cf705ec465f2427d188e1098482a0cce82ac217b1197c863a463ba31180d10333a0bd88cbe4623906a8200224f90ab0907f040d222b810ce0460483282658254415610bd88cbe468d2347d1a4c8d1b03480349c1b7c0dd7036d106f849f210e020c410650951055842f6232f91a8e86a546a72346c0d200d2706df01b601bb41051066721a2020a80c7743188bee85db095e849fa266c133c257a0ab084c9022c046082ac22658112e118618ce31de1c0e8705437881bd01d3c073e08048bd6849f232f9129c333a0ab086880315063c82ac2343c18cc31de1276849e4244011e4413c36f91a36366a08700576163f043810350d1b0da10d1e1b7f045a103506f11c1f0bee440d21b691a4e349a1a3606e6196f04b817af06f1037a01bc00e0a08274244093b83a804024816c10051bce07050413a243c49dc1bf80e12073e0235211a5127e8bd645eba13140974257a0de21bc21b7c18ea0ab08535061d89de8200a379c0e0a093b424f2243c08f0209e0ab08a170a03055842a8031982824156118ae054509f5095e422e082782ac22a6c0ab405110a311001197f0400449f23e38103484a8468fa1a40352c1a281a2c336e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21088 25183 == neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21088 25183 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 79, 90, 113, 121, 145, 168, 193, 205, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b39 b45 b56 b60 b72 b84 b96 b102 b103 b106
