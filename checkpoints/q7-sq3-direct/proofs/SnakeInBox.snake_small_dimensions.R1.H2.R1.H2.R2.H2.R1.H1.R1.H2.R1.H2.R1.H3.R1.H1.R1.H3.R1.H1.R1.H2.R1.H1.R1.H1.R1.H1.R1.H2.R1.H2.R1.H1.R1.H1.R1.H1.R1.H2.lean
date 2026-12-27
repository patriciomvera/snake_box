import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))))) (.fork (.fork (.fork (.fork (leaf 114910844559501) (leaf 114909770817673)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 122108149311589196837830788)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017)))) (.fork (.fork (leaf 119309428007061) (leaf 119309428007049)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125)))) (.fork (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 30239992635415))) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 117111478853765) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 57729796874311) (leaf 44535120453641))) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 51132458688525) (.fork (leaf 51132727140421) (leaf 59928820162629))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232238784587)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327672045589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 142661511833270045606740120) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 141302345441489) (.fork (leaf 123709622460577) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807751488355205487591464))) (.fork (leaf 108807751488355205353373736) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 149311710749391465442230446))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507057660081))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 151729562420147570182111414)) (.fork (leaf 136905775554777) (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971)))) (.fork (.fork (leaf 16846315755) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4243773) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211067) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4522457)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1532043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))) (.fork (leaf 11677425710) (.fork (leaf 13087653934) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 13825957966)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff98d59153e055008baac091c08a89aa23858f8f90ffc6356454f8154022eab0247022a26a88e165c0f38e362cc2bf435fb8b604632f428c81538153c604545ad98d28c5cf5d8e1ffc62ca04d502918c67a07f8072781d680f0c0f8607d303f6ca6be1dba0ffc1f02319c3703cc02a1dc21ffe62ca0398039981cde073903a08389ca6be1cca0ffc0ffe07ff98180c59462cc316718b980e600e66073781ce00e720e7a073d81cf90e8087410713981a43e1ce06a45970173816b60e767174226a80b6c073269afa15140a7c0541028e028d80b640736473721cf1a6e4842809fc210a811f41c7f493a01971197c8daa46d5a1b591b5c8cba065f835980d680d6b06b7033980ce00dff0388837381c3c50e842980297c0930a3664250ae51b166144ff037d8b30c59c62df2bb1b81a4b81e6070c0d507fe07ff18180c59462cc3167026a8c590855104af0256c12ac04ac0228981791fde8b5bc46f0ffe2e0f0eb687ff181b878743ff8bf921fe61ffc606029699811516b6628a4214010e010dc13b44359235a91ade8d6606b581ae01b7e0dcb070d01c401b2e070209b418a75b81e07f8072781d680f0c0f8607d303f6c0fdc076e69afa1470146c07b243dc38a7809308530c40b0491bfa107fe07ff03fe80e58075e03c483e3c0fac07f207f7a1dc11f7ed35f4f87216c80a8a053e02a094dc87ebc1ff81ffc606030ec18898c49c892b024b189801ff4072c03af01e241f1e07d603f903fbd0ee0e1ff69afa7c39333485b20255014f80a82051c051b03f5d1ece87ba45bf81178a6e4853909fc265800cb8a366465d0221c19ccf29a1ffc60602e0781fe01c9e075a03c303e181f4c0fdb03b734d7d0a380a3603d921ee123600539a49d07fe30301811516b66226311b83fe80e58075e03c483e3c0f9007d603f903f980ee0d35f424c21470146c06ca47b3a72043dd43ff8c0c05c0f03fc0393c0eb4078607c303e1c1f4c0fdb03f701db9a6be8498451b049d03dc43ff8c0c00926049381264c3fedc0f03fc0393c0eb4078607c303e981fb6076e69afa1470146c07b243dc214c0a3661c7f46d5236ad0dac8d66035a035ac1bfe06e00388837380aa48628031a2cedd0a28093b270d07fe07ff181801ff4072c03af01e241f1e07d603f903fbd0ee0d35f4f87266690b640545029f015040a380a3607eba3d9d0f74d3724e3fa4fe10854042c06d521b591976901146b3035ac0cbc06ca06e7033ae8ecc1ff81ffc61d307f7a16db03543ff8c0c05c0f02cb03e1c0fdc52d32e05a16d0c34e86b246b3a35a91ade8d66035a035ac0d700d7706bd81b040d8c0daa06e5838380d8806e403830365c0e0409be426f38244c36060ed09310af70248986a0c3520486446ba25f8c854252ccc84659c200c1005c0c061144248985880824e18d46bda35f91afe86c046b3035ac1adc06b806ff8363c0dac070e06e781c28137c883704c30121912978616c2d6040170c2012190d908d6e06d70659c4df585a82a94100518dee06004a5822990834083604df265701b548dab436b236b90aa48d66035a035ac1adc0dff070301c201c3c616a4305032582f756e3c200c2e9d18dee06005e3a6698192c061945f586348200b8180101e08ea30aa01219c29892743044014e409a208d76ca0a3598360d81801b1c8d8f4ce581ad01ad606bc06bf195db0a221af91afc86b406b581b080dac609c11af08a67099813791b548dab46b301ad01b7606bc036101b800a04195d446ba663c14be06280a1360603091026f91b548dab46b301ad01b761966435e01b080dc005020caea235d14be062a0a130af730301845d1acc196642610130011ae844946c3235ac6bd435dc0d82198f11af04017030183f4093086ca46cb249d01acc06b4036081b181b5406c404df21379c138610144078109492bc1005c0c00412423ce09db03018301c1cc86c646c7a1b2133b60d6606b5835b81b0e0dc706bf037381b5c04de7075011e4233a229a133e08a6424f182882a941005c0c060ce46bda35f91afe91b006b3035ac1adc0d8706e381b581b9e04de706921094133e04867051110a8200b818008248479247f60c27050013791b5486d646b3035ac1b5e06dc06e3837fc1b9d82be0802e06032f104017030026f932b80daa436b236b91acc0d6b06b7036bc0db80dc706ff835f80d9019a570301828032e48476045322238127c049e027081549c14484f6461758828637a190853d4100532e20425090d0837090d0af73030026f909bc84c204bf0130432cc8d6606bb835ecc8542e9d18dee060026902678178e85ec030ca190830b5818023601c7f4801836ad0dac86b406b581af01b3606e006e7181d50a60170f0465815490940c7f1090d6060024c214e432de196032bb4b3302db4c1983ff03ffc0f14dc0f1ccf0cb6c08b0fff3030015440a9c0a9f04af15fa11cfe0b9ec0bd0ffe300a0fa783ff03ffcc0a2dfc90f872257812ae095a05878399c0e700e7b24da074083ff03ff81ffe0fef43fc83c381f0e07ee039f2165812ac04ac936907fe07ff180dc1fdc0fef43fc83ad81e1c0f8707d381fb8604857634523dc0b83ff17034b83c5fc9300a180410a320a9b2bf435fb83e0460296e0783f9b012c3ffcb8b80732506b513f83ff1703c33348ffa039601d780f12078a07c781f200fac07fa300a81dc1148c5edc0f310a47966707fe07ff83eb9b81e1cea0ffc0fff30048399c0e700e7b073fdfc283ff1703c1ff4072c03af01e240f140f8f03e401f580fe40fe603fd03fd8bf94dfef03b832ccd135409fb09da210e01ade8fbf435c01c0afc341ff808f4086e0437841c10f308fbf4359235a9bde2851a051b835981ad6054403dd23d9d0d8c0dbf06e581bf01b2e5de42f36a3f5d164e05592fe797f411196053094df053190ff07fe027e027d81e8edb461ead5f7bbf8b07fe07ff83fedb81e1d0a0ffc0fff2fe09702c3a041ff8b81e0ffa039601d780f120f8f03eb01fc80ee0cb3344d5027ecafd0999a6fd017eb4093086ca4e1f0d9783ff070a8386e853903dd228d83882d35f4387216c01ad60fd746fdd9c48248810050ffc5f8746b3035ec1b540dcb037e0386809bc89be431b231ad35208700438121ad00d7006e406b7970e8082484c12dd80f6786ff96ebd174e87fe028e028d81ece87ba68d9818d918d6862a676707fe023d17171b81e0ffa07fd81cb00ebc078903c503e3c0fac0fae03f901fe8be588491024c9711d164c1f0e459586669beae1f066fa737bc55f5489ae051b81a891ece8cba2ef201a38961e3f5e13f61a8d0244a12210938171646b301ac80df57146091487fe0f8337bc50a340a3703dd23d9d331085302ef20363d1fae8d6b02ac837380ac205ae02b9364180d1c8d1e4248232e80cbc05c6034b035680cd4069c0353121081eac89f65c2107fe2f8e95f4122eadef1428d028dc0f748f676f8f8126111d64744091106ca46b35b1283ff02c983e1c8b2f0ccd37c051acc06c606d5012250910deff024c2365d1ad60d6a2f85045d4b8621e62080287fe2f6e21468146e07ba47b3a11d8119c104a0d94049843ff01584bde8dedc451b83d9dbbc80fd742ac816b85f388bee0ffc11750d4287988637a1ff8bdb80fbf650aa666810de0550054d97b84876605d242e8b285d0d92864ab18106ca46cba35981ad6070187e107fe056b979a95f548cb60351235290a480cba0663019e40d0c068e0331064a0bcf010702f5b21244bd860fd7658787c380fccca3eb8810ba745c301198b3b6048942e921b1934ba8b2b06b302edc0df418b0bb510c6f43ff17a70afd09f0e459592c3c1faede9e024c21b291b2c8d66035a01b180df80e1a06fb0122518d686366ed422d1c19542e7e349c1bee84d307fe054b813f013ec0f4747ab37a151acc06ca024c37a25961e0fd76ef2175851ece88eb025b161e43dd41ff83e1c07e642e51ce083ff01b181c340489431b211700c42358b07b3ad97c1faedb1265879f0e83ff01ac91ad48d6606b581bf01c340d97031b379b5961f46d20ffc1f0e199087e683ff177701ece8521065b01ff8bbc80fd742ac978f10850042e083821ac91ace8d6a46b301ad01ad606c6036d036fc1b9606fc03620365c0db005ae2f21a1244119605300487a11e5330c0552427e0114866428f2e093084a1113422cac08a4089f2e94a36b8200210050ffc5e021e5b212213310045c0467011b00b5c22fb024c21b291b2e8d6606b5835dc1af60dcb06b5010491074047603dd3782109f80a5f2bf421549114c8b260f87214d008820561090da1a391a3c8cba032f019701a0e06880332064a0101c89ff0415a144109740c5e324d07fe057b83d1d089241182ef288a78363236391b1e8d66035a035ac0d940d9b02d708bec093088cb0298177b4afd09f0e490db046046cc888e083684a083ff027bc09f809f607a3a3d5982305c60490d9f0e82341777420e004894364a1ae01c3ed97e8d1e1aca140c0cb6029217485bac05da72bf422cacbb8a84660244a1b191b1c8d8f46b301ad01ad606f40375037b81afc0b360cb85d44aed8b76d4091086c646c72363d1acc06b406b581bd00d780dee06bf037381bf65c1ab3890c6f4253023a8129671be18de84984365236591acc06b4037e037d80c8405ccb38907fe04f782a6809f809f607a3a3d59096c41182eb817658093086ca46b301b180910846cbb1f046605c301225b3b605d246c721142233410050ffc0af7024c21b291b2e8d6606b5835dc1af606c606b501225119e04124224811d8114e87ba459307c39131e0a6a02b0813610cf28cba032e0d2953250055a15cf07fe02509758508d808eb03dd2263c14d404d8433ca32e80cb834a54c940303dc0851cd0244410a010cc10704359235a90d6c8d6606b5835b80d8c06da06e581ba40dec06fc06cb81b601bd60b362ea201261ba9284523ea157e8459307c39113e0561ba7d0af7023302e1816968b4a43148abe8250974e9129604a638bb040043ff174a41e8ec1182e322568145fa9df51c0822b9d0cf28a6a060782ad8197412a2694b0c6f4cd1a152814ec094e027102e7d192e13ba0ffc0fd742ac97248afd08b260f8722cacb9e207ba42d70486d0d1c8691608c032e8198c2366432e01a880cf819280d0983d590a705d04483821ac91acc85520802a2fb2e4f973e009108489423b01049088c08ca024c25c5c36541b191b1e8d6606b581b281b9c4a5e09310a1a2e5388d99b9a084280217041c10d648d6746b5235980d680d6b03630372c0df806c406fb0365c0ffc05ae109283d59b9ae0498453b19a38248814c808f205524487a29dc1276664e091485ae02b088bec2436d9060347234790d228cba032f033180cb80d3b0687019f032505cb4424c8f219092084b8023116245136e84da42a101438503c1005093086ca46cb235980d6806c1036301b1009128488446ba203c23cc13e8096c5c9b4c94221680cb88cba033ca5898359370b11acc053245f10400608c08bf53bea5c6904c782039110c0462256d07fe04f7813f013ec0f4747ab212d814ac41182e3301001b8c05c7502d7171a8243624a1125b094ed101c8428032e2198109128cba0330811700d0c06852917040044c7813610cf2867a465d019780cb80664238b820390b5c4916164c1f0e45630ae7859316d18f8741221121e8428022e3c9683ff128f80fcc8b27b68d07fe07ff8399c0e70073a073d839fc0e808742065b81492e05c24e8b86286d646d7235ac1adc0dce06fd81b20b2f2154ab8808d8f46b5835f81bf605d2449f08a78244a4701093806fe46b7035fc453c31bd09a2099f045321278127c055245cfa32b853d4100509bc89be4212820dc209410050d648d6a46b3035ac1af606c606cb812250910849844a58229908327e220ffc0fff075f3703c398c31bd15ee0b9b04a702cd80aa499a3045323258089288cf169709fe02ccd7e8980d8ab06bf456eb5b794dc06580d8ab069b456fe515340c4f02e1018d91c36870e435a035ac0e220dfb2261230bc2e943ffcafd0d0bc02cc87c0816540b2e0398039981cde073903a08389c1cecc9770637a1908189e05c224d9818d91c348e1b4387235980d680d6b037a01be8b40886c206f703738b7ac84910b990401424c22538166c11bd05a5a1691083804694d272870cb4367c1a1ffc0fff03fc0393c0e50075a03c303e181f4c0fdb039f2c0906f7c859602cc15d8d92ee0fbb44d504ed0a1881a8d03d9326ccb75c076e428e02d7e9afc643c200d6b54b612847a2dba15fa1164c50bc2d8103ff81ffe5b8e039f35d8d0b2c086e2c8f325dc351a04884244a24e80802c9b30e0c212610e1c88ea06b5810491afc0419114d0fff02cc87c39165c0b2a0398039981cde073903a08389c0e788e766c8f325dc0b5c0c6f47ff8190814ce49b324e1165580930873450e19adb87ff827bc22eab01b1812227f813ee09fa0398039981cde0739073d039f80e820e27039e239ad1cd4db4d459516d6c0c6c8e1a651e070e85d3a31bd0c920c4e0325017490df886fe46b3035b81bfe070905e3a184830c43ffc1ceedb32459302cb81cec855902b0816b85f38121b4347234790d22c118465d01978198c053e02a08197019f406820351033fc0cf8192891410c6f5127a4208b61e5b1246b301b28093084a62d90812211b1e86c946b581ae01bf60e1f69e1042807ff96c3cb6248d66035901b2826820498473b212840ab205ae1f4eb2d41134431bd0df80e1a69e1049102e621be9170e0d66037e05d287ff96c1113fc04fe28c90732abf436c011ffc2ac10e510fff2d7227c083e1c8599059702ca80e600e66073781ce40e820e27073b21cf10e64d19242d8026a8a64e8545029f015040a3807366c8f362b1a7e86b6e1ffc0fff03fc0393c0eb4078607c303e981fb6073e6bb1b4b3d0fd4876e44d55aba87ff03ffc0a940a972bf422c98a1785aa803fc0393c0e50075a03c303e181f4c0fdb039f35d8da59e87ea42cb026a892ee13b40d4696acc0edc85b02993a1470146c07b243dc346ce3a0c10050912848844a5926d1093808ca020921094114c99a009bd0fff0f810ab043e1c8599059702ca80e600e66073781ce40e820e27073b21cf1b4beda70423d16a4492b4494e64bb8870ed47c124412776a363e0c85aeb2f70ba74637b69f11acc06fc070703868173e8c6b431b232b8189c0649030ca2fac178e930b0e0106fa06ff81c14b4e20b9f46fda1bf91ad60d6e0387161d8c52c45e8637c3ffc0e64d19242d8026a8a64e851c051b01cd91cdc8539029d126d10c505a42431b2490870d43ffc15ee5a400399346490b6009aa2993a1470146c07364737214e493688b870314018d91c348e1b46b301ad01b7606bc06cd81b806b6084a04260825f822442e1c0c51680ab4545a2b424881005938404894487a2118b468906d46b581b15eb141005173eda1f46fd235980d6806b206cd8c4d4209526ced00c100518de8b9b04a7032b8938404894487a2118936892420200a3668626a497708250fff2d0321468146e0e6e439b211a08d200c56234991a34b416854a028532708144e243e0aa48530024c3270811d6243eb3ecd9fe02e10313c3f022e7e0930894b24e1090f8637a2538195c05cc462781be91acc0e1a0c6d59c9424882e1808cc59db05cfb67b00b988a670e3b06fa8637a32a80cac18a546b581c20b3c68d66070d0c6b837a02cd818d68619470da88f80d680dee1697040145d3a2bdc0df88dfa46fda35980d680d6b037a01ba81bdc0d8f059b02d2916968489420c1343acd3166f0b3868d66037e017085cfc1bd0166c05c206278717516968d6b1bdf0b9b2cd9a35980d940dff038281261094c493e121f0401436301bd8121e84894253128e10930841806cba2d291ad60dea166d0fff022e0233c08d007366cc0366751acc0e1a84d3040147ff81ac80d940daf036e036ec0dc40412424c21404107404a1047506939b23c8428042382998145c23664270839b9096c4774171a827a85f5418e41cd705c205cfa37ed1ad6070e385905b6029259758637a12251276117a173f49770841126cc93845956424881264b2b4591e6cb51637ec7f410051ffe051a051b839b90e6c998844658243d108c0a27028b0104918d6882f180a0e1b87ff814c0b2128a370e6d040145d3a3ffc0930d9142c97a1528b27e0e6e447581221121e8531041701049108e594146b301b041c3441c511af0dbb0371205087ff964c10e1c8d6b02988717514cc07364d2728d99085004fa025b08ca58ee8beaa348631be08028fff24a7210a0b23c8539053b0252c1cdc8e6b4487a8495105c0bf60209220e80ac2ebb60aa498f346e5a37391b9e8d6606b5835b81bfe0705b0ef0fff028d028dc1cdc8736429c814c40aa48dce46b5818a0fbfc1244127458df09130cde4338232e8197e068e065f0351c5f548c6608028fff2c72218b0938404894244211981194046c039e210490ab20476073721584b1ca105e466f219c119740cbf0347032f83250fa760b8c457a314a8d6b06fb837ec20da664e09148fff0214161995f548bf60351235191a8e86a4465d01978197e066103430332c0d3c067006ad81a14b15607366c56126d1093208cb024836249143458b12c56d8bf835c191a8c52a63cd18d68d6b070d235e80d9c0dca08368359814f4ca4046ff8305ec4143ffcb15a18f3453bd87283165891829849b4ac47235981c340c6b431b218b00c425899429516279b122105e424cc9b482800eb4c9366236642990498824523ffc93660498424c81241b12258731cdd056102e3023985ad4122918dc8fff036501261093204906c3a839b90c8a064145c7d87c85d3a1c200e240619464da3098dd44158411cc062e16b504f904c789af838701c26402c299c1ffe586d0735a11300ac23aed4264168c829c063cd0ac205c603160ebb508e42d6a09148ba747ff88dad2e4423194347234790d228cba032f0331819940cde068381a200d320d3b0351035680cd40d0e034e01a980cf81a130735b601c0e6cc9b3024c212640a6404906c0d235980d640dff0703960c01cdc853802a9263cd0dcc8dce431801ad01ad60bc7438881c38189c0b87676f040145d322e9d8e908a6b23b502098156c04da420922638132c042405db21790178e8c2602fd218b00ac205c60473115685d323ffc1b960552429c039b98e90c76a0413026dd09b4ca3842a10265808b8046605db228390c481cf2140c0a5f04ff926d109148fff024c8232c0920856102e315fdc1cdca317253c02e1c5cfc31b98e908a6b047302ad816ac851042cd2317a3dd41ff81ffc0fff07fb23fb90b3239fe174e87fe07ff03ffcafa08bbe05df817801cae0ebb07fb23fb91cfe8cb704af041ed1c1c8d660359135e81e5ec70b076fa41c0830c3ff8af74855102a711b40af8c07f9078703e1c1f4f55da0ffc0fff04af0255c12b40731073381ce00e740e7b03a021d09165555d4ae9657636ba715d59aec00cb72bd195eb90ef80f7b260f879087ff95ea4af4c8ea62bd0073a87ff83a38af40399e983e4c1c43a457a083c281f48983e3cae0802d769423d15e110822081a2a6a95d4116d6086f2bc9b51410a33537eaebe8a3e084324ced0df88dfb437f235981ad60d6e06c38363c1afe0456424e113e8200a2e9daed88aa60555815580e420751077d01ef00fa20fab03ec820580bb80bbb03c9329e40f98d76d02db129a0226b2c920b6d53e6a9aa138345b5d750abb1130658e1607922a6a8eb3aba8544a6baac3b9d8e163b1eaeb210060802847a2baab5d59196e5752420702078983e38da0ffd5d4e1ffc0f0eaa4d078aaa31108642db260f877f1307c79342e9d0bc205e29841040145d3a1ff81ffc0fff04d515929154c0556055702f180e420e4603a883a981df407bc07bd81f440fa40fa747d583eb90fb207da040b01ce9196e564d2b93221b80b6c5450130793e3809309072186f076a6993a15100a8a0546029f015040a380a3607af23da9ae1e1015026f240591adc0dcf070f066a5334c223e02a9228ac31a410a0087007cc6b75a38391c1e87084384a35980d680d6b06b701b280de406fa037001c440dac070e06e781bf8989685b207cf34dc81f36c6ae02c8212611734053003140326d0c0c56a7460d1991861ba30d90c0c0c1a2b64a36a91b5686d646b301ad01ad606ca037901b801afc0dfb1dcda16c81f3cd37202ac83e6d8d5c542342c82126112d6097e02e2012641e7688aa4220959f027555ae8a8a056bd024c35af81f3c855929b903e6d71e6929bad374b2a20e706ca46b301bf1dcdc16c81f3c855929b903e6dad368d660360836fc1b960e1a2b53811a8334c0c6f42a9219240c6885140a15049902980154918de864503248305c0c688f3b4316159711975595a18de86ca06dd81bc88d5c049843228192414ce0c17024c83cedacd68d6b06bf037380aa4859042e2022a90882049c2b3e013a912d609ba5ad8228ac0dc08634435a0e1b867f233fd0d028cba032f033180cb80cde0349034ec19b40d2b0834a15e80b0c846e278e88fe837081c380c68862c2b2b232e819fc565c02a92373d1adc0d7f2a11a25ac551a13aa1456051404dd2142912d6045caca50c6e466f035689ff929fa0cd80cfe047f213a911bec3520a320a4629af876a8200a1ff81ffc0fff2b1e21038125e07144394239691cbe092a1a28232de999c1ff81ffe10032abd355f40e60073107330399c1cde0738039c839e81cf60e7e03a021d040e840e27260e839d9ab0255ed6afb0870c0802b4ca2b06958511c1c870846b3035ac1b1e06d6026f226f932cc883702db0489861ba30d99bca8d6606bd81bf02486ee6eabf68d6606ff847f9080287084385235ac0d700d8f036b01b0009bc89be44c301049084a124309110ba746d503838137c85ec186f06b246b3a35980d680dcb037e038381bec204577810fff039934c9d0a88054502a3014f80a82051c051b08b243484232e0fa781cd91cdcd5894214157601ceed3729bcf04016adf218a8098455c946b30bde51c1e8708435a035ac0dc00d76036b01c3aae2410050d740daa06df83868137486344423828a80872882e142d040147ff9565d1acc0d9a06df838381c340c37461b24a980c0c0c1a2a28888f81cd499a602e8218d10c8a055242e2017280c580514024c329f90a12850a589a832e812d6045c0209219b019fc08fe441d0c35027542e9d1bfe0e0717bca2f1d0e1084d20309018c01ad631bb06bb01b5854f010e669941c7f46d521b591acc0d6b06ff81c208ff43ffc0a320a46284c07328637a3218aa7335d21ffc07f9078703e1c0fdcdefa080287fe07ff82d6caa54d5386ab4210440e32078a43c60399d196f54e60ffc556307fd83eb8196d35d208028ba747ff832dcaaa28aab02ab039181d4c0f7b03e901ce9aaaa46010f99555305af876a8523021baa7043ffcaa8e87145a28235fd0d808d6e035c01bf80e14ee6e1ffe553b039881ce01cf60742260e839d916be0732452306909ee3c31bd190c54d5a9b10ffe07ff81fe40e500eb6078703e1c1f4e07ee039f2afe80edcd2d305afd2cf87ff153d4aa4a512924fd079687ff95461196e551c472303a981ef607d22a8a873a87ff9307c0e688e36a9f107fe07fd83eba5a1c1005174ed4f8455302aac0aac072103a883be80f7807d107d581f640fb4081602ee02eec0f24c70b03b5329a094f207cc659221bf11acc06ca024c21492a285307c0f3454d5a9bb040143ff03ff81ffe0411038c83a380ef80785078721e290f180e674773a32dca9aa470b077f23b1d10de05242a285447825081246623d307c1e560790079321d21d67530740ea80efea5ab0ad72a65a29281d3c0ef703e095334983e3c7e9aec0a47a5e154c643a903bec560e4c1f0f2354c1445701d14560e4c1f1d1f040145d3b507512be096604b3812d01c5e0e8e03be01e100f0a0788020502068177405de2a33a2d6ca90e54982a4315140a8b8d4a746b3546a837d1528c0ba48b86a8df0af706fd21ad00dd40abe2a4d03b1d0b604b2a0f051250085ed46faa4315140a92204984365235980df8f3da111c053204ed21b691b6c8d66035a01be81bf412500ba3548545afcc44aa28152040930c07ba8df0af72a35235980d9406f41990a37e91bf686b406b581ba81bdc06d6055f0aaf41dcec70b2a370ec782d70782859b016b8170e4a5d0f050d7b037e042042e9551181dcec70b0763a14900b6c54502a2c81749a8b40b87024c2d9803654e3cea27437ed0dfc8d6b06b701c380e120c37511f0636864b8c6f82508124661142e1c14cc05c225dd0276d093090710db5260f210d54434523021b8ccf42bdc1d8ed098428c815140a7c0541028e03bbd557a8daa46d5a1b591acc06b406b581b281bac0ddf037901b801afc0dfb038402bd8773685b203c1215a8a84607805e3ad372a357012610c500531045521271945550651c542b07260f871aa9f99307c0f320f2e077303ca81e56079003a41503116b6138305afcc19aa03a11e83ce41f4f08384a2ea60cb42610a320545029f015040a3822c90cf681e399bcc079442ac8bddc78160f2769b92486d50024fe208514dca08008ba644d514ef5096004b1025901d181e0e4d76297001dd1a7a653e215640be68a76aab420a40051e077721de114ac08ab49da21ac91ade8d66035c038380e040c3769e28c3686bda1b01a1508d66035c014800a3c0dff038503bb90ef08c37461b229580c0c0c1a095d03bad09f00a6a04e724420278d4ee116b62b0749ac02d7c743d4ed90eb0ac1ea750ac1ea75e11d249da21ac91acc0dcb69af06fa46fb235980d680dcb26d62359c9da4100508b2045a045b022dc1d740409024914e541d0e8a46043704184090c86c64364235981adc0dff6985047a2852a14640a8a053e02a081470146c074c474da67b4a6f4d3870953345b87072383d0e108d66035a035ac1bfe06e0038881c380c5013860298b3b78755a22ad085053720757216c88d1a1386269904004245215647d3a868e468f21a411974065e0330cd248200a1ff81ffe040e038a2395c1cb4c6d00cf6b45085d3a1ff81ffc0fff29a8a2efc1cae0ff647f7239fd196e0599260e944bc7df410050ffc0ffe07ff94d0ca64e8410075b23af90e628cb702cc93074a4541d52080287fe07ff03ffc081c081e0220024bc0e288728472d224a88da02ac1065b822a91af68d7f4360235981adc06b8037d037fc0dfc070a061ba4901aa2c1ff81ffc0fff298122b5ca45407f607f7a3c381f0e0fa703f701cf9a6088b2602cb01f91a5900a47296994a300f70d1b3031b218840c5007b2462781fa90ab2046026c42b93927f0846e237950a542a8b7be87ff14bf81f4e1003a59f0cb603ff03ffca5f20faea5c70fff297694bd133340b2e1ced0fff260e83bf8a5aa39daa15008ab555852de8200a2e9d1ffe0aab02ab01ce90f98859904af010e1a8ac1d0112bc199a9ae91e595d4593b489da2219c10bc06b246b3aea2c1acc06b406fb390e84af06669583c1ff81ffc065a065b0fef83ff03ff81ffe0fef439f23eed0b30d9f608008ba642b0811c0a5704d8858050ed748260855a055b01564a4660bb6440723178d2a41229174c8c6e49fc210b00854065c465da32f90cc08662465d01978197e06610663019a40cd8068e034a033ac0cf00689034f019c01ab60685069b03528563651ca047fa69510b340c5e03170abcc176c86414232215680b800c0e024d0b0e824522e991ffc07b8691922cdc0ac2524c421404fe10858127408d80197119768cbe4330232e80cbc0cbf0330833980cec068603470355c0d3c06700342834d85636050002cd1497409208499292da12610ab4053904ab0486da49c0bce05e581ec91176141a0b8c046e16ad0ffe024c812610a720956292701ec911760a570503a141512f4bca9189519600e3d91bd820022e9918dccd8858050ed740ab40ab6209822ed9a46605f00407232ed197c8660432f032fc0cc2069e06ad834d80b3405aa42e2b49d846fce0487ff01fa90ab20b6e66c421be10df2842833b3048a45d321ff81ffe519c07fd83af80f1407c807d703f980ff407406599a257813f609aa285c22c983e1c8a47065b146fd085013f84216010a80cb88cbb465f219811974065e065f819840cd80ce6033b01a180d1c0d3706ab833ac0cf00689034f019c00d0a0d36158d947490b640fd742b081564a394057243dd21400a1c80f674e3fa36a90dac8d6606b581b281b9c51d902482126408bc0b7f024c22d190a720bcb0625a65800a5c3ca91e8f07fe0250817180930c3e102980b8407ab547250ffc056128e503f5d0b3450c415790f6782acd10883ff01ee90a0051b3031b218a01ece8c4f07eba1566872546ed0ffc05b228320fd783ff146ac0f74d1b3031b336210ab20c4f1faf0e1a470f235981adc06b206ff836b8276846a608008ba642b08ed7408e04d8860982b7f40ab40ab602ac8bed83284880e42f81a5487ff832dca2500731073381ce00e740e7b073f01d0a8c843ffc8e161cd2a27c8b260f8722ca8a27e89aa106b013f8a292518268932255c12b40b9e9369517b46a3a3529197e0cc6033801989dab54589197c8cbf03380ac6c0904845c17eb03ffc9b10949b2074815606960073c439b216c818ac365f470d2386d1acc06b4037a037b89dfd45743344868e465d03379dab41001174cbb56466f2337d0ce08cba032f032fc0d1c069e034d14528101c8ac60573215680ab25131176d0ab69b11066c4337232e80cc2065c034c834ec0d44069009fc513ba3859f06a85c21538153ef40a08008ba64593866899b10855a055b01564176c880e42cd0237d6fac1ff81ffc0fff07fb23fb9a25039fe1ffd429212bc0599a1710fff021404fe10858042a032e232ed197c8660465d01978197e06610336033980cec06860347033ac0cf00689034f019c00d0a0d36158d943690ab250fb073721229174c921b4238023fd08c0045e04ff81241794e85c60535817c26be43ffc14340500287201cd938fe8daa46d5a1b591b5c8d66035a035ac1adc0dff0388837381c3c053102a9214e420da0628676f048a5e990118011fe846e0248246f114ae062404bd0a07824523ffc0e78859a02d9143100e6c9adb2863249d034660498424c82e1809208b9f42e20299c462e43e11cd70fff15798e6e9b2fa38691c3c8d6606b7036b8137ccc6a09bd0ffe07ff81fd90b3239fa0ffc0ffe07ff9429517fc0e56075d01e201f5607fa47fb81fd91cfc89fe065b8ac1e853435ed602c479e8e163cba2007428e8e161e5a0ffc0ffe07ff942601ff60fae07fb03fbd0e80cb3344fdcd7487ff03ffca0c6470b079581e400e900e36039a23cbc0f24117503cb21e681dce079905af941a9147e0522078f21e39a0ec842809fc211c05c9c9e7c4230012840f2885b21e8d041cdbe941001716a1e9445938158476ba4d8842380c49815d48ab616fecc238cf68f1d4716a0f2766f301e510ab3362209fc0ba74637a3ffc9c4a504e42f081788187e0620072f81d880e848a47031a238690e1c8d6606b581ac81afcab261ffe5042471f83a7c0ef80f7b07c701ce1148e136846e5a49f57ff42e9d1ffe503c45df817801caf381e08028ba74637a3ff81ffe4edf42ab02ab8178c0e46075303e9d0fb20816040d817701776073a452382d7c9c328b0f277283e790ab24ffa437e237e91bf686fe46ff235980d680d6b06b701ae00d940daf06e381bc81b6c0711036b01c381afe0709037411ab8186e8c36424c21850184e0499064b8299c0aa488ab429a010a081d24f0a27ea217102c8441a5171c19069f808e0e4707a1c210e12870a46b301ad01ad60d6e035c01b281b5e0dc70379036d80e2206d603870373c0d8046ae02c82cc85093085c405cd0172409320a6702a9214d011568428207493c289fa886143323040047a72138814f48a1a27e28326d81b00628079da3d7908c04eff44bb13c94407431bd182e0649079db3c5031a431bd186e8c36430301850184e0f4e67be210a027f0865c465f232e8197e066c034a019c01a4c2b1b02bd13ea90b94425618decf840834a11b811fe845c023003d799f1c85300455a35ed0d7c8d7e46bfa35980d680d6b06b701b500dc006d606e7813790aa48649026a2289828542bdc093086ca46b3035dc1af60daa022b226f909d8112609320b7f024c216190d94844106b3035ec22b431bd81d24efb46b301b281b8e06f2070b11ab80b20849842e201930182e0649024c83ced76f04f0a278d015e89eb608aa46bf235fd1ad60d6e036b01c381b9e063442a933c50318c10010882049c02c333c745c48345a27a4015490a684f336792836ad101c86b418ad225d80dc0096b9e4d04004373237390d680d6b037001c380c68862c0318b3c111434096b02800ca281ebc8a5604bb01415101c859c4c650400429a029e99e280634470da1ad00dc04f2504072c56912d6097619450f5e846f812010cd88cba066f0ac6c20d2844a94d70400445f82ce9319c1a491a4e8cba0330819b00ce2e39e0800862c0515826e912d64f04445f8d2cc101c856416b50d3b434f232e80cbc066c066fb8e782002c568101c88df02b24e5d8230029585c48345a29170d7b0369036a81b7e0dcb070d13bcd182ee4369de20c176cbb22f50cd3088f80aa48634583aa28ac0a2808aa44dd212700a14131a0b644b2a203d817490ba28b8668f5040147ff93b69081c4e110e29040147ff03ffc9d5a881f022d022d81d6c84090206012480928073145238690833da232e276382d7e70cc2bdc161e0b5f1a27210a069940456671d238391c1e870846b301ad01ad606dc03710371c1bac0ddf0379037fc0d780711036b02bd867c211260800840145d322e9d18de8ffe07ff82bdc9cb4896a078723c5c103405de0733a291c557a8daa46d5a1b591b5c8d66035a035ac1adc06ca06e3837581bbe06f20370035f81b9c0dfb03840387815ec0c37461b2ee6d16b605b2270ca15a80f04af7a430a0309c8d5c4c6802e201261115688aa43260305c0c920428024e015491dd486344285103a414f4862c0777a286808c00a5617120d1680a000a0744bb825d8176c880e45638237c16b484804c960d3b824523ffc16be4e19458787890148e2b071a6888cb86f7c8741137e0d1390e78842809fc2d3280cb88cbb465f219811974065e065f819840cd80689033801a1456364dc10637abde5186e8c3646b301850184e0daa092021379447c070043260325c0c6886b402a9217410dc8094e05158a7a87ff03ffc1c9c075903c281f480fdc87f107f5839ed333a8a475f35040147ff9383d081c081e038a2395c1cbe3450452399ed8637b3790190c0ba747ff93815177e05e0075d935e873fc291e701cb7f57db43ff89bfe8fa766f30f9e8200a3ff89bf2881f075b27d4875743ff81ffe4df303fc03c386f521cfa9bd2aabd43c1236a90b640d662597b2ca80df44c480ba50fff158381cf10b652cae1bfe448609148ffe07ff815649b4e0731073381ce80e7c8e7f03a081d081ceeb4d1052386908465c4d88421404fe16994065c465da32f90cc08cba032f032fc0cc2066c0344819c00d0a2b1b26d8238390e108d6606b5837fc0dac11a9026f239b9131c0470047fa118008bc09ff0248229ac50f430dd9b588d6606ff91fe86d50d20d0e0086b406fb34d78200b3675103e0410075d81d881d568a470cf693624455c31bd148e0c8607ff136391e1caabd46d521b591acc0d6b037d037381bf6070877810ffe26bd23e9d1f36cd8742140ed75f4ec22ad1af68d7f4360235981adc06b8037d0373c0dfc070a778143e104cd8a1e85d3a31bd560e8c0655a134461022aac983ff03ffc1ff4072c072d01d781d7c078903c503e3c0f9007d603f903f980ff4074065a1aafe80ee0cc5d45ad8291c0800848a43ff02bdc0b640b6a07eba3efd0ab24cbe421404ed110ce085e03592359d1ad486b646b7a35980d680d6b06b701ae01aee0d7b06d50372c0df80704070d01c400d880dba06e301b901bae0de6070b8365c0db006f106df01c0815ec4d1903f32fa750d1c8d1e43482ed751974065e0330815140a7c0541032e0337819d40ce7033707ce80920846e02e3023f99074a9e60ffc4d04428e028d81ece87ba6685026e9204c84d20315015a80c68c6ae0515aa69857b8130812fc2534430601244cc2531a0174ecce045cd017240b94049844778299c0aa4ccea04dd333d0178e8c4e02f60c9ba677029e90c604469431a2283c280c30a8115484f6444704e185d3b3394178e902602680a7a85d3a2edc189c06344515863185d3a17410b7c4cda04dd2814666b42e9d99aa8bb702b511ab8836c2e99174e87fe05e3a2f78176cccc903dd3332c604e41b6174c8bcb998d0c6f43180192831a41ff808e02dfb05a3211801ece897e0840a5348200a2e9d0ffc0af70832022ad1af68d7e46bfa46c01acc0d6b06b701ee90d640dc706ef81bc81bfe0e16036b01c381b9e0a36023802bd8137c84de66469325c0fcccc99020922618178e8bee02fc8b1f8200a21382c8410050ffc4c820cb321049098404c004cf83d9d98f23d1e174e8c6f43ff131d00fcccc820cb322edc17b606344655063185d3a1ff812fe0986026083d1d178e8f6742680118014ac0f565727029a9a4e42e9d0b9205ca024c2299c0aa48a7a426804079130c2f1e098404c132cd06a246a3a352919740cbf0663019b00ce00662158d84fe1e4f4291c98a093b44359235a91acc0d6b037e0365c0ba48b87024c212866114419020b08d66037d0424c0ba485d159908291e2065310d1dcec70b02920ec7a04b1307c0f34071a03cc83cb81d1e0f1f077301e441e540f2749c193065759c0400479322c9c147e0522078f21e390ac20b5f0238079f027f025355dae8b7f415cc8ab617db080e8637a321a60c41e698e164a5c943f0ad76a7f0fff039a31c2e5a05287c3b241005174e8fff259592d3597748aa6055581558155c0bc6039081d441df407bc03e883eac0fb2081602ee02eec0e748f9e65ea225380b940f9b65f601e498e16076a6593221bc0f98cb2446fd21bf91bfc86b406b701ae00d780d7f03744b32824532c9c8c02121043b521f31745e042802ac8fa750d1c8d1e43482ed751974065e0330815140a82065c066f0339c0cdc1f3a092105d1437e237e90dfc8dfe46b301ad01adc06b8037901c140d780d7f038481ba08d5c4bc002a922bdc40c622aa15ee18e9053b022a90c2c45c00893040145d3a3ffc15ee4b8202e8a1bf11bf48dfb437f269091acc06b406b5835b812be096604b3812d01c5e0745077d81e201e2e040a02ef0399d0f048d9e036e037581bbe06f2035e036d80dac0d7f057b0aaf4971c854a045521125182e276e1dcec70b0763b2c9910de12a144f5023ac0eec87794ed692d783c043ffc129c05ca05cb0129896f60e67969f040145d3b2d3d12be0967025a025a81c5e0745077d81e201e2e040a02ef01e090f00a06846b301b700dc4070504f5028b80eec861603bcb2d79557a9276186d0ee76385814681d8ecb264437810a01dfc8b2702ac816b80ac20ae65092acb7034746908465d2cc20ffc0fff03c503eb80e80cb3e44a712d0d965c06b2967f07fe03cc32ccc94b5287e276870aa0ffc05d1437e21bf926720d6606b701dc10d640d7f156481ffa598c668dd1ad1c2c3cc52c942e952ca82e8c35981af6408d40d11f5046fda35ac0e1d09a610dc12bf237d138718df05d242e8a16f80b8805242586abea90d448d4a465d033180d1c06620c9412c441f3685ca024c2f3dc365417081f3c855902d73e9da56183e6d164e4ae0256221284129c0b960253046f90ac2042802e103e7971e6055902d70486d4796868e465d033580d2c0d3b158b8100118de8e160cd1a19281b9c8dcf46b5835b80e1c07090635218690c580631460d02d6914340b1b441d84748637a15180a7c0a3707af32b11129c11bd43228325c0c9405c206e72373d1f3c8d6b06b7015640b5c070e03848486d18d4861a4347218b018340cba94fd4a310931040045d3231bd161e4a3e02e5017240930906d436521b3180f60d6b06b3035b81f3cb8f306d381c381af606da06e5838380db2055902d7018690c8a064a064d030680c280c6a42a9222ad1154b65d47a72138860ea862c029a0145808500441027c8276d121e896b0262a1170140c4a7b026ca26dd09900546253f232e8198e0694069b8355c10560b4644072312d197c8bcf94dd0c6e46ad01ac134a419e9277c498210de44f61bf48dfb46ff21ad01ad606b803700363c0dd04887121f0586465f834982bd4122919bc0cea332905240637a4ced1bf686fe46b5835b80e1c070908558c378299055282330b4a8637a32180ffc4a50443d024b8125e07180391039691cbc0cb77cc7100307ff9292094888e9f039c21490269c4da21ffe0759073da4ce4ccec1ff81ffe4a331fb80740857b8c4d553ac1b191b1e8d6606b581b281bf6cc86080286ba0363010e9108c243e94424a2d945d0d96435a037d8928416da506c41c10d648d6a46b3035ac0df80d9702db014900ba485d145c3c9fc83ff0f14c75f41ff81ffe0770476d81da00ed407722358073288e004bf424441ff833344a0807fd83efd10de0b6b0801814902672106409aca4e602e9432dc0b6c0524099c8174993fc11be483204afc2730126210de07e12707049844a7218e83ff03ff81ffe07f607f7a1fe00ff20e4f039401d681d6c078607c303e1c1f4c0fa707ed81fb80e7c876e44ad819681ffc37be4593016600b2c0fbb43f2321e09374afaa45fb01a891a948524065d033180d1c06620c9411fc8939a07b2451bc9c9a4bb841c021040531929d47f924bb841c0937c49b3024c264650d8c8d6606ff81c1649f526cc0930c97a48cbc97ea4948149092da852a24bc126ac093086ca46cb2365d1acc06b406b5838381c3524b20942108224c702e991ffc0a66029881e850f64992b427d028dc096c1928442b01971197ca4a1171a832e8197e0679067f033ec09b0940742732303c4b14138208028ffe057b816b80fd4c97e46b3035dc1af606c6045321225083204680224a60acc3bc1ac81bfe0705249f010051ffc626a20e086b246b3a35bd1acc06b4035c038381c3407060381480685d3a31bd92ae494e64ad0154931e68dcb46e72373d0ca80d6606b5835b83212870e03848621517ac18da18de853c065598ec883821ac91acec8c406b301ad01c1c0e1a038347fda49c235980d940dff0382838580930c93e02442252c11d605524c79a18c51b9c988936450d8f4364a35ac0d700708070fc80683630372c1c1c0e1a0244215491296049846cb2365d0d680d6b038301c04900a62960800840147ff02d6c210405240c7fa16d00ac2068e468f21a450fd48cba032f033180ab2065c066f0341c0d1006960351035680cc8066a067381a700d4c067c0c94064ad140c48a604ff8684c46d687a9452f9231020e048be422e023380824883a04073234d1acc06ca06cf01be809308ffe0c7fa16d00d1c8d1e4348a2e5c0fd48561065d01978198c0559032e033780d2c06a206ad019a819ce069c0353019f03250192b45031229846d69a1303d4a29d8917c8906129f0ba647ff035ec1b9608a642a9211040a6805380415a1ee109740bb644cb0317850fc1ac91ad48d6606b58372c1b2e5f2a912248b202a9229d8093086ca46cba35981ad60dbf036f01408cc2c372d1b9c8dcf46b3035ac1adc06b203650363c1afe04984c41048687ff015140a82051a03dc214c644f487dd0b8d20e2080084014245321fc20e0488602483224508b808ce1723210490884e30291168d660365012610a7208eb2e4f06c606df8372c090c99860aa50ffe0250817180930c8420365312f83d4c1ac91ad48d6606b58372c1b2e2e640aa5040047ff01264903a851902a2015140a7c0541051b814680f6487b84298120bd16b605b423d981fa90ac218ff42ac81a391a3c8691465d01978198c065c066f033a819f40682034b01a881ab4066a067f81a700d4c067c0c940401d0b8c483a0407320f00f42c84203d4a14e00aa48dcb499ec7b6863721130332e0b1b4c932307a3dc520e009c0b84e112c04721295040042260665c345219265abe82039181e088609d548210cc421b191b1e86c946b3035ac0d70070506e701c201c3e0552429c47fd883821ac91acc0e1a8e8347eb4214041c1113e06b246b3a1ad91ade8d66035a035b80d700d9a06df8372c1c1c0e1a0383036f80e0447f723fc8149018d6863645d3a31bd0c920c4e030ca2f1d184c670a18d686364ce1088f830cc2d6c8f6663f20a4205300465815498fe0128216b71ece144e4e1a18de93864325014090a2818d28f608b5b23d991f88325018fc4503014840a611f7e0cb88cba034718ff863723ff847969715203e015848260868e468f216d01974065e03f5233781a0e0688069d81a881ab4066a034e01a980ab2100744ff8684c0b8c07a963db015490a68053803dc22398143c8b5a6113818b8324c864145bf193a86e7a35b81afe65de1ffc0bf705fb193187ff11d255f5486a246a32351d0d488d4a4292032e80cbc0cbf0330833180cf2068603470332c19d606b103380356c0d0a06620803a64a08f2847450f650ffe23bc814008f1e47870f430a56025b0eb4d140e8621022e018d930f2122608008ffe044711d3508b8046603f5215648eca0506425c02039158c05ae15cd0ffe053591da88ee847720f4304fa052b3d1687ff022388e9a845c023301fa90ab247658ec10400425c0ff1c101c8ac631df0621031b238691acc18427d3b0c6e4507214190a840a860543814b0135e8641450d81438171e3c914653a1628114c8ae646bda3598c21412251b1e8d6b06bf1977829247468200263c440751d01331086c9435c0387c0c5018da1ffc07b247ff11cbd3250865c465d01a388e6207ea4233012250d9286b8070fc26982ac816b890dc10011ffc18fc4c6c01e85823022fd4ad0277d445300679433d2401d1974065e022601a580cc8471603f52156415ce8ac6040722218924411980912856102e30697515ce8b1745ef015f015f40afb264d07fe07ff03ffc08f40a3a2366215440a9c0a9f236811ba80fec0fee07f7a1fe00ff20e4f03ad03ad80f0c0f0e07c303e1c1f4c0fa707ed81fb80e7c895602560126145928ffe8d3307fe07ff8257812ae095a039801cc41ccc0e67073781ce00e72073a073d039ec1cfc0e7f03a021d040e840e27024c28b25165c0e76442dc4ab87ff03ffc0e28895e0e51040143ff03ff88d7a840e040f024b8125e0728472b839691cbe2ac1180d832ddfb841ff81ffc0fff2356a389d1c5e0e3e039081c981c9e872a039621cba292432dc0b32fdc20b9416420ffc0ffe07ff91a240fec0fef43fc01fe40eb40786078703e181f0e0fa607d383f6c0fdc073e581211a29164c059802cb03eed0fc8885b88cf0dce46b581c39b2fc1b291acc0e1a6cbf06e0435a0386db2fc1969bdf431bd0ffc0fff231922dbc16ee05bc05bd02dec1d5e0759078381e140f8207d003e901fc00fe20fe647f503fac124e0e7b465b8166413fc199d437e237e91bf686fe46b301ad01ad60d6e035901bc81bfe06c20375037b80e1c0d7f03849196d10b6a676174ec63c231e83ee9186c8c37632381fa50b6045c107e3a75a00c2407a845e3a13e4182c07a054c8af5497d5410056cbe46414234a1064105c115a08028b4a49a62f751ac944ef5e64c2d6c16d405b207dd21fa58b823f7d07e3b18303ad01ea208028ba743ff03ffc8bf08aa6055581558155c0751075303be80f780f7b03e883eac1f5c87d9040b0206c0e748cb702cc827f88bf8461345ad82da80b6407cc63088f9ea300918183e6517047efa0f9b630483d39899e300a20749a13830a06645685a1bca16be44cf1dae904c08a963e6e0aec86ee46b5837ec0e10ee6e0850085b03e622da889e431bd190e040145d3a1ff81ffe452b44af8259812ce04b404b501d141d1c0ef7077d81e100f10078a478b81e300814081a05dd017781cceb01f065b816648ba68428042d83bf916d40c6f62b404a29dce516fd16b6346905b5016c81dfc878262e09133c7efa40e903c02684c0eec8614061b213d92fe6383a164f11a2182e186a18dec5b945af82d781dfcc5680f053b5d1a34915b00f04bf7d2074916990dfc8d6e0384830d98b4e0efe62678684c82600776430a0780856bc58482e9217450b883cf7024521b280db806fa199081e0188188a9602a601488147e0eef43bca118008e004804336232e819bc0cea158d916240920c3e104f5077699ac8e3cc77368eea573489db857b81bf11bf48dfb437f235980d680d6b06b7037580dd406ee038482afc186e8c3642bb22b590c280776460b813e43426c4cb1dd50c6f62aeabea81dfcbd1920d9030dd71e6c269437e228fc1acc0e160321018c5adb515041ddec54e5e8c906c8186e86062134a28fc624c077942381079026620c171dd50efe609801e0168588d6603650cc851bf686fe46b5835b81aec0d7f6819425e062b014881dfcc13003c0314dd1acc06ca0fc0b321857b81ae81aee0d7b06df81bf010ec04564284a1749127c0a5f089307fe07ff914891d760ebe43b101cc5196e059987b107fe07ff911dc0e600e66073781ce41cf40e7e073f81d010e820742065b9136d10b604291bd5239d90cb88cbb465f22cb81974065e065f819b019cc0ceb03380ac6c16d43eec454d827dc13f40e6b47353124d1ffe0b5e1e9901cd989d418a546b58365c1bf6332102e9217451cee85be02e210f8487c6417a18de8628031b238690e1c8d6606b581b280e0a0dfb03840cc840ba48c970ce10618a262b13281ffe44ab1f76227bc153609f704fd039ad1cd4c4ce45afb73787ff839d989268b5e877f0fff05ad8d1a45f540b6a1ced0fff22531130439b4170864dd12ac896a8b6a897b053838ed0fff212f0fbb10e7889ef04fb827e816bd12ba1ffe0e7645af9035d13de09f704fd039ad1cd4c2c36b7f0fff059302cb83e1cc4671ced0fff2247039d9165c0b6a1f7622a6c13ee09fa0735a39a9452015a04efa819e9452c065e06739124884d41cf208c03c965c0f2221de3e42b5c8910448a4593c4678f8702d7e06bc3ffc13ee09fa0735a39a9452015a04efa819e5452c0cba158d911e0792c88be05afab0385af9d3983ff11195164c199a4f8107c390b32085b07fd01d780f120f8f03eb01fea233c28fc517c16c1e3742d7de31c1ad0cc9432d8174e8c6f43ff1055c888c444245ad9115d187e062007fda1f8513fd0ace0ffc43d943ff1114987ae3fda0ffc43d705af03f5d889693bd622406b2a224a2a6e1c550ecda36435980df8d1b20ffc0f0f03c4a3c5a1ec42e9d18de87fe21eb210a008524436461f818801ff687e144ff42b583ff110c90eb843d80ebd07fe21ed90fa487bc07fe21eb81f580fe40fbf5bd52197119768cbe465d01978197e066c0673033ac0ce02b1b03ff1100820c8105846b301be8882ac411871743b302e8a1749664310320ffc0522051f83d9d69241eea18de86420637a17310c940c9a04a7018d90aa497240e1d048a43ff02a6c09f809f621d983d1d1eac85d142e9217100b7c43ed21f8235980d94346c1990c3e785d3a37681c350ea618de8dff46b303868d2f41ff80f8b0f720fcc8fd761f0812415c6a045e794d0a6e0237011304a543fd913fcd50e87b03e3e0ffc0b6a21eb8fbf84ff3f7084ff42d183ff10b29874689ef054d813f013ec09fe07a3a3d591ff40ffb03af03e3c0fac07f203fd03fd81f7e8b6a03ff10ecc860a84005fbe8cd6481d243b60407222fc0ab8096e62b50ba6446f8132219642e9d0df88dfb46b3035ac0d640dff037701c38277a057842bca18d918d68bda05f78bc783ff10b345caa42d707fd83e3c0fac07f203fd03fd81f7e8b6a219481ff868d2434f09de8419020b08d6606d781b701bac438907eba424da364100108028ba743ff0fdf481d2080e441d0237c0824adfb21b50cc8486d804806198a1180131c04ca0264107091ece87ba47ab2d7b10a700ad642fb10a7ccb6419b122330d8a08028dfb437f235ac1adc06ee06bf8d6482bcc2e990ffc05d142e92cc840b8805be03f32159816b48b5642f80f22117940bce05e582adc5b7c845e168d04004637a1ff80d648d6a46b3035ac0df80e1a06cb817450ba4b3211a36017100fcc8fd75fbe903a4101c88df02b3107088662866c465d034ec16b4862c03250c6785d3212010902845e05470b2e5135e8bce5a77040043ff01008861893bd4359235980df80e1a02e8a174968d805c402df03f5d117e055c207490bf8090484805c7482a1808e034c003dd22d19147e06210c6d07fe0849817450ba485c402df10c1068d83f5e117e055c20748d6245c4842e745d3231b90cd88cda465d0197819bc0d3b033201a700d582b1b05a322f2c791085f102f802d6958428442171f2f1e4191e312e174c848242402bf3971d20a8602380337969800500065d02d19822e0d5705e581914625c2e9d18dec2d1461f8188085661f867ee08fbe5aa1b0af49dec1ff80eb841310ebd42a944ff10b151f5407d87ee141382160c2ab914808a617e750ae4857a13bd1aa1bf708359235981c1c107b7ee10ba74637a30fc0c410ace16d4112218cf0b6a0633a38690e1c8d6606b581ac81afca64a0fc20fbe75a507fe07fd03fec0ebc0f8f03eb01fc80ff40ff6214e8fbf852f828ee0b9c2da8080087fe1a34907d884ba846e023801ee9147e426a07ebafdf481d234b321342684c82c0080e47ab215700a70299802e9216f884d80f67613e81209150c0a8e11b7423985d3231b90cd88cda465d0197819bc0cef034e01ab020ee84ce45a3211080ba80c4b4647ae3e8a4c812e17e6d06c8189e18da0800bf7d2074826d909b4880e454701508104e2e3e584341b26cbf040043ff0b7f48422866c466d219b945200cba032f019841eac865c066f033bc1a0e0688069d835681a1c06a6067b827d8101ca99802e8a1710847041fc2103026d91ece87ba54d4813e80a7041741e8f0ba6611382ed9099c84ba04dba1508845688be0503a28390a1c062469dd07fe07b3a27fc0a450892174c8be702fa0b5a824522e9918dc87fe04cb02ed9157404ba1ff801241794e862c0317031ad0c82c1b2060703f5d0c4417aa0800848142402526c151c04aa158da404519bc8414065d3c9b8336219b919740661068381a2019ee09ff04db229f850f4100160bc080e425c022f83af6136a080087fe02010237c5bfa41af07eba16688364365f07b3ac17883c80f5644fb10720838441e20f752290114b2deb85d33075918bc0bb6425c813690cf28cf7465d0198419bc066e571941cd4336219b9197406610344033dc0a248a7e136d301115c6216b119be865e0d3d0ba7451f814e00c6c8c6b4314c1b485d322e9d0ffc04c802650265c1eac87ba45db228fc0a7005e4031b231ad0c601aa0178f070e46b5837eda3641ff87efa161307ab227d883380481424022a385636846004db2a99c1ece84ca07a3a148814be2dfe0f7507fe0336233691974065e068381a201a760d4e06ad03438830484ca1e4d21ee90a00193c051f814e01e8ec17342950297c1ece8460025c8a0783ff026d909b484fa053f015081e8ec16503dd21400147e053820b803d9d14be05525708ab7006e5c2e9918dcae0f425c8311c176c864145678316816b48ca617d50ba6450f2144913fe8c5e260307fe04f7813f013ec09b744db23d1d1eac84c96afb07fe056b8216c828484fc04fb027f81ff4075e03c483e3c0fac07f203fd03d1d1eac8b5f1b9b88a403bea229676ad07fe209ea3c3c0f128f167ee14086609ca3ea80fb0fcc6826c861c03fe3f70a099a2ff81feefdc2825e875c03b03f708593a721a08dabea90d448d4746a5232e8197e0cc60336019c00cc40b5f02452526c823a848c048d012a9800441f82088f2d6822a87c503e53f70827d2522845f012e0503c122918dcc10842dc816e816ec0fdf03fa0123818ee0b5f1d4b8e2d47e3431bd81988b5b2073a19100800b00a1dae816c81fb485591fbe8491480e28574490d815801f9ec0e904072684c117e04ba03d62ffc0136e86140547050b9717e84413c4d065c582e38f285d3a31bd604e40d746030181420f68e0e4707a35980d6806ca06db01261602e853232e70400424522e998114b1e4420102ad8164e1e494575a5c897cc502b5104c40c811353f708200a2e9d18de8c070302041ed1c1c87094385235981adc06b8035901b280de406fe0360010490ba490614212022a90b22093e07e5a12610942d6e6174e8c6f45af9025d177c0c060302841ed604e0e0e4707a1c251acc06b406b701b281b6c06fe024c21749127e1973602f226a811505ca02e8a1bf10dfc909346b3035b83fe68d7f811930af0803040149e3909398f221001164e2f8131db07fe07fd03fec0ebc0f8f03eb01fc80ff40ff6203c4041859397228365235980df87d4216b6373718949013d80d88ab6025d02e9960143b5d05db22b1c2ba5013d156c3ff003ff0ed74243612af42ba216c8158e0fd75fbe822fc136e8a8e027c812095842066c466d2bf055bf60cba032f0ffe50cc80b4f0415a16042d0c10010ffc080e432e232f919740cbf0336019c05636048142412d2cc0b643f5e7f8a8b5f1b9b81001604e401244d58fe911974066c033b01a380d28401b1249a2c9c805c8421180991a0820021229174c880e465f21989197e0cc60338034981a942b1b02bd012050904846e1a58093cc7f52404608008ba6455b01050097405744241217d06940ac6e08008ba643ff0ffbd08040ab61dae8486c0ae887e642fa0ffc080042fc117e6a40257e7411c0131e3f8442e20ffe51974066c033c8bff4240c12291ffe0ccf066f033a8089c2b1b0248229ac4a54110954fc10017fd2883f02108b7c45bfabfe208008ba643ff020390cb88cbb465f219811974065e065f819840cd80679033c01a780ce00d3604dbaac6c09f2048142412526c08e034b31adc813390b3407e645f3817d00b5485c47f0904b8025c92ca9fbda2d7c7f488cba0336019d80cf206941b9b8100109148ba644db213e8151c0482420a04680101c8cbe465f819c01a4c149b1adc812416960057a049b01268097c855a02f40586832e033780d320d3b03510ac6c5f5430271fc781668174c87fe1dae84aac0fccbf8442e2098c84c729dbb425d2695820022e990ab23c9e4337219840d20057442b202b1c33bc203a080285d1437e2424d46908d6604079ff3833caae05e52c2d7c68d22faa026d219e519ee8cba03308197019bc066e60030fff1f988fbb11c5c071803a201d180ef40f06073322578759c077e5faf8fd7516b60b5f7e930a3a11818ec682452fd290b6c0ec6442d8e2d41dfe85b203c0a15647d3a868e4348232e80cc20cde03370ac6c2936e3ae7e9013831d8d047a042d8e2d41dfebd1a02e9212297e663e9d434721a4119740661066f019b85636149b02412124108bc1f500f03055902e10781820022e991ffe0aa702aa02aa80e40072203a801d481eee0f9f039ca2578759c0f9742452fbbc7e123f0b42db016c80ed287ce442d8e2d41f348b271f4ea1a390d208cba0330833780d2c066e158d89eadc75cf4687938fc1a0a320a3a15fc876982452fbb508f4085b1c5a83e69164e0ae64347234790d208cba032f0198419bc06960695019b8563627ab0583a12090934124216b60b5f09c187698200212291ffe3e884202021e810f6043e043f021fc123c0e27471501ca41cb6095e1d670391d7d803ed145af8fb4510b63d1a02e9217450b88fb42270638ae7d8a07244593815847d8886964697232e80cbc068e06a33c6098fc3ec3859390639a230c854641ec0aa16b63e8a02db038ad10b605b20725a15647d38afaa4351235191974065e067f01a381a0c3e9d03922d11863f032151907838dd11568498427d0fa891c1c8d66645d0c37461b218184e088a7b09d10b2755593e8b5d590c7e00e488b2702b08486d0d1c8d1e465d019780d2c0d2a058ba2c1d0b8805be0ba130251c6f0a3a02db0e2b863723ffc7cc68c7b031f039781d7e076103a0a2578759c07e05f36a2d6c5caa3e7755f93e769f3a816d83b8c11e810b638b502d903f390fd885591dae921b9f32211e81474085b05af8b954716a0fce4593bb6f89c1877187ff8f2d40e6007310737839e81cfc07141f2821464147407324257016d8465c1a4211648868d7b68174a1ffe3ddb07352c79c75163ab21f23a255c12b412627c6e8b5b05b503ffc1cec85b2039e215647c7a05b60e65047a042d8c02876ba2faa090db1e487ff817490ba2bddc03992f72c7bcc854c1ef3a3ffc0a440a3f199101cd91cdcb46c039e211807bfe04701f0e2dea90cb89e7c465d012a40cd8f4be0800848a45d3a31bd624c04804336232e819bc104542508124177368a57171f238390e10844206b3035ac101c8dd6037701c381074064a02bc2319d17de2b5a085031260238012010cd88cba066f04115080084014245212840920bb9b5c798295c1c1eae3e435a011081b6c080e5d03020e820943ffdef243ffc7bc40e76442dbde091970cc89ed0c3ffc1cecb8b51e378e7782923db584e3013e87b2684a805430f70d16b6f73e08028ba7457b82f5c08302afa1ffe3d1a1ee381cc916bc073c45af8d1b073b43ffc3ea2073c5ec03d2587ff8f6507a3405d242e8af6cc67108d47465f819c056360732429208b24465c331f7b430fff1eca81cc956368cde4338232e8197e066c033c81a18197c37aa1c5a8d1b00e78bd9f1197031bd270ef1ca1ffe0522051f81cd91cdc84b60230026bd140e8a1b090113187a3d0fff7b1b0fff1e8e81cf17b108b5b1e81816d816d40732473b2f4a59c4cf40c273a3d4a1ebf2f4951ffe3d8005af073287ff84c61e9143ffc7ac007325eba014907a3405d1424424700094c8b2a2630338843512351d19740cbf1e8d0149019cc067002e921745459205be0822a1284094c3ce220bd18a5428b047999ac8f54867108ad71e8d017497aacb8bf56108b7a94d3c1229717e866c465d3d4f86a3ab7c5197ee8da19bc22c905c3812410942126208503d251e94af3240ba4bd2a5bd5210a40cb88cbe465d032fc0cd80ce603380f4bc45920b87024c212845c6a105e422f029697234295808c02af45ca30fff0291028fc0e6cb4921cdd0fff7a3f0fff073b2ce21212064a21ffe3d1a1e90816b873b43ffc16bc07324292347e9e8322d6c7a06f22a3c48e9a60e128d6e037f346c820021a891a8e8d4a465d032fc198c0679067f033ec0cc409af44c78132809c02e13101d05b21e6e0f4010a9c095704ad22ca87ff84e7479e633885e652f3d40e64b8b51d34b46c86b303839dcdc14903e9e4d06091486a246a3a32e8197e0ce603380f3790a481a420eb028f3d0ba484a10253016f80920890f452d0221c08b824de1ffe34690e650fff02140f35579803cca073b215c5ca043ffc08503cce42d882d981cec885b0e650fff1e600f3284ea639da68d886fc46fda1bf91acc0d6b06b7037fc0ddc0709694f0fff02570255c12b40732424c2216c0d948d975a560e768290848984af0f148786088ae074f01d601d7404941e29a11e814743c5f7919088702e0093785358510852d0937833ca33dd19740661032e033780cdc0482422f38e782df05d2833c89b7820022e990cb806a2533d15a0425b029580cf2948f0cf50c6e453d814b012948b8f0c833c785e3eaf1f874d27d42174c87fe5c15040042452197019940cde040721241112c498a3c487d4216bc3aba5636381e452bae46825c082b9e3a2d118716a842811573a6902e8a31bd7736913b1c1d0b2778c705591e33a2fd817ee2faa4c9322b197d3c5c8836b68aeb4cb738e99a348ed740ac22faa15d50b5b05b5016c80ea88eae442d8156468d23b5d1c5a8bea824363aae46063a1e08028408040b824a868a08d7b46bf235fd0d80b44606b3035ac1adc06b8037d037fc0e0a0d76038701bf80e140c37461b288f8257419c21c79af0d40b6c1c5a08f40c6745b5021d824a0753a759c3c1d45ad8f0a914740b5f75a53c2849c18e8689c18f0650a320a37028d01d991d9c9a42116488cb833daef9e77783bbd1e0b08c0c1d9e0ede076d3a60828c815100a820a37028d0efc81dac87665164867b477fe88ab58fb8c83c093085301917235984e0206d206df830dd447cdc361dae8b271df8a10a0135c19285585019710ed88cba02ac815840d1c15ca758eef2a77940ed7476721d9934841f4f116488cb833da3be302e9222a9127c2e980931253742b08156415cc868e468f232e80cbc065c067f822ad77a88a5f02a9214e583243b291154ae981c63a12610c0c0530049f030dd45e81742777e907043592359d1acc06b406e581bf01c1c0df617001084891684185ccc48c0c7434100109148ba6423d028e875a4885b1c5a8ee99115e0458075b83aa909008b270336219b919740661035101a405f545c6e174c8c6e5daaa2ffc0c000601063f031fc1f948b27773510611c798c379db881e89770286fc437f269091acc0d6e0291028fc1bfe070907b321ee5186e8c365c8322958257405b203d523f5914d404700230349c8fa883f590ab233591dbc0161155ca8ac61dae8ae6834a234a91974065e032e0337819b4e39e5c783ab276db05611dae8aea82b08ed7415cc855907eb216c80ba485d142df01710162c86964455232e8088206940b0b068e4348232e80cc2065c066f019b85636e37609148c6e5d62a292c149c0a4f048d818e80c780f7e45938ebb1138c2e3c0f2caea2c75643b105d9e2bea90d4485b2065d01f010d1ce98a2e4423194347234790d208691465d019780cc20cc60667833bc0d2c06a206ab01aa80cdc067c0d0981584764c05b20f8104004200a2e990ffc0fff02ac8ebe50b7c05d042e2022a9082c0412441d02039113408bf058da12090c208a8e05f309b682e9216f80b8407c042ac8158415cc868e468f21a410d228cba032f01984198c065c067781a880d54066e033e0bea80ac208aa4200a2e990ffc0441020b0450908248609441d017500bd0bff2731010020800879c5547213e85f548bf605fb81a891a948cba0663033f80d0c0d5703310b84c101c8ac60c93215640f808c4a1d6983d6d0a447d4a096c14120f7c0ea703ee01f79d304df05086813bd4359235a9408a3a8b750320450838321b8245231b974c085b802dc816e816ec091a0247018e418ee3ab811818eda823d0eabd16be07dc570602d783f441bf91adc0709254d07fe07ff8ea29138c1e5942140ea2c277a07dc5c5a83f19164e1eab57d522fdc0d448cba033301a500d520609058321615156c1112164e1eab57d521a891a8c8d4a465d01978198c068e034f01989d324c79835943cfd09f43a7c5be0a10d0277a86b246b5281141acc0d6b06cb8e434724e12620fb8a8e0442d8bea90d448d4646a3a35291974065e065f83318716a068e034f019c00cc410414593ba64837f235b80e120c375c830c368200298c9569415840ab22b9a733a8e0e4707a1c210e12870a46b301ad01ad60d6e035c01ac80d940daf06dd838580d7806c206d3036d80dc0071103870373c0dfc06c01ce1211e8747e90615990a10a016b6e2d6741a05d242e8a16f820c2842809de8e8c8746ac0aa0ce0df1208028af70248a15697462e8b50b840b5f05af0fb7820021005174c8c6f42508e3e0172c094e04552668d0b84064a020b0d1a41f6e84125c79020e8101c88bf02ae01488147e0c6747afa3dad0c62847005ef0b7ec176c8624168d0b5b0455a10a0277a39e6574621245d02ce7d4200c16c873fa8b9a04a70305c14cc055246330c9b8200a31bd0ba08642064d0325c0c9439f3420b020bc4ef42e9d08d41f9b454b029d80a7206344271014080c6289db49c302edc262cdce009148ba647db21e7968d204fa1c6e2e2d1181e060805db216c817be05f007dbacd6473a004904a4da11b85a76b16a18dc8cde466fa19c91974065e0663019b00d6206ae1c5fa19050a900a7f38e910614200a10a020e013bd076b2e6d9736e84911a2a04f1d9dfcc8b824c43b5d164e39a402e92c0a9080284a10248822a90b840561020b01db1082485ae041d0e60517ece62a16b6399f5746212840922e60a1d9484fa72f30c37461b2181818342303732f11632271391f1cb72124472ec0ed75cc5879646f820eca427d0e42516b6e5e67308e4260800b98157d522fdc1a94afb9324d0b5b095339809c998853d0c4c3b2909f4397949dea10d00d648d66721b0ed645938e4cd358c1005688c321b57bca4a981acc08aa420b365d9ca62d118408a321b57bca1850254c390849de835981d968eca45ad83b590da40dbf027c89ac5447c2faa43512c85419740498467f022a908028441020b01270093c140719448ca283b343b5d72128b5b1c9e210a03cb237c1076523b5909f40b271358a2fd817ee056e02b819268200ae4d9726035ae424c2203db31479646f82392d1dad0bf605fb864b929bce49c1dacb06402b082c9c47968bf605fb864c129bc4ef510be06b246b3a35980d680d7b06fb2f719c59a10a0721893bd421a0217c0d648d6746b5281141acc06b406b5835ec1bec0d9709530bdc90922d97671f88b5b1c840e419c79c31bd3c48d27a0df88dfb46b3035ac1bfe0705038704ae8447c19c218cf38f75c7c0e2d460c8dce26e6ec09e71be38e11c79ae3a8d214d278637c12290cb88cbe465d032fc0cd8067035fb1afb092137fd71bd04004254b8e382002122956360490424124ee153cc13e8182e1e7a71b812a60f3d346b0801048a427d0dff4716885b20cf687d3c1f6eb3591c5f0124119bc8670465d032fc0cd80cfe065f0e2fd150c08aa4200210050882041602752104912dc083a101d2c2109030ba642370526d5972ad3b42ea025bc179605e65b7d0b0f689d322f6fc51e59190d8df047088885b02148215c6f548fb643cf2197119768cbe4330213e81974065e065f819840cd80ce6067f01a300d280d06034f019c019f60d5b069b0ac6c70ca38835c44a12846fa4b88d02d90fb79bf02148808dc19871ebf048a571a8124114b405b20e4a0fb782452e1c509422e3502482e16114b408f7049b0117809d4859a04b782aec0b0c8b0e42c4016245ab412296fa484991c0d012411f6e99ee451f814881ed68f5f446d998785ad823ec70b099ee451f814881ed68f5f425b02958139c84e0422612a58245231b95c6a0490452d013a109d4893742702d5f50b7c05c004ef82f780ba48641437e219381acc07050c2d380145ad8e10016be1e7a09f40b5f1c1621284091499ee451f814881ed68f5f425b029586fdc37cf465d0337856360490445d811c023f4df49093219ee451f814881ed68f5f425b029586fdc381a07dba11806fea048a558d8124111b611fa55de0b86022b21749088a049c037e24d311acc06f4166d048a425b029582b409331433ca19e93bea2296065d0197809208cfa067f8221cca2cdce00f3c84fa0cf7228fc0a440f6b47afa12d814ac37ee15c6233790ce28cba0330819e419fc067e6fcb066c466d219b91974065e0330833e819fe0cf704e7226bd131e1382534e149b6f950c6f4cf68690808ac893e02e8219580b9886fa46fb235980d680e1a038011218200ad6b9101ed41e0cf20cfe04d7a13a90994b8d60914a9a71536225b845f212bc136f048a59ac8d1717d3c10056ad4880f6b3907fe07ff03ffc0fec0fee07f7a1fe01c9e072803ad03ad80f0c0f8607d303f6c0e7cb7a942a70255809588b2a580e10021ffc36804248812646f3885191bd001db91474d9fa1ffc2bfa03cb2d6a8cf7431bd1ffc374903b72afe80f2cb7680f2c81e856f0e0fbb5ac1a111411940456436021ae00e140c37490c0325c8a642b5c20c20ffe061bac86c0c0c07e445938ddd13250865c4331232e8198c068e06a50bea827628b5b31ff3772429099ee87ff01ec9096c0a561bb622d6c9d8c63f15f54995442ac10dc87ff010a020e0886f043301ac90d6c8fbb46b3035b81af606d206df838381b7c0c374953018180f42a23e1944813e811548441024f012706b6007b24a03a501965b833fa1ffc047a1b5f0dc0d15ae367e44d50dcf83cb2321b05afb73885af8dc210a6037361b9c2b8f117ac8f2d68d2beaa08028ba7457b8d1186e2a8e0e4707a35980d680dbb06ef81bc81bfe0d9b037001c4415ec371b1b822109011548591449f01848178e860a062b8c9b8200a31bd105e082e189aa1929ad8430dd254c2f7946b301b481b7e223e0291010056e12882f0417050c9944a27387ff01ec931f494fd5f552e6708030ffe07ddad9f40f2cb6d8421a04ef50d648d67435b235bd408a0d66035a035b80d700d7b0369036fc1c1c0e1a0383036f80e040c37461b24a9825740606111f0ca240f4299c2027d022a90882049e024e0d6c00f64940749f4a2d6c633c10051ffc35834407820986a1004451a8a21e8508ac84fa06bda35f90d80b44606b3035ac0d7007e446ff81bb80e1c070a061ba4fd516b6d7ba08008401424522e99174e8c6f47ff010a06d040fbb5b3e81e596b068429042b8203c6a10044504072d4510f428456465da32f90cc48c1a027d035ed1afc86c05a2301978197e0cc606b3035ac0d7007e44683019c01a940dff037701c28092092ba061ba1ea514dc044c04f3a1324176c85e40cd302f1d0bec0c970577a10708a643ff810b6d9fa1ffc367b1583879687ff0d4fc7ddc10051ffc09aa1b252203c6cb8842802170217c6b54076e47ddad988093084a105af8d6e468d207e457d50c0c13256894e029108cb88dec1b2963ce0d666cbb0522062b0636857bb3a787ff0d41d0942321b0455a1f911af68d6603650d6d46c98b64f442db64d87ff0d6e46b063eee1ffc165d0edd0ffe1b2221464147435aa1b1f876e87ff0d8f80edc85241ad3048b5ad7410010802848a47ff0d7406b5c84a1190d81f916c2e885b02148215c1f76880e5ac1a1971197cb508065d032fc0f428cfe0338013e85c6a04905ad2829686ba68d6606ff8d664174e8c374303013a96afa8bde223d040147ff0d6e41f76b5835ad28d74d1acc06f4059b0d7f116b60b5e02bc21fa91bb686ee42af01ad01ad60dee06bf01c2008ac8c37420c888f82d3410051ffc35b907ddad60d104c350803d0a13e86b4a35d346b30d7b06b320c36460d35e58200a1c391c3c8d6b06b7035f81bbcd64e08008ffe06ff84ae80f5291fe451f8c4980a4407b8440721ec9131e0a6a044b812d8135e914413cf040146bd83769ac9c3ff8085035ad03f22d7290942d6ba1ffc0af71adc83eed277a84340359235981aee0d7b070716dd8200277d454ce29a704072ac6c8cfc2d7c60142faa3c930c4f18cf0ffe028c828e86b5413590edd0a175ac6050c91bb04988200ad118408a7e4a1ffc0519051d01db93e9e41c2174e88ab46bda1b01688c0d66035c037580e1449fe6b22ae061a878c36838421c291ad606b8037701b0015de883608ad08ab46bf235ac0ddc0b6a0af10a3b0a0504b6052b0a0e820021a1968b48cba02148215ccd244184186e8c36482c837fc6af222ae08008ba644b7825b884942e9d0d7c8d7e435a035ac0dd406ee09faad5b815de85f6223d0ba7457b82f5c16ce2afe08028ba75aaf010490d648d675022835980d680e0e1a3ca375c93fc2e9d18de88ab46bda35fd0d80b44606b3035b80d7006b9037d037fc0e0a06fe0385030dd186c92ba1aa2a7539094c0656030b2a9d095bc31bd24a042561ffc0fee483da2578830c2e9d1ffc0fff04d50d4d50bc00ebb07f7239fd12bcb9861ffc0fff1a948d48d1d3e077c07c3a1ce112bc04380455a291c8f3c3ff81ffe078503f7239ed12bca6761ffc0fff1a7f83ad81e1c073e421c0ac1d0a9c09560256012610d94b4ed1b2f10fc15df0c364707235980d9416c709310ba742fb022ad1af6b44606b30375856b4b8f0b0442bdc093086ca46b3035dc1af60e0e107284568200a2e9d1ffe34f544b30259c1cce895e021c040544ddc3ffc69d0873144af010e1a68418d90c94174a0b342d5e1acc0d6b06d5038380e02d30669b2895704ad01538093086ca46cba35981ad60daa0707035a80e020c375a37b4839a682d345a37c31bd334c0c9702a921741129c4942148e7d3e18deb49005b50291c0ba49a5e470d21c391c3c8d6606b5835b81bfe070806d70d20c61bc100109148d37469d232e8197e065c066f019d0101c8490558d81109723423d811ee045e584304004245222ec117c402e1acc0d6b06ed038380e020c3749fa8c3685d321a200d440bb6462f34938338246785db4325c2e941914320c12295c7e048059ac012410cd8ab1b02e301131542c26682894118008e023fe0df88dfb437f235981ad60d6e06ff81b581afe0709061bad20d1156835a174e84de44df2a9d00bd82f1e16d6139d08e004bf02444172824c42e9d15ee06e906ed0383815de8578461ba2f5c0b622afe080284360219041282d89f508240abf38d01c10010d448d4746a52b7c519740cbf06630237c0cd8067003310bf384074236824842bdd9e141a191a1c8cba032f0337819b4b85e0930906142e505608ff9c1005088022aa08028fff0f120c85468808440038a222a91af686c046b301ae01bfe070a2481040147ff8ce69115c0459022d022d80e8c0e9e03a901d601d740761020481030092404940398ad0a99e4435980d740d7b68190af709532b8f01c1c8e0f438421c251acc06b406b5835b80db806e206e3837581bbe06f206ff81b800e220d76036b01c381b9e0af619f081d21681605d245b5021d8455ccfc9152c0522051f81d311d36847019fb031b90c8a05c20757211800900866c465d01a201ab406414317014d828942638131e0e96430a09ee8637a17081d5c864a09c3018d90e988b6a05cd011800ea89d6818050cc3c1d2ca2901076a29c8637a291c67b6b3cc432502da831b42e9d0ba485d042e482998182e0c9b59df231380c280bc7445521340137489d609ed0c6f4325018d91734779a0e94b3af4523867b415ee33bf17bca35981aee5b7215eececa174e8552453d2cedd0c640c4e08bc8a2f85d3a326d0c68860a03180bc78707a1ad00d785b720e9084fa19ce01d51645e8b6a02e9217099d2c35dc1af65b7218de8eae59ac8ce7c401aa3300e110a3f16f5211c074dcc028661eaa3a1ffe331e0398039981cde0739073d039f80e82334b07352ce140e6884fa07ff8cc881cecb00a07ff839d9661e9ac61ffe0a470fa788cb84df8073c59ac8cdd166f685ca242d0fff024c224fc0ba48b6a073b215659a643ffc0aa4853419b08126162fc855802ac839d916d405d142e92172420dab15206b5830d90ddc0b1e0aed0fff0250829d80a72105e4735a39b908e0cd6214b4b8fe08008cde4338232e8197e066c065f0120108c008bf1738213304074c5fc24c41005174e8fff1991039d963c892a647072383d0e108d66035a035ac0d640daf06ff8381c0d780d9b06db01c440dac300a198781cd1148e332e024c214c98e3c31bd15ee049102e5078cc0ba084e205330325c13b684ee44bf888f85b5017450ba485ca208b2b07198c2c7e116d405d142e53064990c0126109323219198701741127c31e00a222f79972aafaa82e4810056436b22e46b301ae81af606d206df8372c1c1c0e1a0455230dd186c8441020b01278127c049c0303088f8183406140309021d90ba4883a02d90ca24651432af19660cba90ea00f77657d040042452cb6c657c88af022c03a3d1d4e8eb7075f81d250900aa8e43362494d7d54122918dc8a4b02930293c0f8807c903df23c7d0f3887a6570b2aa395518aa835f550f9f07ef03f9c0fb88f2a479fa1ec55ef084fa052b012d85f5484ea484b06a282452ca910f228f3a43d7213e814ac04b60275233f919fe8cba032f0337819b493de08008ba64258012c409640ee643ba2aac909f40cff491e89af992fa2e9918dcb27819498ca5118740c3b030f030f817560bae063b01e6557e02a8e0f49328063f90ba64637218080bac07a2479723f591ecc90aa650f05220a190ba742f604c482002118014ac04b618ad0b8e860bc203a64da2faa02a9218d10a6830755939a1451539412291a8eadf1465f811b8928c10011e34878e578a0c1783c56203a08008522051f8c498101cb26217d503c691e3c878e42381e2b96f8abe9c08e03dba1e4c87e003ef01e7909f4322f4200210056436b22e46b301ae81af60dcb07070386811548c37461b21104082c049e049f012700c0c223e030a0184810ec85d2441d016c81f6eb23202a9218d160ea8514153903d7d21440460025b0295862b44266147e2dea42380f6b94d3aa0c8200a2e9d15ee0ddf0379037fc5ef28af60707a299c170e06b4186121c4408480591430902f1d0c1489d220c2303211570b6a267705ca1907a2da82e8c1b291b2e8d6606b5838380e0249020802849102e50c819101e30300e9fa22ad152c67b615ee320046b3037581bbe06f2401d040146bb835ec615e94d263c887a24797213e94b04c79c08028af709532b8f01c1c906146b3037581bbe06f2057b08bd4093085ca17bd21090ef341b291acc0e0e254d0fff18138c44063be39de22381c2608028ba747ff878906318b1b9039a2291c3e9e22c90953212611c1c8e0f4384214c81acc06b406b5837fc1c0e0d9b038881b58170e0c1702e92326d0c640c4e05e3a184863760412589a825fc4df426980ad217ea254c8e0e4707a1c251acc06b406b701b280e220dcf024c212640a640fff05c38305c0ba485d0464da16c80b880c66031401cf10aa48736514e014d008c00e6b5541014e01cdc847016fe8120161b6066c465d0333c19bc0cea02270ac6c1294417a1ffe0e6a58c40aa3839a43ffc148e1f4f119708b244df80498439e2156414ce0af702a92c4600800840145d3ac5485ef28c36461ba35980c2806120369036a81b7e0e1a111f018d160ea85140515813791374882f04b5817b0082484c6441d0142908b8315a0407219715c4432fa110c082b4663a19911974065e066f033697e741005174e8af707072383d0e108d66035a035ac1b8e0ddf0379037fc0d7806c206cd81b5815ec0b87189c048f009bc89be48d481049337c29ea0802b135189984128200a105917b41005174e880f02120211c5572859144dd223590c2445f611be2df116feb0db824521971197c8cba065f819b00ce0149b158d8124109048481445d811c14d4c309c0b920c364707235981bbe06f2057b059295838c3681e4ea3cb571e0c4244592ba320800848a45d3231b91ffe0522051f81ec10f6c84700e748b7c45bfa305e186d82039117c04b80240219b119b4866e465d019780cc20ccf066f033a81ab406640687033dc089c2b1b0c02226dd29320442053f01508176c849044a522839171c0c460c8305645ff11e2418660174161a619ed1164b02a82372e358200a1530619e880f606d200d470723599861410050b9230ae18592153061848d66035d035ec413422ae080286b203650bde5082484984707a1c29088a0b87035a01ae01b3606c00250220b8455c10053e9e19ed46df13c711570401441d0203c60e226fc0cf688cb84592302903ca222ad1154849842ac8be9c0882049e024c8223809380552478d28a214e020d6606df83868174c8c36461ba18500c240606111f03c6d0c6884f8183aa28680a28050a03c72118014ac2e2402800c1dc0ae88ac705db225dc140e84ea4687a32fc340434795556492e14f4863146e5235ac38641001152c054c0291028fc60b4078e478f211c060bc080e4f1583c69254cae3c0707222a91acc088e24cf065c4f3e232e80cd8526e60a2b05746b30e0e8953030d9551c0614079ba73a479b410050d940daf036e037fc09309240424c8383d0e148b87035a01ae00ba486c206cd81b000b6408d60250222ad4538088e04238aa3809c209ea1e6d05d05818022ad211c0d7b46b32f798200a10903fe69ffa06b3038389204415c455467b445da22ae094204914a6b04fa4ea707fe07ff03ffc1fde89fe0e7d07fe07ff81e2913fc399e0ffc0fff038a227f872d4aa387a3435980d644ed2549a1422563692fe5fc1040042100108409028a8e158da4aec4db41a891a8e8d4a465d032fc198c066c0338019885636040057e71f2689da127c854709b78d0981369136eafcf099d048a45d323ffc5f022fe008d0219b10cdca290065d0198419940ccf069d81a400ae8855a02ac82ed90b3409971319210890948227a174c8a8e158da3379197406790347026d90ae889972633065c465f232e8197e066c03380ac6c8d0411c0cf04bedc245412295f8222f90a4d8124119bc8cdf514b032e80cbc0679033c2fba8336219b945200cba0330833bc19ee04ce09b50cc6055b1062917ca4f782ad015643284ae4542cd032e85bea866c034f246810cbc0cdf56370ba645fb02fdc5db410010d448d4746a5232e8197e0cc60336019c00cc42b1b54f50bf605fb9926837e2ab186fdc65f80d1c86904348a245809520cba03308331855560cde067781a580cdc067c026d2649409029a1302672251c0944056247350b270b9102c9c33b89e494348265a09dc42bdc918437fc9204aa3879fcb9845cba842817318ac1d7b7c1261115492505cb50ffe074783cb80f2c8f2a038d01e395d2e8400424522e993e9e1a42116488cb833da0b5f17798bcbd09421f5103ca215645c7e0490466f2337d0ce0af3d465d01978197e0cc7033601a24197c068404ff8237c5c6a080e445f820ad0904aa9d453f817c00be42e98050f8f1e82002100519bc8670465d032fc0cd80cbe02402bcc4101c883a3f2508bf0fa88794820021005093084990298015490a682f16045521104082c093e0209217410ba4883a02e2016c80f288559173c0100156362e68575cae71846f822a90800848a45d323ffc0882093e02e9216c80f28847002370156458428f1e424822a3811ec0538066f2337d0ce0ae1d078da32e80cbc0cbf066381a380cd00cbe0407220ad5d88aa7608008401424522e991ffe054402a2814f8400488aa4220810580824883a174c0126109320530049f015490ba085d2429c017100b640f1b43ca215645d7c847c02370124119bc8cdf4338232e80cbc0cbf066381a380cd00d06065f0203910568bce0ca122f7c0be405f104f3a2b99164e226e0800848a575c820395d56402a174c88bf047f219b119b48cba032f034ec0cc8082b45e7065090be005f116b5040044072197119768cbe465d01978197e0676067f033ac19f62e480ca2a25290c0c044c061ba9c04793c14e48dec3c695c780a5f0fa788b24465c055245af8ba2d40048539117a8498820021005091488aa422082238088c0498420921284129c0539041d075801e3c8794571f011c009208cde4338232e8197e066c065f0a9e424045ff43364337d0ce0865e065f81a240d0809ff143d22f71c1f24f709150412443b28310359414e424c4ac1c0a441e3a174e8c6f46030ab40797cac1c0f1c852233dd04014222824f8082493000ba10ba646372176018f4b11209148490571aae4689fc219713cf88cba0254819b047fc2e99179c25ee16fe24de174c8699069d81a88176c859a5beb0887025501179717c1b010d70b87a11be046e171a8b8a908bcb8c60800848a44430221c805cb8a909540b7f0241224dd19b4865e19cf048a5610a1241151c0cde484b04e88683a1a1119740cbf0336019c170bc1c2895341a091a0c8cba032f019b019be2b1b090504f8084024420274425b8110c139a203005380aa50460024024ed8282c16c40b84b7ca176c86a2465d0353c2fe438390e148d66035c01ac80d80a64a186e91fc24a105385979069956f7869a869ba1a711974065e066f033696f5c2e990be005f10b5929980ba506a246a3a32e8197e066c03380ac6c240c2e9918dcacb9569da17500bcc0bca05e702f2c5b7c0481424021520150c2b1b423002ce819bc8cdf4338219c50ce48cba032f032fc0cc20cc6034a034bc1a6e0d5e034f032f81a4e06ae16a78b6310c90064142e282d690c5ca6a61acc06b2277b04004245231b90cd88cda466da19b91974065e065f819840cb80ccf066f033a819de0d0703440346c0d240696069d835680d6006640667034381a2c0d2a034e0357c1a2e0698067b81aa05636049056a28b5950b502d8905a3222fc101cad8c444b0252914f60540053799a783ff03ff81ffeb51e08008c6e43ff03ff81ffe0b7e059d0190514de0c9e03170194012948bfb4280014185ae08402020f02258135e859402bd013e80888161208008fff0407220ad110c058102bf02978162c0549427c844e8200231b90ffc0b5a56a7a2df816740641453782529107c0568422601628194e8a8705478283817f689ff04d7a1440267410010ffc0ffe07ff82d19117e080e42b3016500af42c1a18dc87fe07ff03ffc0b8c0b8e02ca015e80c828b7e160d048a45d3231b90ffc0ffe07ff8b4610b380b3e059d812010cd88cda466da32e80cbc0cbf066f01a481a7606a206ad034a80d30049045db217c00be20b5a42e302e380b28057a0320a191858341001174c8c6e43ff03ff81ffe2cd90240a120129360548053f82a18151c2b1b4230022fc1674059e066f2337d0ce086714339232e80cbc0cbf0330833180cec0679034a034bc1a9e0d5e0665819a01a0c069e065f0351c1a4e06ae040722ed9159e05f005ef817c816b4842242ff226bd097cacda0320a17140b28057a044f22c1909c813c60c1019220800848a45d3231b90cd88cda465d019780cb80cca066f034ec0d440d5a034e01241176c85f002f9017c416b484a405c7010880c82880e45bf022fc0ab82d1a0aa49018442fa081820021229174c8c6e563aa17c05932866c466d232e80cbc065c066f033a81a7606a206ad01a705636049045db21798179605a0558b02df8101c86414329019441294883e16ad040045d3231b90ffc0481424022a38563688bf066f2337d0ce08672465d01978197e0cc6033c834dc1a9e069e065f0351c0d5c080e45db21798179c0bcb02d022df80c82865105ab22fed084226be08008ba643ff0b1680902848045470ac6d117e0cde466fa19c11974065e065f819e41a9e069e065f0351c0b58880e42f881084176c8bce04d78bfb824522e9918dc866c466d232e80cbc0cde069d81a881ab4069c0248216b116ae85f105c702ed90c8285e605e582df82d042e9918dc87fe07ff03ffc0bb2061c061d030ec0c3c0c3e063d818f81cb60e5e03b083c5c1f2c07d907f501ff017560bae063b03fe90ff08741465b8257813fc059915fe81f8157feabf2582d040042452237c08dc0490466f219c119740cbf0336032f953d410010ffc0b6a1583817f10f328d4f4354232e80cc2065c066f019b8580aaba3442b810a4407431bd3e9e1a4209de8174920c2414e0ee28b6b274b2bf303b8a14915fcc21b892c416d83e9e1a4209ce84e5520e0470257e08a3a1583879995cfa2c9c0ae20ada056f03f395798866c466d219b91974065e03308197019bc0d3b034e01aa057ae87fe0291028fc17f487b455c00f768200212294df81a4203f62ac680b44880e422f0124111b416b2576c2bc9558b2827820023ff857788cdf433821978197e069e0350832f8101c93b802e4263282452ac6c0904a6fc03f62117927bc10010ffc2ba3466f2337d0ce08cba032f032fc1a9e0689065f02fe9147e052207bb21ed156e82b86101d0a3f029103dd957181ed20800ab0703cca216c56e48a3f029103dd90f68ab8015c30ae3119be8670432f032fc0d120cbe15ba080e82452ac6c09048481445d8236c248412e0117c0506424121a19249eac6e0800866c466d232e80cbc065c03440343856e8080e425c022f8283423780994144634842b1a15ae83f39567cab3c02002aca0101c8ac608d022a1856368cde466fa32e80cbc0686034f0141511ec16b208008ffe058789bf00fd8855915a38ad2d09522b1b466fa19c10cbc0cbf034f01a84197c05c84c67040042452120908bcac120800866c4337232e80cc2065c0348020390ac82b9a1f9cab374336232e80cb80cde158daafb82002aca0101c8ac608d0212a856368cde465d019a40d1c0ae642ac8119011be120209148cbe465f819c0563604824a4d8124108bc07ec4eb0217100ac245b649ea122a156c2b160fa887ec86b32068845f816890d38865e066d08be4091488bf0241216890952196b1a6f1d6042d9048411e7c291c3e9e13b4340511a050950400432e03378101c848a49dc01209117612420800880e45630468111be066c488c85ac823708ff82b0811c016ac85c63cf90d7b46bfa35981adc06ca037d01bf809308b86092805d0820021229110e088604072197119768cbe465d01978197e066c0697019c0092084a90240a251c09442c6a101c8ab655590c37470721c291acc06b8035901b00276822ae1c1c870846b3035ac0d6406d609da11b383ff03ffc0e2885991cb5040145d3a259812ce26ea15ee0b870533812810aa4844849da123c8274a15084e7c365d20c88d6b06b513b482b08ae68200212290d1c8690465d019840cb80cde0337020390920841427d508ba0f1322f9820021229174c8414025e02ed90d448d47465d032fc0cd80670117c812090952124209f4a646088222aa09148fff033403368113684a90251048184a5232e8675419786a341a891a8e8cba065f819b00ce004824254905e8241222fc407410052352882f1375044809410ba745f70c3685d3a1b481b7e0508428522f6c2624122954b82a6749ef055242980498820022e9919bc8670465d032fc0cf20cbe06a3826d93278a67a0800848a444382968095404814241222ec126c045e1516aa9310cf28cba032e1a03835a06e0820022e9918dc89b64c7c020fc101c865c465da32f90cc09df5065d01978197e0661067f019e00d3c0cfb06ad834d8099c84e002cd02b2c17ce04e842d5218200b8a19061ffe0fb643f123aac1f960e7743d8216c4543a18f803db228ec3ac0a3cf4fa784ef490841ff81ffc0fff033ca19e919ec8cba032f032fc0d240d1a069501a600af4059402c2a303d4d841001091487fe07ff03ffc161e29ed14e7219e50cf48cf6465d01978197e065c066f01a4819fe0d1a069501a60101c857a02ca04ee009208887052d0a6c1181e096f09d507fe07ff03ffc110c096e04dba19e50cf48cf6465d01978197e0cde0349034a80d40069802bd0165045f20400424523ff8092084a90241220a8117e05844583a18202e0c100109148ba644db264f05380080e44cb820fc27700bb64240a351d0954494a091487fe07ff03ffc0cb88cbe465d032fc0d1806940697819c01a4c059402bd093dd09148887025501209126c045e055d8b078291028fc7ad41001174c866c4337232e80cc2065c0351033dd18f441fc5db43ffc0eb20e7b47dd266750df886fe46b3035b80d640d7f09de88ab856b8a62053048eaf078381f040fa007f007f526b1852501d381dec0f7a03e303e59358c100109148ba6540722c3c52c084050203022b8115e0458075b81d701d7e04804336219b9197406610351033dc0d2009b64ad0064f01d2e8bb644cb017d01d348574451d815644df81d5a0800848a45d32a419154e05540555017680ea40f7707cf81f501f540faf040382ebc0ae8868e468f2347d0d208691465d01978197e066106630337819de068206ab0356819fe0d2a068b819b80cf809b644dba56800f5ca93044e3813900b0c949b0248212a93d6412290ffc292214862221c1394049042548a45809028c1f02510236c128ca43609148c6e43040272c0c82a9160248212a80904845e03e72148937e4122918dc84a90537812050a9288db02510327c13cc133a091484e84543029680902846e09210400424522e9950ca28f04258012c80ef40f0604dba19e50cf48cf7465d019780cc20cde067f819b849ee8887052d04e6824522e9918dca88014700a375110c096e04dba19e90cbc0cff04e7a139917fe0a4b4d630c6e432003f79358c100109148c6e545d2292c0f88048c048d894884926a8c402ba215680ab20aff02c00a2254d820cba04db2197019bc06a204072265c8294a304136c993c50f70679433d232e80cbc1de2467f8303c83641001174c8c6e5358a2ff817fe0eba05d50a2a950f609b6433ca32e80cb80cde1413080e82002a2251974065c066f02039512c866e4330833dc0d2009b64ad0015d109940f6642ac81ee5147626fc1fad0400424524ee009208887052d012a809d08481467fa20fc0cbc067a136d06690336033f80d1c0aea42ba216000ab227d209d1048a45d3231b9149e06024d630400424522e9918dc85f4021089284101c8bb6482601971197c8bff0301032e8197e066c067f019c0293604904443a4cb820021229174c8c6e42ec830e80c3c0c7b031f01d840ff8281d1424a32e80cd806790347034dc2b4007b4429109bf00fd8855902d022dfc248a149b20170400432e03378101ca8261419026d92b40161304c7013280f688f5747bb228ec0c28053804f721b711acc0dcb0707075c42a9433dd0cf886610663019b80d22192502ba23dd90ab20a3f137e07ec8200212290840042104db233dd0cc2066e09dc27f1855b025b83ba609b743f6219e519ee8cba03308197019bc066e0c9283dd9147e9bf2174c8c6e53f7a17600bb20c7b031f03afc1f9c8b27140024abd337892c60d1d040042452158415d4868e434821a451974066106630197019bc066e033e09424407412410954120608008ba653b489f184f9c8679433d233dd0cf88cba032f01984198c065c0335033fc0cdc069113e7a2c9c46328aeb4957812c00964055913e9027390b04139a150c0a56052d26b7877fa77b820022e99136c89b74ad0064f00962096e4f4d0400424522e99154e0554055503ddc1f3e0f9a42ba22c9c0d1c8d1e4348232e80cbc0661066f01a581a54066e13d581241110e04aa0583a24d8241412290952048142510251c58bc1001174c8c6e53bda2c9c465299b405ff818000c020602063f018e04f068421040721971197c8cba065f819a40cd80cfe0347034fc0ce00aeb42ac89e1d110e24f420ad0ffe13bc213a114b4170608008aea4347232e80cb806960407210782c643df81f940fc64733040045d3231b90be804210407292840cb88bb6465d02ffc0c020fca434a02c9c2c2c100109148ba6420281018115e0458075b83aa909008b270336219b9197406610351033dc0d2009b64c9e02ba90be82eda0800848a45d321ff81ffe26b1443d810f810fc087f048f8389d1c540e2f071f01c840e4c072a039622018122e26b2442d89ad84df60bb64351235191974065e0336019e40d1c0694069b8355c1a0c15a0071da14884592232e0d2109c810ab20e4b42d909bf04d90072442b08aea857b815d124360560039229bf01c96a70b02e8216f80b0c860603040312c0b4085a90240a29fc4e08061a49188e0e82e5012610a600552429a09c04186c8c1a030a0279871d438390e148d66035c08a2082fc16c931dc2e99158e26dd02ba21a390d228cba066301a580cf809b64ad005148132c0be6071da38e90e3c8522029c08b24465c055242980126133dc9fa042e2017280b1c1c92174c85590725a16c84d900aea434721a4519740cc6034c834ec0cf8059a04db2568017ce0e3b42d5214880b887582164e0aff039229b042b400e3b4291263b833d233dd0cbc06610335033fc0cdc04e845430295808c8120a181e096f0c9e249244e7c8c0c715c91a04a442686132d22ad810b4088604b7015d1136e8679433d232e80cbc06920332034a80d4006a60415a1229174c8c6e5349a16e016ec0586460782b1c5db4329c320c15e809148ba6463723ff8158e24b605db2303c0bd48586449b032382e0c100109148c6e4351235191a8ea4a1465d01978197e08560336019e419fc0ceb0338033ec1ab609b64b0981084107e041e0270015d115d48559057f8160009d08a86053d8296814b60481129b899780920864145c7094a83ff03ffc0f0807d14837048a463721ff81ffe263045b7816e40b74075803c201f080fa20fdf03f9239e91f8ca303076d2216c4c70253b42ac81fa14c728cba033c8568031f007b147b7a28ec479e85ca3ac12635080105b203f42156529dc19701a76080e446f815905ab410051ffe25ef12498980d0850260e5310a3a380ef8078502050399d0a4805b64c2b261e43e9016d9299c10051ffe05b612968966d1d4c0816039d21490485891be46b304afc0d94049845c3a42d83ff03ffc1db60768076381da81dbe0770439923a1c4a3097ea174c8aeb457521568176c9de242fa032e80cf226da45f62497432e232f919740cbf033c833f819f623eb11e7a47e83ff096090850085b0c9422b7c15b6065c465da32f91974065e065f819e419fc0d4b034f033ec1ab6258b12968973c1db60ec703b503b7c0ee08e87117d88fac348422c94b19040145d3231b91ffe25bc12cda3a980fa40816039d21490485891be46b3011b0257e06ca024c296ac89941005174c8c6e47ff83a380f0a040a0733a1490485891be46b3011b0257e06ca024c294990b880b5a431601914170e064142e9231681bf68bb646b58303c12de070e02f52188463541ff81ffe252f129988bec4b1c0e7f03a021490348422c902e92901c24c44ce420c810450ba505b64b0d04c9176d12d8426c2189096543ffc1d8e076a12650732820021229174ca4f3129da15680ab20afe057f816000ad80bb652a7219e50cf48cba032f0197019940cde067d01a641a760d4e06ad019a819ce0cff03560357c101c859a04cb89570092084720211212905ab431b914b404ea4274212d809c088c70313024dd0a9006480320a316818362faa0800848a45d3226d931f0099705f38203934a88cbb4330219780cc20cd7034f034d808e8859a04a385aa85d3215d124c00ac73bdb05b602d9076c90911f25857b96dc83ff03ffc1fcc93831cf70fff11f8073183ff03ffc0ef80f7b03e421ce127061da21ffe0e674763a149089941001174c868e4348a32e8198c065c0351019f032508c7a0800848a5243a932910b625071279a1a891a8ea4a1465d032fc0cd806790338026d9107e93da09148ab60443025b8136e8679433d233dd1974065e0330833780cc8066e0415a22e829361242090284a949cd046427d504004245293950cf28cf7465d019840cb80cde033702039293611a042550490820021229174c993c04db22ed9132e0ac705f385148101c8574432e232f90ab20aff02c0032e8197e1a54467f019c019f6046e02700124114b413a2080087fe076f81dc120b405b203b621564248a24a1125b0203924c0065c465f232e8197e0cfe067d88fac902c2e9910b4088604b7015d1136e8ac7033ca19e9176c8cba032f0303c0d240664069501a980bd4857a0415a2cfc2c3410010d448d4a465d033180cf206620c940203912dc26de0800992804072159057541001174c885b0575a2ba90ab41de2465d019e4136c85f4021099a885d3216c848fc885b0575a2ba90ab40564056399a885d322e9d0ffc0edf03b823b5d0ed8905a02ac815c915d68ac70c9421989198c0d4a05db2179011568bc7436021848818c1ff81ffe0b271194a10a010b61928432e232ed0cc08662465d019780cc20cc6033c81a380d3c0d3606a5091410b6c07704d0687328200a3ffc486e2418474701df00f08078502050399d1d8e852408df290b108d812bf06b301b280ac2121b424c215642264859a02e20b568200a2e9d1ffe0aab075303dec0fa207d2039d290943b5444c42e942bdc1aee0d7b036301bf008ac91c008930561090da15640a48059a08df211b0257e0b5642e210fa83f9239e927063b6a0ffc0fff120281cc40e700e7b073f81d013c64121b42ac869080e7885d251e7a2e1809427c7620da9117238107fe11f8090011fcc93831db707fe11fa01f200ee087fe090da15640a480fd749168419026728f3627060768076f88fb51f041ff81d7c93831d0f04a102489f1d851f814881d9c8766425b0295809b0898f096521380181e273a47b885b602d9048703b642e992706121b42ad01564176c876c51e7a28fc0a440ece43b322658931c6908459205d245c30498820021229174c87fe07ff03ffc46d62399079d83ba80e3807a1473523d1d1e940f3e44af027f8196e0b270b9108c650d1c86904348a32e80cc20cc6066f033bc0d2c06a20337019f0342623044c928792509520481424122368128e04a204072105009b484ce42fa02f9858dc1ff81ffc0fff027d08ca41c940eab03c003e6c1f9e0fc707bf81f911f960e7743f32257813fc0cb711b0215304696232a4d2108b240930893f0298017490f6085b20ad021f890ab21dd324c1040143652365d1acc0d6b06bd835a83f2422ae110c096e096289b787ff08d9909f423290f8707e483ff03ff81ffe07a14735216647a3c8d780e388c460ffc0ffe07ff813e846520e4a075581e001f360fcf07e383dfc0fc88fcb073ba1f994654a32b119e87b682508124444d2759e080286fc437f235981adc06b20365035fc08248498422288aa851f86908465c0552429c014e41e9ea33342d9077543f1431bd0ba4906d46b581c38d2f4372d1b9c9a3f1b9f1ce831f123031daf040045d322c9c2e442319434721a4519740cc60351019f0327809b644dba2ed912dc41fe080093fd25610c6f429c0154931e68dcb4655124283ff03ff81ffe0f3b077501e851cd48f4747a503cf9164e1722118103b290b6c4e0e3c9299dc4348219840cdc526e26628c0f302704a102489f25825511a186e58552835a0db6841704a0844708aa8637a38390e128d6606b701be81b9e45ee459822e3470721c251acc0d6e03650373c09308a670aa522d502a92372d0dcc8dcf46b301ad01adc06ca06d301b801afe0498424ca2bb8200a2bdc14ce0a66024c21b291acc0d7706bda15682a508b08093086ca46cba35981ad60e0e070d01c048ff4126445108d6606bd81b481b7e0e0e0200a22a908820416024e0223845668614186d0c6f514481310186ea2a40303019241d968eca4286013e40ecc84b6052b04928ad0431bd186e860603248143045380f3649988f4b824528a402936049043382636419bc8670465d032fc0cf20d473427066c4337232e80cc2065c0351033dcd09c182861bc1005174e8af703590377c0de40dff057b02e1c44e204124212016450c240bc74305049011c1e86b403888313864dc22a9093814320802882e020b012811b3686b4035f08aa86430c6f909121be83ff03ffc43b889ef054b845d54436223d073f81d0113ee09fa0735a39a93bea224f42e5039dd164e12ab4cdba1a4512dc0cc6033e09b785d3a16d80ba286fc46fda1bf91acc0d6b06b7037fc0e1c18a54384818d9447c061845f59ba883248c6f83ff027f820e084fc04fb03d591e8e86b246b3a77d41acc06b4036301bf01b3e222b02e8a241c4a7c1ff80b9404a603f322c9c25569c730cdba3479121e8ab604b7022180cbc045c0332082b83ff014f80a82051a1105a27f809f809f607ab21ee91e8e85b6047584a850b9421f70fcd040143ff03ffc1cfe07404737227dc13f405b60475839ad1cd4a1f7073ba17280ba2a1c5437e220b81acc7fce0800848a459385c880ac212ab4347234790d228cba032f0331819bc0cfa034101a8819fe067c0248268a4110e080e455b068b812dc1926460799458637a1ff81ffe21c2073f81d01438ea1a344a707d3c43860734451b81cd90b6c1a4202e9246f5192e0dcf4d8c0c3790df217290d1c17452362243e434a100620e0a18e4359225390dc486254362894e10daa41c10d648d66037e016d82e8c1ff81ffe0e7f10d187408200a1ff81ffe218e073f81d011cee8b270b9107d3c434407344218021a8209416d8eafc31bd1ffe12ab434721a450b6c1a42065d033180ba486a2033e0684c1cd6a04846b3037fc0c9412ba4c450636857b841c110cc06b246b320678200a12290ffc0fff057b83b7c0ee08732476ba2c9c2e441f4f09da01d9142a612ab4347234790d208691465d019780cc20cc6066f01a8819dc0d2a0337019f009209a2050b2235981aee0d7b10aa21568200a2bdc1bfe12ba4707a1c250e1486b406b701ae00d780dcf03600668c1154841608930dcb33470a76029c83b2d424a3b3a1ffe0519054d82a783cb08b270b91014900e6487fe0f87a79c90800848a4292014880ecc92ab4347234790d228cba032f0331819bc0664033e012412b400eca5096a20e8101c84612fff04015076235980d640c170209230dd082c50e609f2098f0ce819d38200a1ff81ffe047a0fbf0400c416e8519054d82a5841c80fcb073ba1f99421020ec46b301ac81bfe041249da010581e4e88aa436021ae107ec20e810bc0f27507c2110411548d7b4360235980d700dff0385028fc0f6c9ce9095d0f4f907b028fc3db4100108e0052203d8279f0101c88be0c0227894240412a82414100515ee0d7706bd83838115484160953044983ff0172841c0a00b1fed040150618834941aa8416106501ae81af608aa043ba26a8f16c10053fe6a0440825040143ff03ffc0e80a0c6420b022a91af68d6606c3836783fb480ca3fe6a0b846b306ba8200a2bdc108c042404a7a367d0da286b406b701bc01bce48ba148e21da1ffe0af70ff0281890b9404a604a703f2c1cee89fe10522217827688867104081ac91acc0d7706bda0648200a3c9d1474207e10408154941328d66035d035ec278e21da08028c6f435901bd0237a04124cd182cd8192c0c9a03d822098105c0416020c03cf9115495a0435f249810d68055906f702d383f1410051b969f961b9f040144078211c40d08d6606d781b701b7606e206ff881b80aa48dce46e7a35ac1adc68ee0a620a66028081384145c09ea3acb0af706bb835ec1b961f8511550a660893040147ff8814d152e117544ff027dc09fc0a3a073f839dd1cd69d39073728130fed480b44016813e0bf215aa0a0228ba1ffe20470fd00e7786b301ae810ee880f0879203a18df1e24101f85d08359235bd1acc06b8070701c08920431bd4072a0384fed235981b96476e40487e6e0802880f1018a35981b0e0d9e023c094f8637a372c1c1c12170aa50fff053b014e44016200c073ba78900ba0a02346b3200f8200a2e9d18de8af706ef81bc81bfe1ff3457b020bc08300592492021928192e06120707a2f1d0d680e060bdd0e0e401b0af63bcd105318df200240151feb1f970c6f4fff01ed91e9e9d390793a4ed13ff61aca146c0a3a078f27d3c9da431bd3fdc1ff346b31d7d857b81c010e0286b406b5837980de248ba08028af703590377c0de47f8e080284160cf688aa85d3a31bd180e0604083da16491c1c8d660de50412457b010902c841ff81ffe0ff603a021f990b947f4e174e8af706cf037581bbe06f20e709cd583ff07ed113de1175427e027d814740f4747ab274e43baa0fd742d907e100ba28f6746fda29582b4084b606b5819e50cf4870e065d019780c6c8d070687018840a001412174e87fe057b87e440f748a360fd0229d80a780f564e9c81e6127688d6746b521ad01ad60de6038301bc4ea1c10053aa608aa420b07e2c080286b206cf01049108c253e1acc0d6e0359035fc278e104a0a7204014ea9822a9082c1f8a46b31f88835903678eb542bdc1aee0dcb0cd1844982d9031580ba28dfb46b581c3831b412290ffc0fff059385c883c9211750cd121a391a3c8690465d019780cc20cde034c834ec19ce066e0248268e409541f29428c815040a380cb60faf01d010f308f674fae07ba8fa5a7ce8fab414e410bc13b4443381ac93ab651123e9e13b4079781e51348405b202e105d28359235981c1c107b2757040047ff839fc348405610f99a17103e74059a039e22d590b64047c046f81749101c85be35b9040045bf8117811fc8937446f81108407410011ffe05d142e827580347005be039e22039117e6b7208008482445d0468040741ff81ffe1f1d47fb239fd196e059904ff11d98f112146415360a9e054b07bf93e041f0e4f8927924148e7c1a0ffc1e3242cc814903b841ff81ffe1f0903a022ca873bc1ff80b320b2b0fcd07fe07ff81cd10b321e620ffc0fff03f92166473d47b190b8805ca05cb07b743d5807fe0f24279c93cb090610455a2c9c1af6852406b301dc11bfe0705051f814880ac20ece43b324ae8186c9e5f4765a1859325084f904c782f78984c7b203c909e570f4a22c9c148e07fe03cc228fc0a440561078f21e39252284700f3e016c827f00794457521180cb5412293d8231ba09148c6e4f2107a4d0b7205ba05bb031dc1f8c8b270f57229180a3c0eda47b7a158408e00b56469da1a791974065e0347032eccd143ca93d5605241db507fe07ff8216c2e4419dc434721a410d228cba033083318199e06960351035580cdc067c0d098679811340b17458d215883084291c793c12293c909e700f39228fc148e0522078f23c9d0f1c84700593815843cf813f8057521a390d208cba0330833780cdc1a390921048a432e232f919740cbf0336019c0092084aa045d88ff8523814903b241ff83cae1e584593815840a480770451f814901d9c9e5f4c94219711974068e090da1564d18c2ba90d228cc6033e063e01d949061254d05241daf07fe0f2481f99147e07b64e9c83d3d11568d7b4360235980d700dff038512ba85939b5b87ff839dd164e0a47039a26d6cf1941ff81ffe1d3f073d01d013c5a9e32451f839b93a720e6b430a078cd1acc0e0e186d0af73c610fff0292073286ef81bc815ec75a21ffe0a470e690ab60443022f812ec04804415a4ac466d41bf13aea1bfa0ffc0fff0e5e0759c1cf40740473ba32dc0b940b2a0f032783022ea07344f09076a839943ffc146c051c073721cd90a7275e61ffe0a3a028d01cc91cdc853939c10fff057b8773d13de0a9708baa27dc13f40e6b4735277911acc0d9e06eb0377c0de40af63bd90ba6432e2198919740cc6033c8352828a4193c176d0fff0ed781cc93a720e6e4e70816412432164a0df81ddd0ba1040045d3219700d4412cb101d0fff02e101cf13bb0885b3bad0fff0eea87380399415643ba088bf0443025b894d447e0eb1c3ffc3b2e07324edba252c0a7805390ed282e9d15ee0ddf0379037fc1c2c0af602c921848178e8631062710b08200264a0101c8ab60ae90af70933235981b3c0dd606ef81bc815ec059243090253d0b2088ea0ad51da7093323598ed14252c3b448d660363016d82444100515ee0dd606ef81bc81bfe0af602c9249010b20861224f5040147ff82bdc3ae08a76029c839ad1cdc9d39039a275f91acc06d406ef81bc81bfe0af602c9249010b2086120384235ac0dac1c7009bd0c6f437e03838841c120132d033de0a62055246e5a373d1acc0d6e06ff81c249204669830d431bd24cc8d6606ff849013aa21c2608029ce1082506140b251cd10e611d4887a7a73a43db41001174c92603abd05b20d2105d18922851483278424a08028af7020921ac91acc0d7706e586774224c31bd1afe8d6e06e781bf88ee431bd11568d7f46b701bf8212a67520ffc07f203f322cac0b9474e215ec059242c8217d8615c2e9d15ee08ab494ba35ed246c736610b673a6174e8c6f457b832d83a5008ab46bda35fd1acc0d6e06ef81bc80e0a0dcf037f02bd88c2c2e9d0ffc0af7054b82a6822ea84fc04fb03d1d1eac9ce003b82216c39d207ba4e7f8253d11dc1cd90200a31bd0ffc0af706bb835ec1b7e06fc0453a17450ba0844942d9020980834041907eba19280ab2050c0930056807b3c1005174e8af706cf2367d0da086d146b301ad01ad60d6e06bb835ec0de006ec06f38229d15ec044942c921641101e734a305a8679467ba32e80cc2065c066f019b8c92c23b84a7c2e9d15ee05b602e8a4a850df888ea06b3037581bbe06f2057b016410b2485f60ad507fe0e6101f99165605ca065b072fd152e1175451d014680ee087ba42db023ac950c32dc0b3209fe33dd07fe03f322cac8cac1ff81ffe0b0f059386ef80fe40740465b01ff838b89c9242a28150438e6117503cc212290ffc05b202db03f5d0ee0856102ac828d80a38057243dd23d9d0d1c8d1e429c832e80cbc1960066f0339c1e8e8490444382dfc08bc24de091487fe02d9016d81fae877042b0815640ae4868e4348232e80cc2065c066f019b827f06bf61acc0daa04df21379098404c1204d06e64cae21ad0098206bc32bb055246b30dcb82e28ca783ff06d6c0b6c1dc2109c135238da8d6638bf04014637a1ac808249c610244a1064114c8d7f46b70373c0dfc69921b1e8d6b38bb0dcb037e1a648d330c6f8200a1ff815ee1c1503b826d6c22ea07984e15071051c348e1b4387238791acc06b406b5835b80d780d7e06d702299137c84de420d065990980112618de8c6b4d4d063686b3035ac1b540e1a0380831ad352018da38588e1b4387238790d680d6b06b701af01afc0dce06d71c2b8dfa86368cc809be84a70706108028af7070da1c391c3c86b406b5835b80d780d7e06e7036b8114c99a304df21068224c31bd18d69aa50c6d0ba743ff06fe5094c1a4e4244227bc22ea89f6036321b251eac8d66035c037fc1c3e0c6b431b231380c500c4f05e3a3d9d1fae8630051b8156436e41eea37da1bee031b26c5c18de864a064b02e7d0aa48dfe435c06e88d8b9b5c8200a1ff813de117544fb03d5937ac8e1a470fa35980d7006b2036481221091288ea0475810490f74882604678146823f06efe18de87fe031b218840c940628062782e7d1ece8fd746fd237ed146e0559035a035ac0d840d8f0244a117011ae91bc041319b7890e0fd78637a3ffc196e1b7044f7845d513fc09f7073d039ad361c1b5b039926e20375c8d6634c306b206ff82e9d374e06364dc9831385e3c10051ffe070e470fa35ac0d700dfb036482e7d091085c20475023ac0e788412473721564104c051a08fc121b87ff831ad0c6c86300627839b90e78851a04c78156433a0486e174e8fff0253012210d8c86c946b301ae01bfe0e1f0635a18d9189c0628062782f1d0e6c873c4318028dc0ab20e6e490da263cce843ffc33e219ef0d7d01cd1361c1b5b039926938362e1b5e0db0a35980dc40dff368f0c6f46e583868d2246d70189c18da364631be0800848a442d828e82e4419dc4347234790d208691465d019780cc20cc6066f033b81a54066e033e0687024841229174e8fff05e3a6c980e64885b051d05c8833b8868e468f21a410d228cba032f01984198c0cde0351033b81a54066e033e0124134721a204255039b914ec048144d3818c0caac31bd362e1b224d33870e85d3a31bd18d6863645f5832580c920552430ca373d1adc1c2618de894b02442363d0d928d6b035c037ec1c3e697e09148fff02d9016d80e78873242b08156410b60a3a02b921a390d208cba0330833780cdc04904255011782414100109148fff0d4281cc935b685b2039e215840ab205724347234790d208cba032f019840cb80cde0673819b827f0049045bf812a808bc1a380241220390a820442126f0ba74637a6aa91c34870e470f235981ad60d6e0359036781bfe070506e7037ec0e100dae04df21379356e0b9f4d6102f1d17dc0c970c33040145d3a2edc130c05ec020921865133e0425030b214f04a7c1005174e8c6f45cb025380aa4864c030ca2fb8178e861644c30267c209431bd18d686364d4da253835401a90436b235ac1b9c6a7218de8dff46b30372c192c154a18de9a9746b301bf0d48c31bd1bfe1a90436b235ac1bf6064a173f0ba744df269cc26f42e9d0d8c86c84364a35981adc06b806ff9a7985d3a16d8349c1a6246b301ac81bfe1a71436421b251adc06b806d70387c137c84de4635a18d90bf00bdb178f04014637a12210912894b047501049106e09be436b235ac1b9c0dfb02a9232685cfc31bd0df80e1a05cfa192831b42e9d0d8c86c946b301ae01bfe0e1f05e3a18a431b432ed0cc0865e033081a781a6c644218de84a604a7012211b1e86c946b581ae01b9c0e1f02a92325831b41bf11bf686fe46b3035ac1adc0dff038701c248ff428d8c9043ffc0b64073c446f8117847f41bf1235c37ee0ed885b2095f92a183070132409e284d944b709bf85d321320112e04d942782279d137e860e04b78bb682002122934260ecb425501205090488ba045d824d80934080e441f99f8820022e992c261452027c8677c40741001255e12ad040725c8910b6121b42ac81db10b644a4611be203a20b08d6606ff846cd0dac8dae46b5835b80e100e1e23fd0ba644db2136909f404be42ad017a058743ffc1cf485990455a35ed1afc86c046b3035ac0d700dff24010400456302c5d083c083b04db22a38240c26dd09742eda14be154a255a65da0d8c86c846b3035b80d640dff06d711a982cc99a98b9102bad156c66de0d2291f84663021680cf826da0d8c86c846b3035b81b5c09be426f225fc0980659a174e8c6f432a02fac30b4261809a02f1e0800840204b7065d9249c26de080091f80956880e820021a891a948cba066301a380cc4080e495682b18333e1d9220c230de32fc2eda0c9019060c9831be32e0104a0cb8203a14cc154a27f012ac32ed11760dad13f815d5101509b90c6f45bb816f02e841ff80b320b2f1f7f0562030704af42b942528248417305cfc366c25042cac2c8c66342a9425f809826576114c8401457b8106813ae11261196122608c023fe144e06280a1507fe028e03d9d0a60106d03140c9b83512352919740cc6034701988cbb4659c2094223845341001101c93f82db7088e09dd0486424e08a6822288a68475926d833721984348413844f5c32e894941a41090086610cdd041a114d040145d3a1ac81bfe041244d30bc7852f825f832b8154a15ee642a1b968dce46b3035ac0d6406d609da09be82360518820021a891a8e8d4a465d032fc198c0cfe0347033ec0cc40ae6456302039110c04ea4274a13e027042e990ffc0bb645fd21a891974353e09f4096f136f04004245230380c44114242f522d19104e049a118d05b4325f0559324d07ea42ac81584c93432e833643ff80f648a3731f90400442d1094892b0ba682452216c32400490446d93b78200212a809028482446f022e84074387c31b410051ffc04894244223a8082485610467847e48aec16682d6412250910846604678614024c4112445342e9d0d940dff071301261178e98b0062f81221094c32be1ffc05b408fc921b87ff05fc43d943ff82bca1eca09f409b744db225bc12dc4b2a0aa49724314b0896023898de844b011c421145c884074629509308d6b1b2f0c6f429e032b8093093320ba30400427c8263c136c92b60bfe86798200219701994080e4563111a865f8cbe85d3a3ff830fe98a74447014c8318418c446b3036bc1bfe188e05e3a63211ad6070e30050db706e7013b93182154a1c1c0e1a310b0c1631810a7709c50c6f47ff02d7c0b5c076e43f52119831600489483821ac91acc0dcb070d01549195631ae174e86c64364a35980d700dff070f82f1d18be31ae1ffc18a42fe5070e18d7040147ff062211acc06b20365041c009308c170c4a01225091088ea0209216b8119e1faa1b1e86c946b581ae00e100e1f310b0611062f8186518d6870846b5870e870703868182e0c6f4635a195030cc100511d41012114d0ffe05af81db9309e18774c1598008364a1ae070fc2998182e040145d3a61791acc06b20365037fc30849070024c22f1d088c04124475012211b1e86c946b581ae00e100e1f030ca2fac635c1b040d8c06d2036d038381c341846061ba18d913bc8c4f02230227c11ae122611d4104a111c183c0c21235980d8c06d2036d06118182e4ff2080284c54417820dc244c3ff80d6410700c1a818d9189e6002182c183246b301ac820e00c4e031b21c391ad60d7e114d0ba7436d0386827f88bdb0c6d04f904c789b685d3a2edc182c0629031b238690e1c8d6606b581c140e100c37430ca60700b2c185a14cc0c4e031b238690e1c8d6606b581b281b9c5f2a174c8a56027d012d82b4093314962a19f1110c0582066305ff00d220bb642b1103e825c02ad8415c18d90c5205ae0fd504b8055b12be8963080e820021a891a948cba066301a380cc4103e4563080e86b306dc85af876e87ff057940edc895b0b85a2c980b2c059803f223eed2e2a15a003d0a5c882b6e868e468f232e80cbc0cde068381a881a9c0d5a0358019901a1c17640bd001ea52f468441022305ed00a4817c846b301968182e5f2622fc126214cc5f1208008401435901b28bd642e9918dc8ffe06e5838380aa4853803dc218651834145a032282ed90c828562062d92ff8200210050e02870246b581ae01b2e0d6f024c210490942083a0803a203909700ab60230882b860b8400c14cc5e7609f209b7425c11f88bbe85e611b6c86b4035f08a6820022e991ffc09de44b5826dd09b484f902a1026380f52971646b301b280db80dff024c2128414ec100744f725168283a0bb644072265808c2522e174c8ffe0838221980d648d6a46b3035ac0da406da06e58365c0db009de42772126112d604c54271213690bc80a7605db21549132c5c8e09148ba647ff01264111c0532024825d1120e088660359235a91acc0d6b036901b681b960e0e036c0400c182e09de4277225ac098a84e2426d21790176c861944cb013d0b6d42e9918dc90030b9685cb118340c2e0a2d02ed9114c86be435a036d813bc864504b581905136e84da45c7829bc151e0be7194f17171bff1728438521ae00d80229a182e1866090c855246c7a35ac6e7428f83dc42e990cb88662465d033180d1c0d4a0575a2ba90ab40562176d0d6606bd88a6833ca19f119740cc6032e01a44adbc10050938044509ce04868b6c05b9d0922100309d8a5c051bfe968246b3010b882c45bb420c20ffe0b7e04a983d0c100114ac04fa025b056810cf2867a465d019780cb80cff04072221809d48606186f1070424281ac91acc0e0e070d11fe857b858f920e088660359235981aee0d7b07070400c254c044911550ab615d707b8451f0552841d05b002da816d32c7d16ce483821ac91acc0e0e08018c368b6623598b63c35ec1c1c04564a0321818aa0c10050d640412480181114186c92da08ad0ba647ff030682cf284990b4105a942b4016130a2d01e850f52888e030a01f9128d40bb64351232e80d1c13fd07dda21bc08ac86c0435c01c28a2e41229174c8ba747ff019e519740cca066f01a080d4404904b4582f1d0bc80bb644cb85a380fc8861403d4a13e414dc044a13cf08960567011c821143ff8184c061203d4a1f9109f204c8044b829b84f3c10051bfe870246b301ae01af60d6f0209241c088ec3ff82c4a8679433d219f11974065e06630337819f406820351033fc0d22163b03d0a295809f404b60b2e21c050e048d6b035c0365c1ade0498483801490916c1229174c8ba747ff05924176c85e4060782f1d139c84ea430901381110e07e442640225c13ce8a6e09210ffe0b1f241c110de14ce47dda181815940574457521600275441640d94052426b3040145d3a27182c2209bf0b1682f1d182c14ce0209241c02c24844604c395f087ff030980c2407a943f2213e40990089709e50ba647ff056800f4296070b0885168176c86a2465d01a382c2607a94613018500fc893fd0a710fbb827c91ef8b0504018200a37fd0e048d66035c035ec1ade041248380111822b43ff817bc145204cb81ea509b4896b0afca37fd0e048d66035c035ec1ade4cce08028ba745e3a30582bd0041248380111808ac8d7b435f235980d6806ca06db04d650a98277a0d648d660707145c820022e991ffc14b40acf2295c117604aa0241219b119b4866e465d019780cc2065c068381a880cc80d0e067b81a402b4007a14adb856c12b7c080e441d0568428b40bb645ef051480f5286140a6a81f9127fa3eee174c84b80a4c81108141c8bb642f4882b820023ff8164c059602cc01f91263a3eee08008ba64ad5054a4101c9499176d0ba6441d056842aa00bb6425c81369140e84ca0a01158e080304fa025b09b7820021005174c8ffe0a0885140291407a14a7e854682a80883a020105604176c955046ffa1c050e048d6606b581ae01af60d9706b78126108248956022308aa820022e9918dc87fe07ff03ffc097209b7426d22a3814fc0542026501078107e04210240a19b119b48cdb4337232e80cbc0cbf03308337819d40d0706ad033381a1c0d2a035001a600d20100744a52140008880504431202f3c0bd20c4602ba019050b820b8f02ca0b0e8200a2e9d17bc0bc7460b055091acc06b203650104909309003022302558a1d438382006186a08008ba645d3a54a4176c8bde0a4c82039197c8cbf03380401d0942049843652365d1acc0d6b070701c04178e9003060b061a87ff012e4136e84da427c826380f52865a061b238391acc06ca036e0126114ec27ba08028ba647ff053b429f40bb6425c85169136e8dff4380a13e41acc0d6b03d4a35ec1b2e0614024c21f9112ac08ab445524ef4088c0fbb420922c9c1074509e09148d474a369484824522e991ad48d6f46b581ae01b2e0702024c2516809420bb6497f049087ff02f7828a4149903d4a18500fc894c2441d0538828b63eee29aa8dff4380a1c091acc0d6b035c035ec1b2e0d6f024c24ef412ac22ae08028ba745e3a305829968446020921ac91acc0e0e299514c908018c37870721c291acc06b8035901b00277a11520800880e465f232fc0ce010074250812610d948d9746b3035ac1c1c070128b9040045d323ff8093204ac0a0881e85111c14500a23a511428ec14840a4505168176c9499040721971197c8cba065f819b00ce010074254811b8240c12e0117c09b7426d22a380a8409960241219b119b48cba032f0341c1a1c0500140f0679467ba504919740661045f13ed820021a891a8e8d4a465d032fc198c066c033801988200e880e4254822f82414100109148ba642010504828b4146a05db2351d286c8cbf0254925185d3a3ff817bc09970a2902f1d09b487a9460b025ac27f88db6435a0383c20064aea164e50f6174e8ffe02f2012e4178e89b74613013e43d4c13e4099226da08008ffe0593016580b3007e447dda50f427e8510a20061439186d0dff46b3035ec4554509d101c8562032e2419457544ab50d1c940b0d21061a438521ae00d8022aa0d448d47465d032fc0cd806700240a2368803c2bdc11548d7b46b30377c0de40af60b23040045d324fd0101c865c4331232e8198c068e06a5131a85d323ff8132e04c805db21ea50d448614065d01f910d1c4ff6278c100209f404b609fda26dd0cf28cf7465d0198419bc066e27730a5627fd0ffe0220822380f428a56027d012d8249426de096c13aa164e4ab60a64277a14ac04fa025b13db8200210a80858203a22002e9e117c0ab60575a1a390d208cba0330833780cdc1007425484828200233f919fe8cba032f0197019bc0cda0803a12a409048481445f0236840741001136e8679433d233dd1974065e03308197019bc0d070687019b8101c9007445f012a4140e847e446d8500820b08aa833ca33dd19740661032e033780cdc4eea166c169a256220ae0802885f021a041284072401d11b404a909030cda432f0d0e8200a217810ce104a0a4813ad470724cf4830c4eac20e048de0d648d6f46b301ae01c34070223fd13a343ac939b89cca100508b2045a09ce81490487c4d48637c11d8209431bd16ee4d0a267c4e5e127c4e5a0a484e5622f04702267205d142e924e3c20e0106426b30c6f4359235a91acc0d6b06e58365c0930894e23b70c6f464d019282854100526e68459022d03aec0a48090f43632363d0d928d6606b581ae01bfe0708070f91fe89b2a41c10d648d6f46b301ae01c1c0e1a0381041ec0a4847fa18de8528029485528637a4d7d0a5005290292040602a944cf818de8524083204d6516ee4cea245a12620802845903a42291810dc117c09130d8f46b5837ec0e1041521b9693371b9f0ba7457b817491bf486b40375037b816968b4a45ed0abe899c85d28200a10c410d6104a26724cee1acc06b220e10b870ba510930ba506fc437f235981adc06b206bf841c0455c41c437e4295809f404b604dba19e50cf48cba032f033e819fe04e0139d0ba6433ca19e91974065e0351034a8176c855a161d0aeb495682ad840742bad0ab42eda08028c6f47ff03ffc10de0431043581cf9082486b246b301bf01c1c41520d680df60b990ba6432e2198919740cc6033c8352809b084b9176d129b0d65099617d510081a8f04a6093112f5024c21b291acc06fc070704b9c2e8c2e9d11d404a602e8a1bf11bf686fe46b3035ac1adc0dd606ff81bb80e124b7618de849846cb2365d0d680d6b06fb01c04186c9240204f0578461b24900951c1b010d701c2a080084fa025b01361136e84ca042d020392594865c4607817a91974352e15942eda08008ba6426502658849432e832e419e50cf48cba032f033e819fe4216094c43ee088420ae20cc2c6e0920924f0cf30ba7461b2447c61bc17d8427c12e0156c085a026d24a60415c197833242039156c085a15d7085605630aea820022c9c0ac2121b49260aea860b8c3784c7829a84f3c17d856b4239c407417450df88d66036503678129e12621acc1bf2105689b7491e866482e5022ad129e8d7b46b30d9e866f04908637a418411568c37464b835fd2266174a1bf48dfb437f21ad01ad60d6e037501bb81afe070908838579856b217d861b435983594372d239e373a0ad4884e0384241ac26f41b591ad61c220d948d9746b3035ac1b540d6a038091a9846701304090c86c846b7036b84df41b2824c4372c0df812160aa504b609b104ca047384228200219e50cf88cba0663019700d221245101d0a4623dd08d7090d115d45db21a3919741a8a197e06700921113918df0cba19bd067c46630691855b1094891f04ea8275248f833d42168097004621057085602b2057482db123a86b301be82e6441245d3c23282434197867fc197833d413792352465a1ffc0fff0455873e886391258200a2bdc084c08ab46bda35981bbe06f2057b059083ff03ff8242a894b0253022ad1afe86c046b701ae01b9e06fe03850400c0aa49216090c0fef82ac82c9c0ac215ca0c2415aa18de864c186f11cb18df07fe07ff0484423b43fbe23b4482a20c208ab461ba35fd23f88d6e1b9f0ffe07f7041641bfe10030455a35f90d808d6b035c01c380e140c3748908c368637a25380c98154a0ab21faa0800868e4348a32e8198c065c033e0203910ac04c8136d07fe07ff0476123cc0fee07f7a22ad2006474618de91da44a58129811568d7f46b70373c0dfc100302e8232682a9416d88df4418483dc1ff81ffc100308e603fb81fde88ab46bda35f91acc0d6b036b11b3883211ca864d05d0824c2400c11568d7e46bfa35ac1adc0d8f037f016d80912893b0ba5117c091105310aa5048a432e232f919740cbf069b819c0168c8b7f092104de481e89be888b8dfb86bda35f91acc0d6b0359037fc0dac040145d3a1379137c84d2026882f1d130c104a1174120a085408df09030cbf1a8f0401422281270082484864359235983634267c53d42e9d18de8af702e5022ad1af68d7f46b3035b81bbe06f203828373c0dfc0af60801816410b2485d042fb0190819340c2b453b055282610bc7880a0d8f82a9232b82e6413485e3c11591b1e8d6b1afd07fe08b8a27ec13fc1e620ffc0fff03a0213f839a42e9918dc8cbb433121978198c069e06a5016a90c3c2eda18de8c36432b0173120b21bea14d6455a08008ba642b922b9917ee085a042b109285ad234ed1a7c8cba066301a380d140572457321358289411591af686be46b301ad00d940d9b025004988341232e833cc2c390ae48d2a432f0d1e823c890e85b5843f0577435980df406420b990ffe0895a44607d3c1bf120e212621adc1bfa0ba28dfb437f235ac1adc0d8f06bf90de87ff044601e1c0524082c837fc186e8c364890a405038742e9d221c31be184c060a178f044508ad0d6e037f110f82650422865d0d3b888b08ab86b58d8f86bda35fd1acc0d6e036501bf809308b870ba1060a05e3a2fac0c9218d20908093a0aa5106a19fd04564200a2e9d15ee0836055fa2f5c61bc15e50af08bd702fb0bc7880a06ee884985d18200a2e9d1ffc0556055783e9d21c407cc42ac83e7916cc05d1437e237e90dfc8d66035a035b80d940dee06bf8126108ac849c21630b6b05772174521581bba0912849c08ad0ffe07dda14900ab207ea42da041611acc06ca037a01261166c04660244a36391b1e86b406b5837b81afc108716950dff4380a35981ad60d7b03630365c08ac8489424e049885b3017450df88dfa46b301ad00d9406f406f701261166c046605c30b4a82db0319d0ba2870e46b58dfb83248636820022e992144855902ad02ad80fd80fd62125040047dba3c990f3c8f5f42ae013e814ac04b60407213a90cb88cba19fd0c970ba10856101d10170dfd080e45db21989198c352a1c1c870a46b301ae00d9406c0024c224f822b4419024c41380273431bd20a617420c8431be127c22aa09f0279a132e203a091487c507ef849085d3a31bd180c0c070c35048a43ff03e3c0fe41242170c174a1c1c8d660d9504014217021982094365c822c25bc4e7435ac36b432e8341412290f7807d109210696465d068e882c86ca82b08b178331080e838521ae00d8022ae09148fff0737839e8248437fd1acc0d7b1157093e0931055a02b1105282e92325c61bc1229174c904c024823f781fce2eda174c87c403e48bb6861ba30d90c140612178f0b870931048a43e501fd0248412291efc0fc609210b2715cf040145d3a1ac81bfe102f020921068130c045645e3a1b0117dc06b803850c3685d3a269811568bc74360217b00d70070a186f06560b99040145d3a134409a4041245e3a35bd0d701c0a0802899f0209222ad0d648d661af70dcf46b7035fc455c1b591ad60d7e1157044608250400424521ff81f1e07d603f90203909208cbe465f8670824523ff81f0c0fdb092107fe07ff019640cb03fbe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21355 25450 == neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21355 25450 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [5, 23, 39] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 4] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [24, 18, 58] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩, ⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 39, 51] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 45, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩, ⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 28] (by decide)), ⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 52] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 4 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 29 0 1 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩, ⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), (m.bitC 46 0 1 (by decide))⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨(m.bitC 0 1 3 (by decide)), ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 5 1 2 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 9 1 2 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 10 1 2 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩, ⟨(m.bitC 13 1 2 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩, ⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 3 (by decide))⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 61 1 2 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = false) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 232, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : assign p 116 = false := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126
