import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 26939175854093))) (.fork (leaf 18143082831881) (.fork (leaf 26939175854089) (leaf 26939175837705))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 48932092846101) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149)))) (.fork (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925))))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412517)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))) (.fork (leaf 55530505150469) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805))) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 100344827939109294114947140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 1712209)) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 140243660158007591654981776)))) (.fork (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 1744981) (.fork (leaf 64327672078421) (leaf 51133264076821)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699579551) (.fork (leaf 123710025212113) (leaf 123710025179297)))) (.fork (.fork (leaf 123710025113761) (.fork (leaf 123709890961617) (leaf 123709890961569))) (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300533) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 70926621139033)) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 70926621122649)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 70927023824991)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 116061638510497148659695712) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4260143))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4489661))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))))) (.fork (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 14227767355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971)))))) (.fork (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38119047188))))) (.fork (.fork (.fork (leaf 38521847846) (leaf 38924746820)) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 40535769206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5210681) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845)))) (.fork (.fork (leaf 5636775) (.fork (leaf 5702213) (leaf 5718705))) (.fork (leaf 46981849669) (.fork (leaf 5784249) (leaf 47653020231))))) (.fork (.fork (.fork (leaf 47787254343) (leaf 48189956681)) (.fork (leaf 5898951) (.fork (leaf 5915337) (leaf 48995361355)))) (.fork (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 6062811))) (.fork (leaf 49800766029) (.fork (leaf 6079197) (leaf 6144741)))))) (.fork (.fork (.fork (.fork (leaf 6161127) (leaf 6226671)) (.fork (leaf 51143107153) (.fork (leaf 6243057) (leaf 51277341265)))) (.fork (.fork (leaf 6308601) (.fork (leaf 6324987) (leaf 6341373))) (.fork (leaf 6267475) (.fork (leaf 6390531) (leaf 6406917))))) (.fork (.fork (.fork (leaf 6423303) (.fork (leaf 53156618839) (leaf 6488847))) (.fork (leaf 53290852951) (.fork (leaf 6505233) (leaf 6570777)))) (.fork (.fork (leaf 6587163) (.fork (leaf 54633194075) (leaf 6669093))) (.fork (leaf 6677085) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xc9140ffe07ff992f4c99007d407d501c981c9c0e8a074581db01db40f4f07b581ed81f1607c607cf81f401f348756725b224fc141e0a6f326a2215cc9aeb01e69632285814340e0e438421e690f208d4a06a781ad81a9c0b0b21ee43e2b25e9932016174cc61ffc30cc325e97a51603cd2c643842353c15ac43e721d402c2e99ac3ff8c97a608744e7029bcc8200726074501db01ed60f8bc8e50ffe07ff83d191e9ce41072482273b043c3ff81ffe648a03ea03ea81d160eda07a781ed80f8c0f9f03e803e690eac893f3252828ae9b9428acc9440446c91b0c96180f34b190e108d4f042d010b85bd48ca64655a1961194e0656032c81a640d3c0d1e3064d297b20821948139d82ee1ffc648a07cfe48984ede41087ff01f501f540f4f03e301f401ffc2dea432c219641a3c6475077b213b0bd2889cf03c339124c8b693b9c8710ffe02740c332f7743ff81ffe049c3043a2738139e04e8320801e191dec87d407d5039381d160eda07a781ed80f8c0f9f03e803e69c892645807ff0c078c8a83eae111c087e056b01605ab2c1458a80488571d39a353c1aec141a07ff0217c0eac858889990ffe02e8990c8c024853a0537990e01f5685161860350090de2885f06a781d59127e058860b10ffe31a281d59127e0a2b0585d2e487ff01500150c0544180f34b191c1c87084385235281a9e0d56035b035e81b140d4e035e1907510ae2fd92966d37287ff19055142c0a1a03cd21e4112fe04b113350ffe29b92217c0eac8b0ba5e90fff318218c650938608744e7813a009d20a760533029ac14de63ec07cb81f301f3607ce039101d001d9e076807a301ec40f6407c103c223bc9c7e2b01e456b0217edb2c3ffcacf20f9e5dd8217471a2c194855d663df474701db80f520f6f07c781f44c686056a042f94e0ed8c41005c7a688260224839781cde0e76073f01d10c7a863430e9505dcb7e763a131e518f390ec00766c78d5fdd43b503d281f0f8eaa0e5c073a0743159ec3a4c10050b48e3af42500252812960761076303b381dac0ed703b8a1d691d6e85dc028b044410d8c8d4f145a215a45916885fa70763aa43b101da80eb2d67f0ee105a46feea2dac17740f671f7e215a410be5383b5c76398470f8389c0e340e3a03900392815ac085fb52d040045a3b8d09094004a204a3012901cb60ebe075f81d881d940ecb03b481da81db60eb643acb8ca4c6ec397f4513814440eb88ebb71a8023ad10be058119d6023f9118c047149cd89fe8475a174427668ddf437821bc50de48ad6042f816041a9406a606a781aa41b1406ca036901b680dd806b106cd836ac1aec0708036898c940eb8b3ac31a383b1d160c1f3445ef163941d76b6ec4463023f91996866643342329c19540659033c033d81a7cdcea872eaee13b3d0ad6042fda71856b6341856b6340842fda9a842f98cd5080088eb420401128112c08f7023e01d080e8d7aca11d68c46578c18c990b14058c03d703e181f1c0478023d0189b01cc150875a8cc94283559f0b5350476451387564b42084b10523813c00a5c2e9f44fb21225179f59be1ffe0eaa075303a581d3c072c038803ab80ea88750032917a31139e04e80274814e814ec0a660535829bcc4e38a7611b404c607ff98bccc5da8e1e03a0a1948c17689cf0274014e814ec0a660535829bcc4e38a261ffe072803e721948c17689cfc54b0c4747ff98b71150c0652064d832780f980e4603b403d1c0f6407c2063721c211a9e2ffd775b62d544e798b6155d78a9a1ffe0722072362d4b05ddcda87ff98a981f2e07cc07cd83b3c0ed00f4607a381ec40f6407c103e1173690f088a2b0274029d814de2ffd4779363691a9e05d102ee04ecd1aec0f9e437821bc977580ad6035301aa4799a0dab03688ac9d714a05840797a1ef1c55060f6872f085a02172edbb05da13a00a740a760533029ac14de6271056b6291872d03abc1d560e9703a881c440eb0874c474d214580bb83ad4710b093f314498a011c96072a0715a1c59870f83b608028826041381d100e90074a4398a39990bb9729a0b488c47713ba2db816de0bee05f783eb9ba5b760e1456627343b8a1622e3554df8bae14f02185e626842500389c1cbc0ebf076581db8bff63a5ac4c28e3a073b03b180f3c0f5e07b7dfdeb06118974c4888a2fc11b0b47462322ee817760bbe072501d081d0e0ed607a581f100fa20eaa494382b58bfaa857e058796edd1ef4adea444782a5c194ca5df0ac3623c077f839980e2c0f07078783adcbff63a6a15ac623342248387c0e5c0e6e039f03a38bff61cb2c452073103be01d680ef00eea071581d31127e5b66bfab0476710ca1508127e093b049f039681d5e0eab074b81d441d4e0e9f0388812259929636a0b488c47444718374c3cc8b6e05b7817d017de0bf2031a031a80e5407480757a28acc40285d109dca41390d1c8d4f032b03339615d13f41efec39046a7835d80d8261eb079ba21f8c3d84c9d421c02a68156c8551173102d1d0cb40680034a01a65c62cb98867dc25fc0a580469098630ede1db575c0c1de0e5a074b81d441d4e0e9f038883ab8c3ac5a0f2d23a1d490ba20a97057f4d96b0aa229ec14fc0a27028883a6d0e9ce1be49dca17481a348d1b4653832a819f60661066d833d810fc04be17e5218680a04844008c904004475a2d1d188cc4fd307ba1d49c2ba087e30b918601194e0669034001a64c3120ab642a602a68081286544655a196119540656032c8198419b60cf60351033381a3c0b5b460d811001874956e047f2119017ee05024280218b910f405c9027a0322912348b2b058f16889176c0bde61e50b47462322aac0aa238d205ada2fe818748c1a44f908eb46530332c206c8438054d02ad90aa22cb9422002fe812b608fe44552cc48475a311919f6867e4653832a8194c0ccb0335040d908700a9a0220023f911545a005ddf815981596062e460d3f07869d21a79194e0656067d832acc22c85521c8a0ab69a502174427668bde05ef913f41bbe86f04378a1bc90ea48d4a03530353c0d520d8a036501b480db40e1603588366c1b560e1b038401b44b1ca074e4278184c5099861304523827dd181eba7eb8880e9b7096821fb093c33ed19fe8ca70657834e81a6f840e11d6e1163081a1a650d348ca706550329819961036421c02a6808800ab6447f22b28115568021a748d3b434f2329c19540656032d01a000d280661066d833d819561036454d01100156cb94f460d227086232311dc1b08a7a02931607918dc8598063f019290c5c8c1725e53000467da33fd194e0caf068d034e81a6f0eb6145660ea4200a11d908238342b8d45de1707323cfae325729927668ddf46f3235281aac06b603550fc617ecc15f8ba4e1478058583a5edd8431195d3e8c6f0593018b90c7c8c1a05f98c3a8209021ac086c086e048781220b6c36682168e8c4642bf1830d17d40beb187713b95db705890390039f80ecc07a207c797fec753423ad188c8ffe04ed982410b12058a058b816301c7c0720073d839f81d94076603d101eb81f0c0f8707c7811e008f406260753224fcbfaa857e2dd6a1620152e07ca456b16ead10b4042e08032329c0d000d0e034a01581157ee0843c456028451781c600e340e6f03b001e840f525ffb1d3d08da024e0217f04142a6c0bf815c21ffc0fff303881c981d14076c07a703e2c1f34e07545430c079143d4dcac050854129b922879f8ec100111d68fff3032a203811f408fb03912391c1c9e065204eddfd3862323ffcc0bc8c5a062d83e5d0ca581461ffe605707cd81d001d9e0f4603d8c34483291814011d6e052447be051978c0276f014423ad188c858a058b016300e400e7b076501d980f5c0f8707c703e3c08f0047a03130276cb6bc6038056b075883fda59cf443f2fd885a3a2b580b0259995fc5875883aba8ca7043f019b80d001f9e1fbba4f701694127e09950b47462323ff8c02485aa05ab02eec177c0e47072501d081d0e0ed607a581f101f3e87d1300a215a810bf45da1d549287bff50b47462323ff8bfe68b5702d6017d017d40beb072781ca40e8c0e8f076f01ea80f9007d46ffea15f8bd205fd61d5d5ff90757224fc16177f5609385e904a852287810be0ad6b7b1040045a3a3ff8bfa68546054702d681c6e0e3a039c839d81d8c079e07af03dad1ede5fdc2fef212700ad4085fb3a15bb6bfaf085fb39f057e2feba127010be056ab3e10750449f96d710ad34a3a08008b4747ff17bb9094004a204a30251c0948071207138396c1cbc0ebf03b103b2c0ed4076c43b70201c10165f4642b497d39098c5fb542bf016041d2c893fac1308eb462337e65141e0a2b0513814441d2c875c475da127010be33ac1b762231811fc8ccb4333219a1194e0caa032c819e019ec0d3e1ec9818b90a4147f611d6df51424e0287810be5f7102242197119748cbb432f2329c1954065606578198019960d3a033a0331c1a6c0cfa09d4011c908e28440047f2245809a807594475a23f9119489161f77a14a409fc0eb65da1a174430f410e4087407594475a311908820440075b2ed0d11fc85d10665a19990cd08ca7065501964197c0662067d81a640cc20cf6069f011c908e2c39709d402329116c8c3e5ec9b6f7874b224fc161748d60ee084c6028b166b510be0e966ccb824fe91ad7d08be7adf3c442fdb6082bf17cf9b7aa05810ee15b5c1d2d5f3a074b22c2edae4127015ac085f2f7a17bbcb332887a0220011041d6cdf0f42e884ecd176c05d8037821bc520d806a606a781b001aec141a2f8d8756919968ca7067d90e5c1d8e8b063e6908eb423b2197119768ca7032b0332c198e08fe4238a122808c2be1a11d695ed0a0d17be40890865c465d232ed194e0caa032b0332c0ce80cc7047f211c9122c33ac026a01d710eb28a2772ff086f021d01d6572fed9d376b308eb433824a39195e0494261b085e25d12aeb0200223ad1ffc5e94422481128112c0e1f0397039b80e74073e074303a291d1c5e992f58215a4bd6688da024e0217cbd645b60046f21d258db6d9ad43312199137500ca70657834680ce00cff09ee01104bd3c07326f5c22bfc0e78b3126168a2f7c1bbe86f146a50353c1c2c07082b03b12885a3a2add0ab8bbc218728b5baeb3872c842f81606de3d6f2111b4049c042f96d8011bc866243322329c195e0d1a033817a680e92d9ad4dd404f708ee68a260515039a98758399e0b036f2e0afc0ad621b22217cb78ed34ebd1888da024e17a3c15ad71860afc15da456b5bd187ff01104bcf60faa072703a2c1db40f4f03db01f180fa00756449f82c2cb7b685690515d2d0ae9917645185e5e71438a0397c1dbe0e976ec9224fee6f576ec15ac0401423b375c0098c5e324209021ac086c086e0487812200e22871661c3824fc87ce13b92891ab7a9085c0ca6432a232ad194e0caa032b019a419ae0ce7033e01a641a140cce033901a782a0c04d109d417918a73edb611c5708eb45a3a311908742af30220018b911fc85211010213510bc8095f45ada28680aa2060c02f5030e913d4fe7a87ce13b92891a215c5bd4842e0653232ad194e0656065f019a40cf80699069f833380d3c150609d4177841cb40751075383a7c1d34de1617592fbdef07c23ad188c8a0f02888289c0e9cd28d1d3708eb423b231195d648d4f0359035d81b2e06ce06d7836dc1bae0ddb038411dc9bbc48bde09d9a2f7c1bbe86f04379235280d4c06a906c5036ac0da25de403a62d0fcb88858e5074da1d39088008fe4245028fc0912853c42cc0295a677c23ad134f7542baa423ae127e0a2b2eec94e6d0f600f0757f6248b97594100508ec888704138226c089c089e024301038120c0e665f8c21ad91ade86b846a50353c0d5206b006d50377c0e020d8e02210a3f027662f0804cf21304185cb08e0b488c4745b702fbc17e40634063501ca80e900eaf4787a24fc0ad40a2b21f384ee4a246885716f52329919568ca7032b01a640d3c13a82ecb03dfd5d2a8a16079ba14b012fe0a0a4234836a9612211d287208d4f06bb01b05598c1c52e7041691188e8ad602631760916dc0b6f05f702fbc0e5407480757a3eb9127e0a2b8ddd5d702ebfa1c52e355673d10ae2dea42170329919568ca7032b032f80cd20ce70667019c82a0c04d1bacd05a44623a16d818d60636072581d101d56dbba449fd28e8475b75301cb40751075383a7c0e220758474d214580bb85bd557592353c1aec0daf06db8375c1bb6141a19a6158c908740440047f2148571e4100511d68476449f828acba685d3942090243c1cae85dc29d0a10e8088008fe429081351129e5bfa20190401423b34f01104e0486a7870721073fdcdd82bf17418098c3efc2e95d37f8757a16207d742b5887ce13b92e9322c2c757c2c2c1cb40e9703a883a9c1d3e0711074d3736d628a2dea42170329919568ca7032b0335c19ce0699033901a7809a213a82e83a283c14d4343f050d01d310874150540412e95b6cf0569059f14dfd168e8b0b075783aac1d2e0751074d36ec187ce13b916f52329919568ca7032b0339c19f60699033901a7809a213a82db3a2a5c276085594507829a8687e055103a6210e809a8a02045bd8b5b872f96d7074bc15a6414c3e590b114f02a24767061ffc0fff07cb81f301f348f9b03e701c881c8c074003a083b3c0ed00f4607a381ec40f6407c103e1011041ffe078447ff815a8b94a85d12e5e81d5109396ffa1ffe08da05158bff50bb80d4f07cf235d80d9006ce2891aeeb010b4042e16f5232ad0cac069e09d40b2355db48a161f235c5e82635b728475a3ffcb91e8a2b03aa21270b89e5c512aaeb7045194c8511051381458194e04400797a1e391f3c8669033e1714c47f43ffcb9183bc31de55c854a83233390cac0cab16f51448eaafc3ffcaabadc81042f875497fea353c0dc40dfb0220171e119ce8ca706532dea8475a2aec110e2dea456b832ad17ce865605e3033380ce408fe42688148501043ffc1cbe0768474bb6d71127f20a60f600e7729ef8751824e17039143d716e09a4087a16ad0f2fae2ca17d2e2a5715d0fa571521ffc5c4803ea01606deec311908734b321996dc4d199d0d3a434f2329c0cac065c065597045e5dc276cb82a89be042fdc3f825896841148e099a427004dc96f990ea0b67c8b47462322fa817d605f6076f01ee00b4c058102630f2ed98ba2f85032e232e9197684724653832a80cac0ca60665819c40cd80674069b0bc6d09a20c3b42e8829b8b83404f60ecdda1c8200223ad082c095f59dc28d8a1f381604b7b284411e1d0400442d810b0204c3ff81ffe301e2e00217d00e520ede03e901f511f3687d644ed8131810bf5afeb7b8dbfd042fd55dadf921ca813b76f3a1b148d8e46a501aa41bbe0e0e0705a983828b5378842f948d80882126b2d5016fa07976dae12cd6b6d81fc5cf2ed0cb88ca7066596f7811d6d46f428616b8d147e4fd21436fe2e09396f4610befc761ffc5b5c0ead085fb7a73cbb57c296d01ac5c14580bb9558287500a1ea5cb0a1e21f38217e9a550f9c10be43a8b6b70ad62de396ec8b6b81cb2168e849c050f0237db77c86624332233290a98bebe09380a1e042f8769423843ff80fa0865229ff5bb5458587508200223ad10d45bb045858e96a1b216dccb7576d9e1d4c8b0f1eed08eb462322a5cb716858a058b816301f1c06260753216200f94db9d42745b7187ff16e48872e867e465501a041a1e0d2a055fa15c10bf82f2e1ffc13b942ea03469194e0680034a1f97a1b802c2c1d5c5b8221d40b7ccb6ea055c49ee59ad8274013a40a740a76053796705b6e08d1a4653833ec0ab8855a42e928faa1d40b7ccecfc2c2c755428aec6d410ea1be44ee487648cfb467fa329c195e0d3a069b84ec01616dffa16161d32b4e2bb4742e881446c6d4c505895c2878143766b6143c0a1bb333093f8ee105a44623a2db80be80bee05f7817e017e40634063501d200fa20b5f05b316d05141e0a1e0286148d81f5c879243be21770187e8a47025895f4ad9f5b3d82c00524ca5e41606972c3eb90a2c05dc03102381d0e088e0a4705a35280d4c0d4f0354835cc1b7c0dcf036f0372c1b6e0ddb06c705068b64c04411e1f04766d8e36ba1344e051e2b6382a291efe852e21ee8aeb823b22d190b44d6c7b5d505a44623a273c09d004e9053b0299814d60a6f2d4d16a80b5c68bee05f7817e00c680c6a039501d2016be0b6607d7214580bb806204703a1c111c148e0b46a501a981a9e06a906b9836f81b9e06de06e58376c1b1c141a2d7402d190b4484766b3703dfd164e446a344e566e07bfa2bad166c64c6b5ba59cf43b083b380ee285165917047642d22311d0bc005e102f1031ac0c6c0e4b03a202d780b640fa74a7fa3c2d0ef4851602ee0b04d0df88dfa46fda1bf9acdc0d4a03530353c0d520f7b46b9836681b7c0dcf06cb01b781b9606c6070501bb828341a270310a1889b55005a04593815d00912852e0cdd0272d1554092b15ef047642cc02cd815e4048942bb2292c091c26ee0b4885b8071d83cf81ed40f72a6e90b47462336a19177c0b4746232160470ae8bea05f5817d80b502f85061da11c50d328ca70330021f849408fe2168e8c466d3a22eec189608eb42c0821f86baab5d26d3b232e92ae408ee021c02a68f544d7556770d74ab478da5e42e8da6e82c096854b3ea2ade08008b4746232e60117d40beb061d21604153406996cfa8be1408e28ca7055ba1090950d69710f70e602b47a5a5942fa3980ad1f36915b4aa87d273013b4345138e601168e8c4645f502fac0bec05a603c8a160415340c3b49d3a1a5ad0336911dacc3bddcc041bf10dfc8d4a035481bb8a7d4168a1e1ce6021dbce602b3eeda162d1c217d2d0ad68d90fa56856b42eda1d2d18217440b0259f50ab95a1545a3a311917d40beb02fb016a01deed8da42c0815480a220c3b54718f3682d03687d179f5d420b40d7c3aea10edeb42b5a184513963681deee15e0f22e15e1e1d68560f70040042c08d595a5d6042408e30a272b9d5a0842ec02ed82766906c0378afbdcf9a4ec750a8555c22bda141a0805a2d1917b405ec3c430b4747ff032d80cd40681069501061777e159b0ac3058102ad2100119feb02e465781990fc8c1001168e8546054702a3c1d8c0f6707b781010080c59d1450f167510b0259e04653d9df867d855a82200222c200c855a4475a19f919fe8caa065781a040cc8cb2e0b03674214f60a7e61d904c6b39f24dd0ab50b4747ff9670515160b5a03cf03d780f628f7344ed814580bb84e79058555c787ff8276cb35a0f97039101d001d9e0f4607a381ec80f8207c207cf214580bb8555f44e7813a00f08d8da1de50401423b366710824090f02440389c1c940e57428b01770b3400b0aab4309cf027401c59b1b438ae080088eb4435166550afcd3460ee085881d2d56bf03a501eb01f2c07ba03b801f280fac074907d303d5ca800056a2c6b2269cb1b885d109d9a377d0de086f14379237991a9406a606a781aa41aac0d8a036901b680dd806b103600366c1b560e1b06bb01c200da206aa0a0d011040f10d96503ac31a05145745fe11b458de2b6381f01b22c3cbb4533029acb2b0079c42889639517bd1dca11d684766ca1231bc164c05a042cc0122509143b5a46538196819f60680068b01100600088fe443f05498af9e854c59870c4746372297817b4581e42002100511d6892702cc816810c948b1e060b96479194e06692c93823f9199c887e032b032ac0812887a04158b8f4273410e46dda9caf048d23c99113e0a270523812c483dc23ad19960676033d023f96dda9caf0230930b8623a197119748cbb4653832a80cac0ccb033b019e81a74066a067f07cd160008bde2c7281e71b2020c6e452f58fc823b22c980b40859815943b5a8475a3119188e8c6e6c0f231f8165e09270317216810c9488fe458f0305c08723bbf6abc8236c09dc0f264280a289c12dc566a0a22366704bf814b0133484e444d70a8a8507829bea7f56364917089be76870542051596352b61d155509d03bea188e89a72b6da283c14f60a7e02888289cadb2879c4793211040f10d6c703e035ca114ec0a66053595f08b024581e2c1a962dd1a940e0e063722cbcaea01682080084014475a11d9168e85a446232311d1b1406ca037601bf00b408b2f06372383d0e10870a43530353c1aac0d9b0381035380d78048942450ed69194e065a067d821e8769685ee02f6030b816e48b7304b304c5d09b8886f043b0123809c2044004152133910fc08fe442781999199cd7cf46550195819ec0cab03470102516b68a9a0453010610aa230c607d7a2ad90fb48fbf43f0217203ec887fe03f0a1f6113ce0ffb03f123f190ff80fc747fb01f910ff00fcb47f583f3d0fd487ec47eda3f7d0fe287f447f7361141f74863803ef21fe81fe48fef07fba3fa81ff40fe607df21fc0170c0fde03eca3f680fcc8fd60fd105a447f381fc90fe00fea47ef03fbd1fb40ff347eb03fdd0fd00ffa03f303ef9170c1f6608028476444382c9c259a848945ed035cd0d7486bc46a501a981aac06fc03588366c0dec070a1da5a17c50884842902143a1a823b2311d1bbe86f146a50353c0dd80d7603840122518dc8b27619704004475a11d9168e8c4647ff831bc164c0bcf2be181681165657df46efa1bc51a940d4f037e035d80be2848942f48122876b48ca7032d01a001a2c05920220023f90ccc8cce4334232a80cac06590351032ac0d1c0d3e0317232290c1c0b5b42a6021f82a4c57904204a2ded28955f74adc617c611d6847642d2217b016e48b730303018f91c2c8d4a06b981225091413f447ff03ffc19968cce4653819580d000d16034a032ac0b240bcbaf2157b90b49047642d22249c11fe05982bd6a2c98179e05a04376237690ddc8d4a035301aa41bbe0e17037f018f90be2860674d508eb4623b5d1811fc8ccb4667219a1194e0656032c81a001a7e0cab0347034f8aea005a0458f15e351bbe86f146a50353c0df80708063722f680be28bc60200221f82a4d1c6a080085a44623a2aec110e5776437e237e91a9406a60707038681abc0d96063722f680c948c2b05b922f38262e8877441593ec82d22311daea88d4a06f395d8018dc8e0f43530366c1b7e06e8038115ce50bdc05ec061702dc93262896602ba02b9c5c542d1d0b488c46463f02f680c5c85f145e302f380c728b7242ff2efa82d22311d1c1c0e1a627705a44623a1bb10ddc8d4a03548377c1c1c0e1a037f313baba215ce02d04311d0dd886ee46a501aa41b340ddf070701bf818dc8bda043d3b4b8623a2c78166c1caf46bfa1b010d84887a06a501a980d5206fc03780383c1b3c1a99769708eb52b42197119748cbb4653832a80cac0ccb03350331cae105717449395bf511fc8b1eaaf357102b8981681163d55da11d684766b7386ec8475a11d9188e8b2f063721c291aac06bcadff08eb423b22c98179e56fd2b78a1bc51a9e0d760244a12289fa423ad124e0598047f2168108a206ec446f221e81a94046106bf84998475a11d90b48d6e302f8a17b016e48606031f2385908800d4a047f235cd59441bf11bf48d4a0353021e81c2e1e7d4303063e82208e07c3c44283c088207884af68a2d11a9e06f11d8721bf10dfc8d4a0354838380ddc0b4642d1359d40f80d66e457f829ac5ea352020eb08a2b2225a15a6649d5aa4ad44849a024e014e8ad6a873a03b103cec1ebf5002ac4805dc2b57a1cf81d9607a1a80155ab472f03a590a2c444b42b4d609875f83cf80a2c05dc2af2a273c09d11d1ead30893f1cf486ea0aaca0751074b01770ab8e84e8a9f70ad62b18158b1139e04e80535829bcacf656862b3f35a11acfe08da0517159dd1cfc0f0669471faa83bc359e4783d59f9acfe5677473f01772b3e559e475b41d641ddf59de0a2d53ba0e608732428b01771d8ecfc100bb959b608ec8c47459302c9c18dc85990913048e09bd0aff3aaf051629bc1113dac6488da2b19acf0010f4087e02201594c0f04847658652353c1aec06d906db8376c0e10070c2a819527d1496048942cc5652857f95868200a2aec1aec06c106eb8376c0e10070c0387140c50b408a7a029302ca9a6189071424cb540c1c0e8e0b43090192908d40d4a035482f5c0d4806c406c7020a91316ec7a1def54f2a3f853840e990e7720bd01458a7801d46ac4805dc2b131571d0e7c07a1ac050e5b075f562282c483b2ab044100111d68b476b011582109440947072f014580bb8444f6b04a2368ac160759421d011210cb88cba4653832a819960674a58f044119e00eb6a9470e9682ee55c78623a2cbc166c0c6e42933308873f83b2c0f8807c817f6348d88750051602ee0376da7328d4f1dc1a3828209c065c465d218850c448ea74653832a817e60ca606858343c33340c27176f8f77823b2311d1ffe0a2f051b8147014760719071b039b80f3c07a207a3a3d2c0f54048202421500013b65236028b03ba96254105b46db236dd0d4c0d4f0cf922f3933041001168e8fff2ad5a1518151c0e37071d01ce41cec0f3a03d701ec5169c05a904ed814580ad455b0424d01270889ed28e0ea155ac432b032ec199c756a1ffcc83a168e8c466ad0a2eec177c0c5a062d8391c0e84056aa2ed0401423b23ffc13b6557a4433821ac086c086e070f81c680e400e46439494fa5a8005236028b156300ad443a8ab15093f0dd40711aac381c4508834e86ab025480038f2c3291a9e312b2c5f050c0285038b9a7288e2f4a0124d706cb4145aab4c10e408a20a3f123508eb443f011002a4c4893451f88fe945a27cd11a9e06ee437881aa40dfcec3aaac68e8f291b011069bc424fc3750396a080088eb4435555b9f8dc44f87ff83e6eaa7c3ffc1f36fbba0ad4555443a311b6da46c04411da1873287ff955381f360f4603e0948d9e7b554d4886a55442a0015515127e1ba82a7da3aba91b5550e227c3e3a2bdd54e8a46c553f2943074c846d153f808820772422031e7aa7e22368a9fc04411f7f0f0e85a3a31191ffc0fff04d3953ec889ed4f8462b818b00b4c05a806250313c875054001e5da19711976865e465381958195e0ca60693033e81a8e0bae064d153f111b454fe178da2bfc1efcb312186523c391a9e0d76036c836dc1bb6070803861540c1e6cd49f42948147829e4311da8f20c2a2987b5350703c14300a155186a50c3aba0934093b18923f1ba227b53d15e3088daa73754f229435385846d01270a9da84411c0f8f069e5db0ea00cb88ca70665834e8a93284f10286152f4a98a84410623ae07ca900078246150c3290c428d4f0703a35d81b6e07080386035281b3e0daa04ef9532815148a5a052d90fac661231ba08ec8a7a05258282d11ac122611d6847646232311da97689be2a40152d0795c27e8088208eb423b23119188eb81f2a4001e0961948d4f06bb01b040db20db706ed81c20a93e851e053d0149814960c6e4244a31f80b3209270317223f90b2272be08ec8a8a5dd501681164e50310913548744fd01428a924548003c62cc4aa41412c4148e1f3e46050302c180e548013302353c5d3e04410f0554612a40152040f129f4a02208efbaa3cd47b857f82a5c3280b00042a8af3191cb811043bf450091c0e87044705a35280d4c06a906c7836581b1d50d20b488c4742f0017880fa40fa7478fb48d80bb809db03bd2b04d09620a472cdf04004200a2d1da85c85a602d401f591e6c879142b50f2ed0bb809db032e232e9197694024653832a80cac0e0743822382d194c0cb606a501a980d5206a406c7836581b1c5434077ba10e810fc0409441582a68105495494261011b82220894f083104b10eac8291ca836899f44d31300a91b0276c7976865c465383298a84a45555b2f48b88200221f80812882b02ee150450882381f03bf23bed080294024703a382d1a9406a9035203638105484c273a50401477323b9d28048e0746a5030a80d480daa04152130811ae0a0e4296011043b9429bc0a2d4dca1ffc049a024e014e00a7415064665a3339194e0656067d81a38a7e0537247d5a28b83ab42d1d188c856a29f3a2eec177d45da165f1dee0e5252361c5753de42fa01ca41d1e0ede03d501f201d5cd28e8dd1523629540276ca7208a2b0200a1691a77453ae02d22311da7988b6e05f702fbc0e54074823770faea9e414f011cae85dca7630401423b2209c090c090e03a52fc610bb8c43aa73687b007cb2bfb10bb813bc1bb705a44623a2da80b6c0c6b031b0392c0e88528529ff040142d234ea11294094b025301d841d9c0edf8f43044129cb94e851c760e77079f01ec29d054e669cfd48d63b854de0a7368e2b5cbf8716a3b831d8691ac3c1d76861de20b488b6e180d0f0f8200a11d910dc51d61c5d0758475783a7c1d560751038883a5c1cb4074c428b01770088238721d35057e29c022c2a187d4df42a0e85885fb72f5129bd07518a86429aca6e65432080288270398aec74733505e83dd4a25cca043ff81ffe07d407d5039381d160eda07a703d3c1ed607b607c581f181f3e07d007cd34cd90afc0ffe29a485719a698849c053b854190eac8ccb4667219a1161e0ca7032b019640f7c86990347034f82772ba5615ac2df321d452e5829d02b582b8c8ffe297594d0816161d5a080088eb47ff0d59508e28472423101090160c07be4ca021148a9254cbe98e43ff82772439721c807bea3b8215a6968410011ffc5328424d024fc0eac8ad6a63f0ad62992a14ea891c3ff8a24689ce04e7813a0a5c81e1a0b02356569759f9187ff0c0781f56d300698a01d59127e04ec8c970ffe024e14c240f0c84eca61d30bd188f0ad6021f30c38623a18899250188609d45302586021bc51a9e0d760a0d3058856b14bf5858c3ff8877484e81ded0ffe02a90c20c611a305857a88353c328030ca0f7d28f944752100508ec88ce0234012251054891f9be9066243322329c195e0d1a067f84ee61d9415a8a5acb01e6963238390e108d4a06a781ad81a9c52d8442fb98087ff14a943ab43ff8a5a0885f1cc003ead10fcc2c61ffc07566961c770850f0756851f811447ddebbbf052b062e9ead84d48623a1938193e31ba1ffc0abb0443815b10dc286e246a50353c0d480ddf06b781b18a54a0fab695810f3510ae30c01866103d87ff02738139e04e803c323bd95fb230c0695313dc18003183185754a88a2468a6fa52d2dea4653232ad0cb08ca7032b019640d32069e068f04ea027731aae1ffc512344e7014e8209c85d121c6913f43df428ae9434110011fc8a3f029e229580c5c85918ef509db02d22311da46a8b6b05dd017800bc205e2074301da81e940f6707c381f48844a85d12926a273c09d0053a0535829bc1e16877a42ee03e9da4a644fd07bdb0e411a9e0d5f06bb01b041b2e06ce292ba20aca4b68a4b026e2265ca42c2aec110e183d443bd256843f4c9d84dd229e8132e1392085c2dea444783299194e066958f143e702ee03e9da246842e16f52329919568ca7032b01a64199c069e09d405251588eac2b44bf8353c0f32c390050b0ba547bdc269e1cb41001168ed1fc42510251c1cb60ebe03b103b28a41c2c8d2912a273c09d00eb657150759a90c023ad08800441047f23ad91996ae2a065381d650cb80ce7021d2ce1849b810e408908cba4655019d008820eb657150b7e83acc215c591a104e56148353c0d64520602208eb6823b2221ca064048967a0a24780920482a5982b11885fb84f68475a3119a2fe847e028c028d80e6c0f3a079d81e900f5008ef047983138a3be88571646811d9209cac2906a7811041dfcd0320244b3d050920091e043d31189f82214e8591a104e46a7837ec0e1051ad68ea518082588291c4dbc1001188e887a0220821f811140aca077f2b8a86208af0803ba231b9a3682020426a22f180abc51b803c5212b0200c840946538196119f606590ed30ab6823b229284da08498864d0ce7433a2329c19540d1a0803219fa8c65460110f40441043f022281dfcae2a188221dd11656519b10102339d19d48ca7032c840191a0f458e08008bc602f2017c50bd2518b02b421a111a148ca70655033ec0ca80d1b0204a4ee61cc42d1d1ffe055105adab79c1a34bf7f50bea329c15fc0d160b2543b81eaf0b474623344f90b540bbb05df831680e8407b4a2c55169465383298199615061e5da32e9195406810200221f82a4c51630813065c0340095a1126e152609fb22a682b0d454510ae2dea46532329c19ce088e16468b0a4a298847668190b8a809128ef367a0a14790104b234209c8d4f06db9452c08823c2a5c540ef34274145050a3c0a3e054523c790a5c0a5e864d26c950102f838a834100508ec85a46649a30bc9c5250302875a2a2c0a92054a039d03d7c0f70081a040f816c0088207816891012250a5c291742cc01ba51a9e365a924143e78efb088706b9a1ae91aee86bc46a501a980d520d56035701ad81b0c0d8a036501b680df806b106cd81ba00d92070a287e214b80a580a5e022103ca9a1d40a1627cf81dd9a1e893b90274010e810ae085a17302bda844382a29a1e28857287a3326d5dd2a91708854f9f03bb213a23bec23a9201889f3025b3326d17b4ee1ea1d34382a066b7be08ec904e46a7835d81b5e0dd706ed81225a1ad3d12a1a0847648272353c1aec0daf06eb8376c0912d0d15715140c90a5c2fd968603d9882208780a85a33be108ec904e57150353c1aec0daf06db8375c1bb604894297140c91514afd94352235280d6c0c47455d823380b3008e742d0231ec149e88be1655508221f38110408ecd088078711df527720857042d0b7a9209cac290653232ad1a9e04894653819580d820ddb06fb037ec124e0680034c81a782adc13a8043d023380b302eab2825216810932899e450b10eb5163c0a5f2443815607bbe2b1a08ec904e46a7835d80d8229f5091309cf0274013a40a740a66053793b3008ecd064442b8b7a90cb08659068f04ee49d7aae2a08272b0a41a9e0489575581b041b6e5031446701660133c8a7a243043e5a823a174827728d1a468da329c19540cfb03308336c19ec047648272353c1aec06c10244a249c10f4087e17e5212f80c34046402810b8ac0efc88ce02cc4852823b2221c9d7a904e57150353c0d640d760360836dc091288ce2818a166014f404994443210c490c02eab133d04e2599708ce5d7b4c6915150476447f812289ee884004475a2d1d110e05d402e913e74a008840802250225c0e74074605ada41399e828d1a46a78215c0862043206538357c0d64065c033c01108a00a4fa2039833d21087408ba022e011210e788e67429b014e0ececb8aa7a254001151604411709078085a3a31191576088727dda2fa80bec0c5703dc041399e828d4f042b8bf6508640d5f035f01b201b2e06d906db8376c0e1006a446a5a1aa115148d4a035301aa40d6c06e8037213f4008784fa2077bb0ea098ba4fc524ef30c98166c0791449322868147c089f13dd04764623ab8a81e1c89a604e790ea09f8a0c6e429822f3e599c311d0c920c8e02d022c9c1efc8adb054b82bf82a8a2bda11d68b4745ada1a390cac0cce27d633ec91ebe4fd211d6cfad44e784fd15c543c1a9df50f9e11d68c4667cf93e8887ce858a02c603bbd0874087e7eff09cf02740b7c03b943d7c9f221dda168e851e052581490149c4f8c27c822a2c1ebe07b803bb22d6d09d10f9e209c8d4f06ed81c2275e4100111d68c464623a102008940897023e01ce80e8c0e6749dca413914340d1a43472353c194e06560384019e00d3c0c6e5b7c09ee8200223ad08eccf424225011300e744f694249029389e32311e110e4f430545241399e82843102190353c10ae2fd946af81ac80db20ddb26ff01a910d50844206a501aa40d6c06d203688239d20e64f4857151304c1ccecdfa039e22c9c9e08168215760887021e0c46008821cca277836de9cbb3c5608ec85a44623a2aec209cac2906a781ac80d900d97036701b641b6e0ddb06f9037d81bf60708054533a3c9e4005a064ef21650123e06480475217c50d7085e84354817081b1c4032188e864906372ac9c5d564b3161f1cb2888272353c1bb607089d734eb80263041391a9e0d5f0359035d80d7c06c806cb81b380db20db706ed837d81bf607089e070469775508eb423b23119188ecedf458b93ae81514cef957154ef8a77b811047834311d15760887052f031b993bcc326159383c69965086a446a501ad81b144b3161c9010c408640f764221010f017f64df9444fb118820022d1d9d780a8a676b21518151c4e7921d40ab68475b3b44875043970a1b458a84e7813a00a740a6f276523bdd5c543c3a89fa4ebd571513a3d0f04afd94593822e80d4885a046a50eea90d6c50725d3c1dca08ec8c4742492a8c884605a0842b82168085c047642d22311d1576104e56148353c0d8206c806cb81b641b6e0ddb06f9037ec0e104e7543d713a5514960492048f029380b4088ea463721ae1191e06a902f8a36387dfe17a21514ce8f0775a10e808822bee0f0104765a5e0269876ea4e854248812380b40c82a5dbcbbaa823b2311d137689b745e7831b90c9205a0448f920a911d4b0919cbf09cf027401e0176863bae5bd48ca6432a232ad194e0caa032b01a001a140cce2193a23ad188c858a058b0163008883fef42b022f18155c2a420be33b7502593b8d8200a23ad0b488a8b02a4015281ebe07b826dd336f80800c5e644e7813a00a740a76053781e050eecc4fd052583d6d9b78c4fa4234837291b9686e646e7235280d4c0d4f06ab035cc1afe0d9f0707037e820aea30c436a013c018de086f26098acc41e2ecbaf420102a686d4ca12f59410401423b216910ba20bde05ef9363d11fe048a2700938311516054802a501ce81ebe07b826df9179909d0053a053781dd989fa0a4b07ada2a2989f493591b6d13b346efa37991a940d5621dd811d90d6c06da047522478545429e89be4873a591b08ba022e01cf11cce8bfb057f10e5d152e067e497c0571845b821d8493537c11516b2369b764dbf02002100511d685a466de91799139e04e8029d029bc89fa2c8d42a4015280eec878147adb13e9164e08ba06e521b991a940d4f06b9835fc0d7c10574493231bc10de2b3125d7a10081534212f0220023f919968ca7032d033ec0d000d160f5222ad94d0eb2e611d693fa5bd507b8591b04691e550f5f591b040145a3a16911516054802a503d7c0f704d9207ada2bf8152e4d9656f5210b8194c8cab465721961194e0656065781964197c0cfb068701a640d3c0686068f01565275013b042a882b681434ba6a8bccb899429d029bd7a7c22e889f4a92d11cf0401423b21691591a8a8b02a4015240a94073a07af81ee01034081f05b39346114f44d69265811799139e053a053781e0589fa052e07ada12251ae686ba46bb235280d4c0d4f035b036ac0dd007020368291e823b23119188e8abb04438125809128d73435e235281aac06ae035b01b281b940e160385021dc9a6c45e644e7813a00a740a760535829bc0f028776627e829780a5804de47ada4b3418dc8f2a44a7812c40c7c8576463783c5d17e6089f04f9219e119e48ca70655034e80d353466188c8c47442b8b7a911d48ca64655a1961194e0656032c81a640d3c0d1e09d4011a41e548a16174a83d6d117c044103c0a2978258a0c6e431f231bc17e612f30c5d04764623332f908c24cec442b8b7a910b40ca64655a1961194e0656032c81a641a7e0cce034f03478871c13a80234823381e548489450b035cd5d2a0d4a07ada1ad80dd808ea445f03c5d0882078155ed3326d18fc0b2f031721681163d1dea08ec8c46444391799139e04e8053b0299814de078143bb211a4119c0f2a4244a35cd0d74cc9b46a501a9818fc0b2f036d01bb00d620d9b037402a290b408442057b2291c163c04e6460b83c5d12dc0502433d233d9194e0caa034c834fc1a360d3b8ef9047666581179909d0077666591326c0912a91742cc01ba51a9f2482188e8c5e99510476442b811d10d6c8d4a06b98373c522e12268bcc89cf027401e050eec8b2f057ba1ba51a9e06c114fa905782002acc4204c311d1ae686bc46a5035580db4070a49ef31411aed4c90439d10ee03a4c100108ec8c47663622a2c0f5c0404020303dcd0bb84c842489cb60823b223fc09140c4764b5a2cd896ca88eb4623a29e80c92104e65628353c1dd6843a0220023f9200c86664653832a80d000d0a5a094c6047af90ee03e54297c188e8d5f03640365c0e1009a6063722f3cc1ed315d0f7043b80fad067846792329c19540ccb065d4889a5ae2273c09d004e9053b0299814d60a6f2491010050b48cb6842a4015240a94081a040f816c00f74877643c0b301098248a7a0297014b014bc49475583a353c0d8c06d006d381b980e000e0a0278113e80c448f5b45f982a5c98260f17460b21650179e05a04376237690ddc8d4a035301aa41ae60d7f06cb01bf80be289c6027102679222089bb442b8253c10de2b319763045c6e2504766607223fc932d268e188ec9476603a317839048e0a46a7b1499583a353c0dd2a45e16560b362600016624a3c11d9188e88ff052592fe118bc06460df68621823b2311d97a8491e256802a290c428622436d236d90db88dba460b82fcc1a9406a60354835581c1c0d96037f0377852a40c6e4473a31bc179e0c07044f812380be28f17426f217a4129e11ee7e0f4b74463782f3c975c8e074382238291c168d4a03530353c0d520d7306bf8372c1c2e0db706fd88c311b1c44fa031f2b2290be2886f07ada2fcc180e085704e30acc4152e0f1748882253c975e88ae598913ec080104004310a1889182e0bf306030301c1eb68f1765c9a353c1aec06c106fd817c50bd209c602710acc47e0ec7c646538253c0cf009f2443f022b8204c11d91ade06c602bd0239d113e048e25bba35281ae60d7f25be817c51bf486a606cb01379129e09f2433c2329c1996af720bd209c61f83a4441194e094f23db06ca037e0a1444ddcba7d37da0d4f0310a18891ade06e60380015e889f408e7422e0c16a1dc01e2176863bea96c6864696bb491e256812b60310c11d9091293bc1aed496c0c43492624a3a1228924404764623b27cd16560b36258781ee8209c8d4f0359035d80d900d97036701b641b6e0df206fb037ec0e104b1f063722938564e0a8a659421a911a9406b606c512cc510ae45555a6682f3c775489a6023492a444ddc169108e8900c44cf211a47754ac0f44e3017082f8c16915fb22eab1757826797754c88704c304c382f8c11d90b488c47455d831780c920c8f0545217c5123c0a4b02f4315550b840857170b900c82d22311d15764afc462f01918191e062143822382937da86a606a78292c0df00dfb02f8a17a10b6125b211d684764623b2b20923c4ad00310a1889182e0bf30615015e895b084744473a215c113e08ba022e0247887ce476621d403d6d1e2e8a8a454b81b691a940e0e0637231bc08804a13447f2299d743411d90af408e7448f02a290db48d4a06efbfb68623a381d1c148d4a06a7838381b6e2ebe18dd0528053d12a421dc41691188ecab0063726fb41c1c8e0f4384218850c448d4a03530353c0d9406fc036c0998118540bce05c38a149dd542f3c95548d4f0705018890c0499820db20df606fd81c300be2863e460381808952e06214703a8a601a943baa64438367c1b54046904ef8506823b2309c0af40bdb588708c31091c239e080288eb45a3a1691188e8abb0443815200a92054a040d016c087ce47662514a353c1abe0d76035f01b040db20db706fd81c200e180c6e46379290c0c42960b43822382d0e0c8469035301aa41aac0f2a5dd52361c1b960d8e06b9026f889f40f5b6523a215c11cc43a82317328dd124c8b8e021e22d6d08800bcf05bb016f011fc863e4665a301c194e0f17432e019e00a103cbb429b04fd9115c27ca5914100c44752117025b4305c18540f2a5dd5226f8946e8857042d010b859140776421d2beea1d4128c80c7c8bcf21cb077685f983018180e0f5b478ba2a5c0a104a0f445713f686b781b980e000e0a227d018850c448f5b460b82fcc152e057a023a2239d10ae089f022e10ea0182c8f174637830a81e5485080220011065074110011d68b474623223f91996866643342329c19540659032e019e00cc20cdb067b01a881a7c3cbb5ca7818b914ee0536055b2322913e485c602de0b5b8200a169192dc854802a4815280b600b6703dd30f9c8ecc499624d1a14a014f449de46a7838280c428622460bc9db8623a376c0e10a53a11d68b474623a35bc0d8c06d006d381b980dd20700227d126b40b4086ec4377235280d520df3070701bf818dc863a0603817c51e2e8bdb44e3026f80a58099e47952215c0a100af761d4118b908c20440047f2199919540cdb067b0140910fc05c8097d0476448f8165011ce88ea460b241cc13ec89960258c82f8623abbe092408c6e46a7838390dcc070007050352889f40622436d49858623a317892e8498302d0237691bb68dde43530353c1aac0dcb06ff838281b7444fa031122a290a48305a08ec891f024902a290db48db746dd235281a9e0d560707035bc1c140dde14a908e78623a32380c428e0746a50373c57b525ac914922e28dd6100608028c4764b21252592a48c8e2375862182d22311d0b2805a043762376d0ddc8d4a06a781aa41bbe0e0a037f018850c44863a0301057d42f8d25380b4086ec5fdd0ddb823b21248151486da5fdd0db78623a4ed0637411d909128d7346bb21af11a940d4f06ab035980d6c06ec070381bc40e144927082721005188e881a03dd218850c44c92a4323031b90af40c06060381180473c311d0b408c7631a54647276704764493823fc91d485dc03dd2c8d86ed841c42d04311d0d6c8d6f46b9235281a9e0d560707036dc0e0c2ee418dd104e46a7836bc1b6e0dd706ed81c20920a05a042cc81260125c0c6e59820a8a82d22311d157648f914ba0a6140c428622463b031b916548611282304764623a2aec1196049614a682a2920e286214311231ec0c220b2a61e18302c527c23ad08ecc8a146a501ad80db406ea03760381c915a48ae08272353c0e1048c7442b8b7a910b404744475232991956956e049701258113e0ca7032b0168115148669066701118163c051e7d0705a44623a2aec916e05a0645c218850c448c761788a31b9165488cb030890f2ca08c11043c4411d9188e8599024c024b818dc8a8a42930bc0a2aac11043c0c311d0a5c0a8a42cc0168118f648a443dd22339788cbff51a9e087a620906a40358035cc1afe06c406e78377c1be64888644a8bf645d56babe0802c84d0b4904004475a3298199604094a83023f94ad088aa092d8cba8a833cbb82cc4886a43a85a482d22311d90a2c859242e841391a9e0dd706ed837c81bf605a0643a2724114be063c02f8a17385edc10050b488c47455d8221c20e28c5e059532180110c082a424ca117808cc08ea44c5b0f6c0b5c0bd702f405f18200a232c08501266080285a444438207e42ac1691110e043117eca221816ce134913170a5a0933040142d23212d5fb2854902a529178200a11d9188e8abb04cf320a91b1686c646c721a981a9e06a906eb036dc1bb606b807058168108e888cb024b02a2918f60b2a422f02ba8105486220f7506c60827226790eec8857872d2e17133d0401423b216911ffc04a004a50252c094c072e03b001d841d8c0766076703b581dae0eda476f01030103c0a2b23f2a215c5bd48ca64655a196113b60ca7032b019642a068699034f034781b1486c646c7235281a9e06a906b9836681c1c0ddb035c0382c08e888ea63f781dc50bb847f1449581258138e43de08eca9520913047649d404ee4119c04690244a1d7911740a16174a8764a3d0a2738139e04e8075ba1d698f5a47c6429711f4022208bde05ef813911b34859806a5016810d5c06ca099f89ba823b236290d8c8d4a06a7836681c1c0db709138c9053de411d98f6e111046c52362d0d8c8d4a03530353c1ae60d9611862415d09128490216d088705ef02f7c522a8a4b026e21b291a9406b006cd14228376237691bb68d4a03530353c1b340d9603630444117bc0bdf58930c4761f391df40ee285dc04ed844411b148d8b4363236391a9406a606a781aa41b340e0e06cb0376c1c1606224310b1e0c0b4086460637218e818ee04dc21cb075a8623a31d818dc8c8b06470139087bc4ee62f351de8317416621f5c2d1d17ee0520061d218e518360bc716b74569889f047662698c4787ff02b588ec24745476701ec01f1407c643e4828ae1c3413a4086043e709ee1179a3adc3ff80ec20f3e03d303d3d1ead1d2608602ef921d40c0018c1845545e5da29a8142e0509032e232e9194e0caa0653033680cd806818aed0a2b04edc395877faed0c775410010b488c4747ff11ba116dc0b6f02fa02fb817de05f8074701db80f520f6f07c781f4418be0faa45158276c8ddc0fae638ca17442772904e468d2347987ce8d4f0653819641bb60dfb034001960168c8be7458f02f181116087e10ba8ac6a387917990a740a6f227e83dfd8720c6f246a781660847c2d1d10ae042e16f52329919568cae432c2329c0cac0caf032c832f819f60d0e034c81a780d0c0d1e09d402b68583046f207bfa4b61152e0afe09d82122974ec11d987208d4f06bb12d08200a17700c40a98554a6a109a1e943ff88996455d22adb1b810940076222be076c87ff11b690e5c073a22be0e8aa1cb073087ff11b5515160ec622be0f6b823b2311d1ffc43892340a215c085c2dea4653232ad195c8658465381958195e0659065f033ec1a1c0699034f01a181a3c469703ea03d380f6c0f8b07cf828ac8d4630c007d5a4ea08d568d4f06bb0376c0e1005a245a32166084743ff81a9c0d6f21c80a3e50f7c846921f22e95823b2377d0de2a97446a50353c0d6c06ec06bb023a90b449111168d457c479d83d7c0f6807b82323a4ea011d68b47456d119a9152e0afe174aa15651434055105ada17f00ae28570448b88afa31da2738139e053a05378fc108c8c467822bfc67487ff01ed01f3ec6421e150ffe232cb13f48cd4457c03c321ef91456305846a7c3908200a11d90b48854802a4815281eb69f344376237691a9406a606b98373c1b962917227d048982d23192d8c8e05d805db041b016e486f146a7835d80e100a2b22b48c0803c443ff80f6c0fab4515c3b882ee07ba87ff01ee00fa88f0e451582ed80bb02ffd48360353c1aed0e8a1ffc463743dc115f03ea43ff88c6687b422be0f9fa2bf917a88bda43e721d40c0018c183cbb432e232e919768ca7065501958194c0ccb068581a041a1e068a0a0ba100111d68b4747ff81548155605510204a2d6d0b048ada021c04fd1168e8590045582b1916f415ca08008b4747ff824d8126e05360a8324fec199686664653832a80cb40ce7034001a201a2c0694214b21548155605510204a55b816b685825f3f82b280ac0a2620ad1228f87ff03cec8af43d3a1ffc45e6479d915f07a750f9c8750300061cb91629194e0ca60665834e80d42150609d40f2ed19748cbb432f232a80cac0caf065b019a80d020d1f069b033e88b588532061b0187010fc04004475a2d1d188c8409421c02a68156c8551022002d6d11fcc5b6020c22dfd122e0bc722d78560820022d1d188c841605bd8eefc0ac2862e456381590645423ad27e88400421c84fb111d68b47462322a68156c855105adb165c08308917048b02b190a788bc705bd041c83174100111d68b4746232105816f605be1ddf82b191874862e42460321829e410011ffe065c0340034584ad08936049b84fec10fc347408130ffe07af83e2d1456b236872c3bbe1eaec43545170276a2b4c11048ae2c56d44d3810ea0ce4100108128a9a18520ab68200210080aa4125f282704764623a1768175e42d1483601bc50b448b4646a7835d80e11133a1ffc3ef80fa10ffe22aba2a2c1d8d1146145614198aa743961df53bbd615d040142d223ff889b4854802a4815280e740762079d83d7c0f6807b643dc0206813b63f0146a781ad01ade06c6037301ba41c14450f21f39147c0f74c521442b8b7a911d4900c4653232ad194e0656034c81a7827504522450d028581e2e8f2a422e027cc87421bc50b452e958a0543a821cbc502823b2311d0c42862261f810ff80b448b466219a31d811fe092e08562239d09f40aea08c109cf0274014e814ec0a660535829bc0f02877662821100c3dd513e089fa0f5b627d011d9522e13993d0b0a97057f0bd3dc4cc2c9c117415da10ae2dea423a223a92018899e4653219511956865842308227c129e04b104b7025fc194e0caa032b019641e2e8f2a433c01a6419ec069e068f027c90a048618875b0ffe22258c33008ec8c4748272353c1aec0ddb038401689168c9fb9424c1fc487ff445c82e891154145614192262112fd0e7511821ffc076a03e82fbf1139f112a08008b4747ff1129909d20430222c311290944094604a383af80ec40eca03b62bbe4889e898f44ed014e014d40759421d01351272011228944c460479d81ed224d51181080285a447ff015240a9407b6620487ba8200210050b488ffe06178174888c0854902a501d881ebe07b643dc02d9c889493b944ed8fc05139e053a0533029ac14de0d1a468da1a391a3c8d4f03c0a329c19540656032c835bc0da006d60374838180cd20cfb03308336c19ec0cce032c0b7a80880087e025f010255f9495d4030d03d6d08c8291e42348140879543ff88896076c222522738139e104e584607868274817580ee1112a1ffc0a8b076303d9c1ed68a2b88973f0146a781bc41c15109213b67f421ffc4419051585064886e07d4074503d381f160f9f03e810f9c27720fab61e6a215c61980ffe21d330c19f7c0276e212c1ea0872c1dd208ec8c47455d90d64259a43eb4311218851a940c76037502ca9123e057a11cf14193fa105a443112188587e043fe02d122d197de68e0e46a501bf0afc410050b488ffe02a4815280e740f3b07af81ed01ed407b643dc10f9c277207ba45158276c7e243f0146a781ba41c1406224310b0fc087fc291787eb0c47437621bb91a9406a9070701bf818dc863a17cf047642d122d190af42ee2627f0c4743230322c0b44900817cd04764623a35cc1c1c40721a3cadf65be743db08e90a160f352dfb0d6d040146a7035bc105488bb11d50b27091308cf51f30401435b21ae11a9406a9035203638105484b2201904014705aa6150d52042a600d43ba427643b88200a377d1bcc8d4a06ab01ad80d542fd9871505a454a6818890c080b7246f32edad1aac06aa5fb30ffe21cb0ef6a07630248fcf8d4ba1c6a11a40d6c9280141d0b47455babf290ab88aa622eb3ccc0c3d0b474264a132912ec419219f6af1449bb104e56148353c1bb607086041047643762376d1a940d4f06b9835bc0912846608e90a9a156d0afe278f043a86c7105b436d30e006dbca4f81174239e1a9c0d6f871b073a7e350401547cabf6574bc4ae04754506514563a5e14561c4627b08ea743762376d13b6093f06a50353c209c8ddf2767057e21b4015a886cc8936049b8100111d6886a043f10dbc86d28b0b5e3108eb4623216280b182fd21fbf9e1f96fcc0f482b510d943ce0112209380b0b0e5908eb46232c078862485180535014d80a420a3e056b434f8703a1c111c148d4a03530353c1ae6139d06ed850685a3411210cb88cba465da329c1954065606530332c0d020cc7868707c17ddd04004475b0cfc10d50ca2080088eb47ff03ffc0892044a044b0387c0e5c0e6e039d01cf80e808e86074523a380e928e67446f028a80e588588049fc293a07f84fd0475c100508ec8c47455d8221c127e3ec50827231b91a9e0d5f06bb01af809128594022e024990878883a020caeac856b10b9d0afd0c3609382fdb0eb10fff218383e790f940e5617ed955987ff90bcc85fa43024585072287ff82c281e8c3eee424e24c48200223ad1ffe044a044b01d010b10072c424e04c4446fc23ad188c8fff02c5016300f828b0e02c403dd91d4c8a97024e12928200223ad1ffc0fff21492112408940896047b023dc08f80e1f0397039b80e74073e03a023a181d148e8e040310b403a4c4eec2d250a680890865c465d232ed0cbc8ca7065501958195e06710342034680d200d3a0336019d0198e0cfe067d10abc0a2c05dc04ed8110409a2265c026a2257d8562850c11bd072c449fb16c85a3a311927b83ef505ada1544156c844102688abcc135684d44317215780bd405684321019040c8805cc44c7053c824d012700e588a2e85270fff033f01a24a0b41771fb3c1691188e8ffe07ff9090916dc0b6f05f702fbc17e40634063501ca00e54074803d483e3c1f5487ce47d72b7cc5df24273424e03abd145c0441207a23c3d0ba209d7603508eb4623211210cb88cba465da1979194e0caa032b032bc194c0ccb033881a101a74066a0336019d019fc068a067d0110409a20f0f532e0a2b555e604d444d5a275c0aa240aa03172253c0bd4051602ee011000c40b01a6019a23f91c14850c06a78257d0f249398660505a44623a3ff81ffe41f745b5816d80bc005e10635818d80e480e4b03a203d281f0e07d043e623e9d8448849a024e03aad145c0441207a23c2d0ba209d7164705f18623211210cb88cba432f2329c19540caf06530332c0ce20684069d019a80ce80cfa022081344515a8f0b5579813511356855104eb818b9129e05ea028b01770088005f16019a1bf11bf68d4a06a7835cc0d8c141a04cda413812fe0eab428507998200a23ad0b488ffe07ff9067d1294094b071301c501cbe076003b081d981d9c0768476d21dc583920448432e232e9194e0caa06530332c0ce206840335019d0088204d1075baa2b513ae0551028b0177026581110422001b1911fc8d4f1981021f882642d1d188c849a049b8127014ee0a671f8b23a5d199686664667a19a1145c0ca70655032bc0cb20ce7067d81a8819cc0d3e0220903d127ec84d1075ba174415342bf955798275c618c05c603172266d19148c7e036322cac1a9eac1e080088eb4435010050b488ffe07ff905650a92054a071d83cec1e7c0f5f03d921ed90f74adf320bc011210cb88cba465da329c1954065606530332c0cd40cfe0345011040f02a8ad44eb905e8660c100211b41ba83a850b47449b8127014ce05381f8d21d451996866646672333d145c0ca7065501958195e0ce7067b033b819cc13f64220903d157f284d102e88172009a884ac027707d9163e43ff81ffe411342c481c841cfe07a103e121f191f2cc144424d012705fd88ea746eda28b81a9e04410783a276d7fec23ad0b488c464224219711974865e4653832a8195e0ca60665819c40d080d3a0335019d019f4044102688a2b51e0eaaf3026a226ad1716055104eb818b973d205ea17f6211000dd88ddb447f300cd1a940d4f05078377c1c140b7242ed018895dbe0c0a07bba4e9878dc100181d685d1207c8fc100890865c465d232ed194e0caa032b032980d020cfe207f81104515a855117a00ab68200223ad188c858a02c60bd002b041268093840f303e503d5c0882b9821ffc05dc072703a2c1e9e075645170ac9d86043ff8814c871a0390039391caec0c2449b8127014ce05380a8321c451996866646672333d145c0ca7065501958195e0ce7067b033b819cc044109fb213440e2cae6055fca135113ae094f0256013b83ec80e2f4615011a4f14431190890865c465d232ed0cbc8ca7065501958195e0ca60665819c40d080d3a0335019d019fc068a067d0110409a228ad603e871689ee05c187cfac00e08010401423b23ff880e0889a044d812181cde0e7e0745a1d29812a849a024e03969145c310e11cf0c4642242197119748cbb432f2329c19540656065783298199606710342034e80cd40674067f01a2819f4044102688a2b51cccaaf3026a226ad0aa209d703172253c0bd404402019a283c0a7205327fad0ffe07ff900301f3c87ca07ab81eb01f56adf30220823ad188c878844eb900bc0890a656526e8197119748cbb432f21544194e0caa032b032bc194c0ccb033881a101a74066a033a01a2819f404d11579813511356862e44a7817a8088008fe6019a283c080093ec47ff82a6855e2055a42c1214280f38897f088824cb00d8c8d4f660504005fcf221f8082c1026168e8c46424d0127014ee0a670a832b9810eb08ccb43332333d0cd08ca70655032bc0cb20ce70351033981a7c0a2b17feafa4c09a20d4f043d02d6d55e6310442e302e385c9618ba27b817067fe93f1c5fcb0fc100890865c465d232ed0cbc8ca7065501958195e0ca60665819c40d080d1a069d019a80ce80681067f01a2819f4ffae097204c8425401025154c505e11d68c4642c5016302b14100111d68b4746232fed5141e053902990110413b6265c026882d6d55e604d442a88253c7fac858a02c604a549f64100111d68c465f77218b90bd40440047f24fb108008fff054d0105809582af1186301569123493681f83a2c7816560582446d06ea00b40b30243762353c1a9406f10705038394c1c2d1d0882265c026882d6d55e604d444d5a100111d68b4746232154410fc04400204a2a68082c0ab642e30fe790b14058c0ac108eb4623218b911fc891a455f015a10c82fbf609340937024e029dc14ce05381fc2228bc5e308a2e1fc01e6a832e232ed194e0656068d033f827b883d67ecc87a20753228b9fb3c275d812410011a348d1e4653819640d00065810ba8560820022d1d27b80b5b42a882ad915340409480321951194e0caa033703428099285c90ad109db6049150656f98332d0ccc8cce4667a19a1194e0caa032b032bc0cb20ce70340033d81a1406a20677033981a7c044105a3a311909a204d45579826ad0c5c8bc602f2031f816b68b8b04ed8fcf97e748e9f451704139280a416e1ffe075443c2228b99ea41001168e85a44623a15440bd413f65730212b0105e0b8e0277032293ec80b2b056584d6c0ac08b1e02d02a91d0dd88d4f06a501bc41c140e0e05b926b64311415a810fcc38a0a84fc0a1e760f5f2a0d04015f8a047683b001d98a83422681136239e0d6c8d6f46b9235281a9e0d5607070376c0e0c0b465f7985a28623234e80d4290ea11d6847e44b70a872e29047646ed9faf82e1100c8220321f8322053c82d222da81e1689d729ff09db29ff0d4f06bb141a82f2012a426b4311d0c42862243232661850f3b7a87ff03ffc0f980f9a43e7039180e82076807a381ec80f843e104507829a87ca0843a1f340276c7d748a16050f028681e5e875443c72fb147d8c056a022423ffc0880044103c224ce10a582ffd45e30f6611a9e0a7f4da13d21188f0e0e4384235281a9e0d8a06a70bf642018899e44b3812d1dd2c3ffc603c0f9e5f48a15a8080088eb45a3a3ffc5be60448432e232e919768ca7065501958194c0ccb0335019d019fc3e93142822e2c171e0440043f0110411fc840943c222a6855e2055a43de215f85ff68d4f5dbf0b4742f230c78220815a80890a4dd1456a197119748ca70655032980ce2067402688fa0826a4246847f4100110fc2e4d081305e404ad04d6820023ffc15ac0448526e8a2b50cb88cba465da329c195406560653019c40ce8068a026881351095004094553141682e883ffc0bb813b347cf21bc515ac3e29050b028781a9e04484797a1d511aec0cbb42348eeb00cac2974467f016100ab88a970f790fff0779227687c660fff03c22f9187996bb4342872ff887ff8177027668f9e46efa3799142c0a1e050d035281aac0f2f43aa21e391b1406aa04bf812c45fb2266a137c3e121f0fa2b5877068cbb432b033f87766055c47ff8177027668f9e4378a28781a9e075446bb0eeb1e66c311d1ffe3ccb57fc2326c193c0a1e063721d510e10bba146a7835397eccf83515acb7ce5be804417c15125919cf05d11e65a4ee57fc43ffc0f0889d702b5093747b32301e1eeb8f4f5168e8c4644d3810e80890865c465d21979194e0caa06578329819960671034201a401a74066a033a033e809a22af303172f77914dc0640063f819044ca489ab426a2f781172ef6d20aa21732178c17c6188cbdd8029e29949190e05517b553d5b11d70b4746232174479ec843a0224219711974865e4653832a8195e0ca60665819c40d080d3a0350819a80ce80cfa02688abcc0c5cbd9c142822e3c0b8c0b8e06232f6b514dc064104d5a1351080088eb42b42110010fc0abe1ecf08fe8475af6a85c2a14f2080088eb4623214c414ae064404d5a135111fc8568455f021f81234841620350b4742dd016f04d544ee5ec8cbff51a9e0d7606db8eeb05454306814ac27fe188c8fff1e978f4e87a7a89a7021d011210cb88cba465da1979194e0caa032b032bc194c0ccb0338819d80cf40690069d019d01a5c0d36067d0134427502af30317231f87a883d4a0797a14b0188e8fff1eaa81e397ac0075457fea353c1aec0db703840eeb05dd431ba7abc8580276108eb5ead014f10a424fd2188c85310643099700c0230ea08008c46451f014f14ca484d4464383218095805cc45538409860d0295813fe8c3a429e2279827743ffc14560511051381d511e5ebcba0f1d0fff07792f3d1e7b4311d1ffe0a86064d8327818dc87085e692353c0b022ffd0ea90fff1e69216040ea8b0ae0623a28ac5ffa8d4f06bb01c2077583ccd1e8fa326c193c31ba188cbcf6421d011210cb88cba432f2329c19540caf0665833680ce20676033d034e80d420674067d0134427502af30317210017a0a042212f704004475a2d1d18340a56029e21484147c08fe4277016580a008c8a44238172525043ffc79963bca1ffe05dc09d9a3e791bbe86f146f3235281a9e0d56035b01b281aec06aa1e6daee0d19768656067f0eecc0ab8858103aa2eeb01456f3361ffe0784526e8f3490afc058103aa2eeb01456a41e0ab88ab757df21530154ca1420afcb236715630fa778c8a0f053d83ffc78cc051602888289c14560f9e4797a1e390ea8849c1e4d8f2e80ad495a211d6865c465d232ed0cbc8ca7065501958195e0ccb033d034e80cd40cc7067d04ea0794488c7046f2114411fc852a029e213c84ff431197704bb57452b010e408a23bbf0c5d3c6902b50b7cc4ad0865c465da1979194e065606578332c19b4067a069d0331c1a6c0cfa09d40f1d879083b824295027ed91c423ad168e8c464463825e811bc8b5b422882fe811fc8c3a429503068253e14f211d68b4742e4012f9118e0471446f2186808a208fe4295014f109e414020a5204bc02b53b8487ff8f04c7804078456fa03ffc78ae3c580264a4d3078788f9e424e028b83aa415a896ec10011ffe04b8025c825bc50a08f2f4513014480a200f9e43aa21e3926980bfa04ab013290cdc8cde4653832a8194c067606790102513bc08a613df0b4747ff84d301f3c8a2e0515028980ea8878e4797a14a47844098f466f24ed5195404390228828fc0cd40cf206970eefc13e494d405bb0bff820022d1d0b7804aa05ada1718087c0409432a232ad195406560675819c809a026fe08008fff02b48b7cc5df23be712b42197119748ca70655032980d023bce5df624d30254aefce51688d4f03788ec390df88d4a06cd0b7d00ad42ef91df3895a10cb88ca7043d3bde826521e390a200f2f425d025d824ea10261ffe0f9e451501e392a4c74ba1ffe0937024e04fec0ea88514051701e3926e23e7a168e85a447ff83298779c896e0273217b016e48b7305ada172012ec107f0797a14403c743ffc0992898f49a603e791454078e42553b4c87ff811040f0884c676870b4745c782e5c264c1644148c246a126c0937029c05419256a0ccb4653833ec0d0030b027d70a9a021f0c2e480d43ffc098c3b6402208784823b224e9dd3411d9188e849803248530824f04898200a16911a9c06f17713040142d22311d0a800a86064d8327876ea0c6e470721c211a940d4f06c5035380de2099e44cfa2dc9130ecf3a080285a443520377c1054898716e50d8a037e09e1c4cfcee08262011220cb8865e5daba329c195e0a3f069d033e8275014f20b48898602610edac5b942598179c099f46c52362d1a9406a606c783658134c137208028ddf46f3235281aac0d8a0355155c87ff826f876868a0f028b0144414560f9e43aa21271da3c50d4475ca2d1263aec3a11d6865c465da329c0cac0ca606658331c203488fe44531bff843f101a82d2213990be284c1626d0ad602c08217c73f0d596188e8fff1d8eabfe10ca40c9b064f03e5c1f360722072301d000e820ecf07a303d1c0f6207c103e1031b91c1c870846a50353c1b1428cd175921d5110ae049c050f02b580b02356542100e7e12b4875460964266e0802847647ff8eb5072fe889a044d8242c090c090e03a0a205c081c048004833b0b82d222f9974d62f9e75d685260623a221c75fc3ad746a781ac80d9006ce06db837ec0e10ebc2188e88871d7702c2c11ce86b646b7a35281a9e06b006c7836681c1c0db702210bba4637437ed1a9e0d6f75cf3ae646a7835bc75ae8b0b11cf0c47455d8221c1abe06b206db837ec0e10087705452297808840c6e5895a2f3d428c221c1ab4086674e70fff024d014f814fe3ac344338387c1c4e071a071d01c801c8c8729049f81c450ad4085f731504004200a11d90b488fff04438e9a510ae3a7346a78357c0d640d7606cb837ec0e103a77039101d000e820ecf07a303d1c0f6207c103e10d2a573d40d8a46c5a1d511a9406a6042d810b01bbe0deb037a01025194c8cab4653819580cd20cce1d4682dc93cfa85ec0260824a8088485f14214ba1a8200a23ad08ec8c4747ff82aec110e096605e7017c509bc8bda048d821dd18dc8489441d8249c171488fe430303039711424fc74d83a71442f8e5a836301bc4ab0cbac91a9e0d760a0d2217c74fc217c753c2f380bd82dca1ffe3a5b42c4838fc0e7c0ecb03d083d780f8487c403e40e7a5127e3a2c1d4f0fff1d2b239f80f443a3c0f83047647ff8e911145e0719073703afc0f3c0f4747a581ea809040484049f83a7d15ac39800db107ac87ff8e8fc74748e5e1d1e0ecf87ff811240e80b9ea1d123a0e823b23ffc74548e1e0737839d80e828e87074781200120c093f072d2e8ad15ace60236c41d2a1ffe39ea1d092e8901e8c07b17441141a46bb2353c73a2baca1ffe0f9707cd81c880ea88ad673f305a44623a2f3c179c15e0063722dc9185617421ffe3a0e039103d19d03450691ae68d7646a50353c1b1406f11cd7aeb287ff82b58738a8d4f036301bc45d64b9af0a0d03e5c1f3607b103aa2e601cf243ffc1e5eb6044463811c50cc48cca4653819641a340d3a034e04ee47156bec21274c3d61ffe07c247cb224fc37503a9e1ffe39c546a781b181b4e06f117592a33473a239af0a0d01d51737e850a028603cbd0f1c897f025891108200a11d9110e092a0425811093aa286b04259010641a9406ca73450abb0443835d80dc428b44a0d0ad787ff8e6bc28340f9e5cd02cf350aa4055102bf0c0b82a4c28d718002b2d50aac0b73516d0d73435d235280d4c0d9b1cd28266d511a84c005e71a7f82d222598132c5012511a8bce09bd040047ff83e79679a857e043f0bd440ab49940054d011000f78840946532a380194e078e4331012c418160472444f84fc823b23ffc1c8c8e4a02408241c127e07115cc006d8872bc1605c2bc100508ec8fff04438e28d10ce086b021b021b8121e0488070f8389c0e340e3a0390039191c940729040b0206c62568d4f06ad01b180da006d60378837a81bdc0e0a0ab0a215c10cc8ad6046d0e5301cae85880310a309c0b488b7244b302f38137486ca4976298382a90154408c8c0be168eb936453b814e00a74150656f98332d0cd093b906538196419f60699069f0ba540e3cb91042a80154471ba8b7316b708eb45a3a311971808afe038f2e2941c5e8a161c758e44d19f6867e526ea329c19540a760533029ac0cc00ccb068d034e80d40087e0220023f908c83240430c030681836062e52c60b5b97a004009c882b7cd14cce3f2168e85a44623a4ee4156c8a9602a602d6d17160b7244b302f3813748b8a4365218181a940d9a07070ba506374346d1a3c8caa032c8198419b60cf6032c021f8080084400204a119015340ab6430d01749817c2d1d0aa00aaf02a9015444c6e38dd45b982d6d1a349f9e4653829d819f6e34a0b488c475446a2dc9132c05ec02e8230ac13948d9a56528d9b820022d1d1a348d1e4653819640cb40680034a01a640cb00409421c089c142c6acb9460d02de861d479c04ad08a7605378e29119f68cff4653832bc1a340d3a069b84ee4187c861e460b8e2ac1c5e897f0296075649f042d1d188c8c1a060d818b90bf42d6e08d2c4b610fcbf2a1ffe388557fea353c1b6e0ddb082d8e2290f848b0b5fd91e7002ad233ed19fe8ca706578332c1a340d3a069b854183ab493b909d4029bd74acd2f1698a34cd57ecad2846f3411d9188eb872451b814701476105b436d236d91b6e8d4a03530353c1b340d9603630bac9260019ba3aa304764623a3ffc703e8589058d02c6c1c7e073e076581e841ebc07c243e201f200c620ea7424e02b5810be385443632353c1bb62fec42bf05511143c2f4b17a8b00085a3ad2a570728a1e02c08d59508401d5142590266d12fe0f2e4463811c50cc48cca4ed2a329c0cb2054c068d034e80d380b5b49dc84ea01836187a1f2c8b0a02d021bb11bb48ddb4377235280d4c0d4f0354836680df00d5a07050d3c80dfc0f2e5799814281eee8aff054b8bd440ab4855049350fff1a5e2215c698a37b5056b0dff509380a77029c014e81d2c0754474f03a980e58071003a803ab81d542df30a832332d0cd08ca7032c81a641a7c37ee461784ee46940ae95058307529be483a980e580fff1be483a580ea88e9e038801d401d5c0eaa1bf7ad0fdbf74dfb00eb08b0a67b10c2f1a50215f86fc28d4f06a701bc41bd4087e1a1ca15454774311d1b2e0db706fd81c200e1828b45a66ab35016740ddf4379235280d5206d206ff01b4409e037341b2da1498179e063e4583060a820022d1d1ffe36e242510251809480712072d83af81d940ecf43b483b6c6f6a0ebb42850ded86b561dc20b02de82080285a444bf814b0222084b204b30754510961e7d46a501b680df80a8a426d026b8136c312b42f8a353c0bd84b9e11d6847644fd0dbb108c208c61b962353c0da00da70378813c06e5a373403ae2ceb011fc8ccb4333219a1194e0caa032c819880cf00cf6069f011c9273c089f0763a2c186e740448443d021bc6ece8e0e4707a1c250e148d4a035301aa41aac0d7a036d01bf00d800d9b036481af05ecc2ee90244a4b341496249a08ec85a45ba58dd640912852e17b329e651afe85ae06a501b280db406fc5d6b0d73435d235dd1a9406a6035481b280db406fc06cd81b245d6aaee902f62ccb8623a292c164e3135449322cbc1af68d7e463721a980d520bcf06db037e80d9805f142f62eb586232299814d609ff427b23069b7bc1005148e04b104fb2266d083404c03aa3371e11d708eb46bb01b041b6e07081a66a377d0de48d4a035481b480da204f01b88a197119768ca7032b0332c198e08fe42392ceb0113e075c4523812c44fb423ad188c8c475b76823f91996866643342329c19540659033c033d81a7c36f6443788c310a5c0a8a428f0291c0a4c075c4637213d918fc0bf70c5d0c464623a112110f40a661784027fd18dc8c1a5d912f8808ed047143312331d194e06560665819e8197609fe45331d5a855d8221c6c5c8ddf437821bc50de48de646a501a981a9e06a906ab0355c0db406e1035881b001b360dab06bb01c20516886d1035502b5d6cce36c51575b6b78200223ad0810044a044b01d080e8c0e6a4285023796d7285816ae934d519ec07498475a31195e3036a742c5016300f5c0f8607c7011e008f40626043f0bf6069a033d80f9536356d1f0c464623a97fd4ad0a83f0333219a110f40a760655019645e1031044351034f818dc8b2b063782f3c0c5c85f1460d017a46454d9850afc058119ec0d9786cce079c443f097506ce2366f4230823186cfc8ca7032d021e97d1c1001080288eb423b2329819960409447f220ac09141d514244a212d7b3433ed194ebe566cd42f955b348329c0cc4237a0880c8e24bfea83f6539040144438c4b5435e88d6021304429b2e0d6ac6cb2850a028634cf850f36598637221e97844bd4410fc04004623a97506c7aa7744653819700cc4256852ffa110008e48a6b06672561810f406561784032ac5e368c6e4204a66dd0aac0c6f02281ea493ba819884bfe84400238a199919540661119504004475a2d1d1ffe0546054702a3db0dc100111d68b4747ff8d3351a9e0d4e036801b581bd40dee1afaa1518151c0a8f071b81ce41e7407ae03d8ad815143c058102ad233ed0cfc8cff4653832a8195e0ccb03408199008e2847242308c4b40f2888c6047f210e59654d6ac7b9c3ffc1f2e0f9b0797a231c08e2866246652329c0cb20d1a069d01a70277213a8187d040045a3a31191ffe35b91ac522eec177c0c5a062d8391c0e840c4b07cbad6e9143c058117a8821f86b76b5d5432e232e919768ca7065501958194c0681178da10250aaca0e64ad08a6b02200100111d6956e0ac30d70d194e0ca606658102511fc8a9a02280158508e4939a0d0308eb47ff819880d000d16023921589122e164a5efa2ade6b563e9a168e8c4647ff82fa817d605f6062b818b01c9e074602d403e6d6b5407d6458533d0850f016045f0a2f510239221f86b2834f2079b2d66c4ad0a83f053b09281256e30ee0cb88cbb46538195849408d36029a0c3b8475ad63151ec8a6b048b02c184ad094bc1efd194005830f7e82002100511d6b564450f016046ae80471444b0abac6adcaf18021001548118e082a42590266d12fe079617a58bd4455bc19890cc88ca706578346819fe787e11d68c46578c0d5950b14058c023c011e80c4cbf62605cbf2a1ffe354c42bf0d3540e44074007a301f041f3c887e18170c00161ee0b4747ff8d539171e05561446229ac160e2f310f790fff0ca024bb99ec01f281cac0f5703a48d3c80f38850a043f01001168eb53317a88d3bd6000855005c78155851ae2f650ea8a1025098004380220350f857f81f01088004004200a23ad0b48956e1a87a13040980099605b9220a916e60bce0415820dc1714840945f981820194c8cab47932329c0cac065c066b819e0199c256844af023f914d6045113e504004200a23ad08ec85a44888212c812cc04b10ea8a2dc94f328f264427817b00ba08c2b02970b32c0912848a047f2332d199c8ca7032b01968195633bd0813097f02960cef888841001168eaf511800215691534054c0204a32990ca88cae4653832a8195e065c03310cec10cc20cf60677895a108e28b8e02e4029986260bda60afc34d269a30b0a0e930b0a1cad24cc458507ca8793275643ce437ec688c85ec0260817c522208bcf04db2e9f8623a36290d8c8d4a06a7836681bbe0e0e06fdb4b28623abac91a9e06ce06fd81c2069528d8a46a50377c688c85ec0260817c5179e1057574fa31b90a5cbc4a0802899e44cfa5585098004b206f3220a91aac1aaa1ffe0abb044382b586930075457fea353d76ecc9345c540e9619a62215c1ffe0e9e075301cb00e200750075703aa80eb0b34c5a1f8d1cd126c0937053b814e82a0cadf30665a19a127720ca7032c833ec0d000d16034c834f85d2a087e080aa55b973741001080284765a2c215480aa2344254772353c15560d7603608b89d5fea0de64204a3558105606aa1264220a9098004260425844415ecc094f67cf0440043f055b868a02e2746a7835381bd4d0e6080086f146f32353c1aac2ff5035501025683413b968550d9706db837ec0e10bad61a9c06f106f5343b850b028680e9c9d591d3733fc043f010010880156e1a0d04ee4685404094653232ad194e0656067d81a640d3c13a8681b04014475a20ac153424c8441522ad909800cfb433f24441194e0caa04a78332c196cb2ee08008401468f219640cb00409441582a684990882a566121300129e4442168e85a449dc82ad9152c054c05ada2e2c16e4896605e70266d1714897f05f981d39183630ea0802847642d2215480aa228ee546b82aac4990882a42600212c2220894f04b30b2d516e4852e052f017b05996048942450110011d68b47447f255b8202a8ccb56610329c16b6865a03400345965b430bc67a033d4581233c087ff81d515ff68d4f5ffb08da19e033cd8259082a855d8221c5ff68d4f0378838284cc0a9834707235280dc206fc056b93da99a62215d9d5425993ccc20ac153408a6020c2253d1fb410010cb88cbb465381958194c0cc70a09040987ff033ec0d240bae156f0a3f0228a8e282002100508ec8b4750c88c9346624333646a7835d81b2e0db706fd81c200e18070e12f22c4a159beb15242b481660166c0ddf44378106420ae848946a50754547ec852605e7812281c0e042004a7812c41514863e4310a14a017e60c1719aea127066be337044a3012901d768ec743ae227fd15fe0454033d24bac2394c5f011d6b36b19b0a23e99b2423ad188c858a07bb23c6915fe0a9725f908eb597ca23c85e30044065f3050a02860789874b03a781d4c072c038801d4949908a9719a6a24d82a0c90154665a22b8194e065a08310440668f324d04cf2267d098004b23aa3047643a80cc1c649a331203a922a5c666c8d4f06bb0c5496250b32042cc01080091288763aa3040142d221bc41c142eb25330218890c42a98345c382f380c040e0e48882c40c1a9404c002f8a1b283aa284e1020c89ba8200223ad08ec8d7617fa8c4a10812859804158122547eca4c842450253c9d14c3291a9e070c12f22c4a10b300b36082ba1498179e0c060c7d087e2add2afc27d904c008850c7714c286228200213a009a889ab420b02f1812348b1e055f2a47846d0217c643e8ad6157581001168e8c475964a1518151c0a8f020201018169c05a9196ba2bfc1eb4b0ca46a78365c1b6e0dfb038401c386250acdf45978377d18dc8d4a06030381c311423ad0ab49549467da33fd0cac0ca7065781a08200c8664021c811c9122e158264ca156e0200223ad4322324d19592197119748ca706550329819960cb60204a23f910560a9a022807545083084c004a7899b822422998655c8ca7645b08eb432d0198819f632860238a237915fe329c047f297fd08a20d4f07050c3284cc086224605078c820021999199c8caa032b0336c19ec0cab06770102510560a9a0453075450980240603c4a1e4409dc050044ff2c31825f4100108c23270433323339195406560330832ac11948409441582a683aa284c004cda253c083088db178da66dd0aa2883e4bfe8d4f0378838284cc0a98345e706b941c1eaf8b435306c08200a10803aa284b219268267d2220841918a92353c0de20e0a1446a18890c42a98345e7018081c1cb10306a5017c50d9404e113750d8a46c5a1b191a9406a606a78377c1c1c0e1a06cb036dc1bf6b37e125eac1e0b488cda033d0140912dc04be44cda2e2caaec100111d6865c465da329c0cac0ca606658331c0812a3c411fd040042d2232981996040952ffa20ac1a9e1d514363038284cc084c00bda1110820022d1d1ffc0ad61905a1518151c0e37020302d380b520eeb567f813a008908cbb432b033f81a4c0bae156d31eb1903a10e81deec79e080088eb45a3a31191ffc31e7443f017d80b4c05a8077ba13a00890a4dd032e232ed194e065606530332c1a4c0409447f22eb815340521055b2154137ec100111d684340727b1e38200223ad63c684342a4d04004475a21a8080088eb4623221f8636c84e812b4293740cb88cba465da329c1954065606530198019960676033d034e8196c066a06638102511fc8a9a02280148411bc8418536482469119484ac1456a4ce10c7004ee02a8818b9156c8a563ec904004475a11d9188e8fff055d8221c63108d4f06af835d80e10070c12f22c4a1165e0b3602cc031b909128c6f02450293811fc8ccb46672329c0cac066203400345819560409443d020ac1534043c188c2227c08e48aff077721648180c0ac645e3063e870509981619431070311230281ddc958645f983b9908a80a6b271b04004475a1128112c08970226020280ad4316c442f8c5ac11bc87304663a13a008744aca60481cb2168eae2a10c88c5690e588e6a4437823790cc48cc74653819580cf40cbb02242299843a2a42a5c54072c446f2331919540d0f18a82353c4618859862510e0a1865018890e788bf3054b82bfc2b8c311d0e10070e18928c6e859f050691aec95ed46a781bc49d9c11d909129bc5485a90c0863722f680c948c2b02f8a2f385b94292c164e092642d024b646bdc1184118c079c4eac8277d47e49f0c623c24fc36c43a7e0e1c2b07452f018489fbc14f814fe0542049f024fc36c4059c03a623968283485dc0c141afb823b2311d1aec06be03840c4115e100489459b0a2d463741ad91ae48d4a06ab0377c1c1c07065307074c457f8c3287774bc21583c311d0df88dfa437f235280d4c06a90707037580db806ee18568c6e828501431265c11d9093c108b519b05a444b7012f909cc8b8b17820d9b837e237e91a9406a60f3ea3658179c4c5e168e8b7705bf04ca87ff03ffc0fa80faa0393039381d140e8b076d03d381e9e0f6b03db03e2c0f8c0f9f03e803e691f5685161861a3ff813acc306165e16820b48a66042d72edf82de04d685a3a1728171c2ada1ffc30b10220878682d222edc0bb22dca0c4486214603030986374329919568ca7032b01970199c087f0a83283d84df30a189ee02a69076c83d52b44311d15760a5e032301844151485a0576f8292c5954154412fc1275099105a442630c259176e05d905b921bc51a9e0d760a0d0571982c43ff86120849a024e0c0943ab4352835b4c1e50afc30831845a353d82c43ff81c14104e1330218890eac8604057f87be8a0d235cd1aec86bc46a50353c1aac0e07037881c294c1c3ff8604c075658170c1a528348d7346bb21af11a940d4f06ab0381c0de2070a0ae329838200a2d1d600095c6182881569171e2a0c582c2353c1a9c06c6146b89981105489660260099b855d8221c1aec06e206ed81c200ad8c08208008b4747ff01530152e0a9a03df21025194c865446572329c19540caf032e019880d240661067b033bc4ad08bae42740299814de0b8b05c7017201dec8471576fabda51a9e09275d8f04be0a0508eb467fa9375195e0a6f0332011c50928bcfe127e058808272353c0e102b2756a1047658028c4787ff03ffc268e2ff81f35040142d22311d1ffe0bee05f781ca80e9007ce4757a3eb9187e893f02c40382d530aa94d43548109809800d8e133d0b4642d127ee50a5c0a5e2039055c455ba154531bc35385fb2baca0dc40dfb03842fe887ff819480ca03e7a194c8cab4653819580cb80cce12b4297fc09d01d3208ec8c47458d02c6c2d04311d1ffe0abb044383d1c0f840ad7145a02f9917ce85ec05ed04b78bbd43ffc16163e7a207e10060b022fd20f0fabd353f3c84e842e90cfb433f2329c195410064340810e0153415820800afbe42e904ee51a3cadf3432c813a00cb028ee0204a2a682ad41001168e855c455ba2a685158840942e50329919568ca7032b01a640d3c13a80c3d0ca70657819641a340d3a067f81a7027720b5b49d402add0b94187a08008461046d8be2d5ecc0cce49732195809800cab04cda1025129e0a9a083104004200a221c194c0ccb0204a20ac10cc84400213023ad08ec88fe4245021e85ecc1226198e8cca432b019641976069c12b4229d861dc1001168e8c4647ff8156915340409432a2196119540659068501a301a3c13b942ef02ef80c50056842200b2e94700232909dc27fe0a5caa3e168e8ffe0653232b9194e0caf032e019880d0006920677895a108e28bae4535816e8512ca16344ef22318ab7421f80880bcfe0aa2055251591e1f53128ab78200217482772a8fa068d23479194e0659067d819600ab48a9a27d904004475a33ed19fe8ca7065783298199606640204a23f908a011ca0c44af2a0c430b4756f9895a116b68cba4a5e216e8d07410050b488abb04438bb7d0c0805ec05cf0a2350be2883602f4226bc10cc884b1395040042ae27e590bac23ad08fc0e9e424e225b86538332ca8341360913c2aec0d6c06ea03760381c11ce85a0431122ba859541b200d9c0db706fdaee985b921a983784311d0d6c0dae07038239d0c4484fa063b8a4f85c58b5b822012b5977802a291b6c8dba435303558273a0dde0b4104764623a31ec149c05a0482e848985250a8a85ed029785d2885f149260a8a8311231dc5454247c473c33c9195419fa0b4886f12bf706e2056ba8b4858583ffc0e44074007a30406949880ca64655a19610b080f9e4653819580cb207bc434c81a781a3cba5618de18ba08ec8abb0443835d80dc40ddb082ba12250ad84b72149c2a2a08e8a974035b21ae11a9406a9035203639757c169127662cd416e50d4e036301bc4080285a449d9956784cfa100508ec8d8a46c7235280d5206a4035c0a3e511d488ce023412a886dba1a38a932e9282aca28680aa208af05ada17f02b8c23a908d04ae215fc4ec217b40a5e13972e20572082d1d188cae8045f502fac209c8d4f06bb01b045d08b99a1996938e4ad10a77029c05419294e30ea1ffe2e4a1735224dc2a0c8ccb46672329c0cac0cfb0340034581956068e16f50787d15fc13f6454d02ad9159422623cad104e46a7835d80d822b3116f5095a10cb88ca70665ac2b8200224dc0a6c15064665a3339199e8ca7032b032bc19ce0cfb0655833985bd404d109fb2135157f2882f02a88ab685958c8a85a3a311917760bbe05df841395c540d4f16c08ef3829d029bc10fc088e5c5704c0105504764623a2aec091404894297016601514ab0742d023178163c0b2a4527a24690adc04f108b52b8c5593841391a9e0d9706db837ec0e10070e59bf07bc49d3078e855d8221c564e104e46a781b881bf60708056b95e486c724240475414841914859611fd0fff16f803e5c1f36072203a003b3c1e8c07b103e08ac9c209c8d4f06cb836dc1bf6070803870b37c1de484e8021d015a96fcc35283524148426a44ee51a3c93c6432c819616f5415a8278c8438021c93e896a82de793de229e814bc183d42f72ccb820022168085c102611d68c4647ff01318564e1fd04827215a41a9e0d7603640365c0d9c0db706fd81c200e18070e166f813485b7a858a058b016301d940f8607c7018a41dde85d209dca10e81a348d1b4653832a80d000d0a06958158117ac05560ad12dba02ea017496dc4396c1d7cb3f6080088eb423b22d1d0b488c464623ab6410a300a36038c01cd80f4807a803ba22d6d09d0043a068d23479194e0659067381960135684d445e3017c50bd80bda05b92ac1d18dc8598059b01225149c063e46070666c3c54100111d6ad8c04352d8a83a101d196a242d1d188cad7745dd82ef8177e0ef34274010e80800887e1615a332d199c8ca7032b0339c0d000cab545f0b4746232b51117d605f6077ba13a00874087a043f0110058568ccb43332333d194e0caa06578339c0cc20cdb067b0339808c804be02688b5600a020f3644bf814b04e3c29a814340a1604d5a1e451e6c8bc6029626d0879d01eb81ecc0f6e02b504ef01aec0d9706db837ec0e10070e0200223ad08ec8c464623a1318564e2cdf168b2203c08100897047b020280e6084e8021d0174827728d1a468da1a39194e0caa032b0339c19b60cf6033901a78097c04d11579818b918fc2b0746372166009128a4e0545214a00a580e6a450b030684ffc100111d6acfd0435021f808802c2b4665a1999199c8ca70655019580d000d0a03470b3fc2772840045a3a1518151c0a8f57c1043a0775956e820022d1d0944094604a3812900e24080b03aca13a0087404401615a332d0ccc8ca706550339c0cc20cf6026a211900a3c0a6a0298827f81514852c1d770448429b04d482d22311d59a80b7242f6017c5179e0c6e482ba29780b34b232188e8bce04b3017c517b40c6e429302a2909c442da188e8d73435e235281aac06fc03852ca1920489f293438ab68475a34690d1c8ca7032b01968199c0418445508fe821702a68516c2ada44e29a1e080285a44623a35380de20dee041522dc91314055402f6013990ba08d9a46cda30ac1a9406a6037e0383c276c17c6168e8c46432e232e919768ca70655019581a340d3a068f834d816b693b904ad82fe816feac51187512a0209d2b2727670c2b0c95237c0eb5047651862415d0912849005e781238151485f14475227180d70899e43548d8e84ef03ca9459004692c172c39562781001080288eb423b2ac9c10fc04400204a32ad0cac0cce1615a23f91a9e048a06a7035bc51f288ce02340122510548d7342190352811d486ca044f81178083c041c048d2b14c0b200f7f276705a449ef8c47860d02f1c317410050b48894b02530492d17bcb11e09c88a7a09b90400443d021f81394840946cda3679195686a60354819580d7406c206672bdc8200210050b48887e0204a32ad0cac0cce1615a353c0d8c104e44a50252c4cdc35d80d82af721ae68d7646a50353c1b141503209d0474435b21ae11a9406a906df0373c1b1c0afa44cf21300555423380b30047442be28b1435b41691188e85e002f085f182d222dc90bd82c0542f8a134909b004d90545214b91864221c0bd804c1027222729133c852e02212363908d006a9035c244385a3a332d199c8ccf465381958195e0ce703470339853f42d6e08008b475598810250a8c0a8e05478af71199686664653832a80d000d0a02b021585163c0bc6548f08eb559604768200223ad168e8ffe054581c701e7607b403db21ee00eec84e8021d0aeec085c04094653232ad0cb08ca7032b0196419ce0cce03390347809a20b5b422001790265c23fa080088eb423b23119098c042e02a881025194c86544655a329c195406560673819f019b606910667019c80d3c04d1043d0110055e608fe4317212280a4205ea026a2253c5728099f46c5235281ae60d7f1548848982e8817700f7493a80306014f10b988a5612f7040045a3aadb91516071c079d81ed00f7007764274010e8089093c6126e8197119748cbb4653832a80cac0ca60665819c40cd4067403450102509a229f9157e0b5b85a3a3ff855d28b4f02d4016a456340e2a03ba03bd90eb405510200211d9564e13b308272353c1aec06c103840acc408128a9a14fa8122509142b4d42e903be95306a94d423429858475a2ad949ba84400533023f9168e8ccb433323339194e0caa032b033ec0cc20cf6034702ad908c813b902e402e381df4850214c1a3b9d529a88d7530b08eb423b232ad0cac0cce0220021e811fcaa9102450489823b2377d0de2a974557ea35281a9e08ce021901ad81aec0489445b88ea8200213a008740448432e232e919768ca7065501958194c0ccb068d019a819fc068a15758896c55f8102608ec8c4746bb0376c0e1005a046372165020e2852e09132af0080308eb47ff82a680aa20ab642ad24ee40b04aaf127e9052205e509ab829095d086f32a5d11aac04680355082a8200221a8475c100111d6886a020022d1d188ca25b1532217d8559c85aa05dd82efc1de684e8021d011210cb88cba4653832a8194c0676033a0102509dc84ac13552a8215062aa280eb42abe49d9a1bc51bcca97446a783558119c046806bb01aa808804b9a0800aab9421c010e427f61026080088eb423b22d1d188e8abb0443841391a9e0d5f06bb01af80d820ddb03840110010f42a910244a122811fc8ccb46672329c0cac065a0655833b80d1c0409427722d6d1056054e04ad810f00830889f04570aa38777414b8119c059809330b27049321681149c423209d0043a1456a1121147c065c42772329c33b41001168e8c4642a302a38151e0eeb4274010e80890865c465d21979194e0caa0657819d80d080d3a0340833e813bc84ee5131028f80c5c8a56029e219040c8015a208008b4747ff0a9050a8c0a8e054783b181ed68eeb4274010e80890865c465d232ed194e0caa032b01a100d020cfe02b0a1581178c0b1e15242174455b44ef01bb60dfb02d0217c5165605e90ad1040045a3a311954588bbb05df02efc1de684e8021d011210cb88cba4653832a8194c06740340810251354882f0ac32a0c551481d6950bc1001168e84e8021d07e780890865c465d2329c19540ca60338819d0081284d114fc82d6d1dbc2a1346a781bc42766413a1abe0d76035f01b041b6e0ddb038429f7820022d1d1ffc07d4077b213a008741f9e022422d6d0cb88cba4653832a8194c0671033a0102509a205e404ad09aa82630a7d1119ca4320800847645a3a311d157608870244a1228538c851e0535814c415149f9e02960297818dc859414e7210e8147c0448432e232e9194e0caa0653032d80812882b021e02499113e045c03c882a6816b6895a083108eb4773a95a10cb88ca706658a429092823fa08008b4746232a5b8534884e8021d0a2b508908beb076f019711974a9740653832a827660ca6066d019c40cf406740204a12f809a204d44256080810f228bc61368214a00a5809ff1e6d04014623a2aec110e0ef703ad0a5d02766298514c183be953120eee4593822e80b4088e7459781ae118dc86a9052703638124c843c441d010c84cfc2a5c5282297c057f055a8383287894a6c1691188e862143112309c0c241ad916e50400467da19f9194e0caa06530332c0cd4a3221bbe8de646a5035580d6c06aa51f304610234811a052560ef70773a1d68527c0eee54aea17440bb80efa457f02a5c0ab89e7052ab0a9714a08a53452a40efa457f079c00ab4a83f067da329d4854311d0c42857a030904acc2d0410051c0e8e0b4383235280d520d560352036381ae4082a4219103d82a80a25915fca3ea08028c47455d8221c164e08ba02d022cbc15e60c6e4527024990878883b0219015d911d48dcb43530d6e85a3a311909d0043a1456a112117d60f36432e2329c19b4067a025f05018473a2bdd15f488be05978277c51f830ba119c059815ef0476455d8221c09128d7346a501ab80d9408771375052e02cc1177866d019e8097c27fa08028476547ca233808d00489482ba20a91496087605e7a8ae84bf814b028241549477410054886103e08e9040047ff815f851c80f9707cd8a2b4108c04005456217500aac13b9468f219640cb00409421c28b6926f28c7895ba4a0823924dc84f5c23ad194c8cab4653819580cc40cce02392114447f41001168e882b025901025511a865845b9819641a3c2d6e08028d4e036301bc4207e55862ba8102608800aca0ab70a2e8517c8b0b058303aa92b0c3dea515a28ac42ea015592e8c2c2c160c0eae4ac30f7e856525d1852709268623a37ec0e100be645f3a2f689db412c826f499345a3c1001168ea17d05ada15300ab88cfb433f233fd49ba8ca70655032bc14ec0ca60340834dc187c840945bd010e10b1c1548ad3c9c610ba2276144d38a21d0afc0552144422c294464a1a82d243ffc49888b070ad387bc87ffa4cd85a3a16911ffc284c07cb01d281cae0fa603dd01f580ee2055602a90a1a1194e0678034001a48175c8b7302dd02dd80b7804f60793212c442c6a5d446a781b180de289ce08008b4746530198019960cda068d01025097c0b5b4415810e016e605ba142a81e710a58279946a7a7788475a976948284fd209b884e20be30b4747ff83e5c1f362d6e08008fff0557815584934237c140d83e5c1f360e4603a081ec8108ca0f214cc052a0ab7044887ff8864450703cbe08701586168e8abb04438a085194e0cda033d034681a5e04be05ada8fa14bb48b730294013f84f32a7f046a782f680dc40dfb056b8be685a3a3ff80d240bae45b9816e93be4100508eca7e44413822681136044e044f03a1c1d1e0552020022d1d0b488ffe0b05a305c0c240c270615039ad4fe08ca7033c01a000d24069411c3a2eb90870156e45b982dd80b780409429502dc94f0c8ddf4523812c41a9406d213ed0b4746232311d1a340d3a125022d6d14ac0b7303172998118de4d2e08008b47462323ff84fa68bbb05df02d2c175c95494349219580aa40ca703410329824c615860802847645a3a311d4ee685a605b9816e80b7827b94209021ac086c086e13302353c1b2e06ce06db81c204f788a7a052f156a8623a272d43542a2a080088eb53be215484f368ca706530332c19b4067a0204a8efd087005280533095a149ea8cba46a7832a81c140cb603408188508308ac646150245c1e54852a11fd0680114321638200a16910d8c06f1082702dc92ac285ec02608266d09641d514425879f51a9406da037e02a29136c17c6194c86544653832a80cf00cdb067b013d8097c09ff0f13266046a789de10aa497521594056143402329c199697fe168e8c4647ff02eb92a928692432b0329c19760d1a05ada2fac0f70055212b422998432224a01e6d0b4747ff099494caca701058502abc0aac272003bb03bcc1dee075a03bc038ac0aa4274d05d722d6d25da1a4a08ec8b474623a2dcc16ec05bc13302353c1abe0d76035f036dc1bb60df206fd81c200e1825e45333816810b300b2f0244a31b909140a4e0545214a00a580ee75340a329c0cf004f607732301c0c44863e4703a17b82ef48d4a02608309c1bd61742168e84e8021d01121197686560aa4a2d2d32e499004ca4a65642ee09c0416142704138681d680ef00e2b4df10b474274010e8278c270643e2099705adc9bf51dac9be60e520ede03e426f885a3a3a1c1d1e264d0e6326f8472501ca41c56a65c4d7b0400462323ff81ffe26c9136021ee018940c4f077ba13a00874055212b4219711974865e4653832a8195e0ca60338819d019f40d470204a1344135684d4464d02f180958053c43c8a14a04da08d4f0705099811814188a188e8db706fd81c20151485f145251a9985a3a311917760bbf0779a13a0087409ab49c82568935ea99700eec9ab2168e8b5b468d23479194e06590340019604d6484e8021d13c68200298dc0aa40409421c089c524f411d9188e8b7302a6099700aa4266046a78357c1aec06be06db8376c1be40dfb03840999c0b40859805978122518dc848a0527031bc15148528029603b9d4d028ca7032d033ec0d000d1602ae28a18168e84400565015850ac08b7b451f04004475a2aec110e0ca60665833680cf424a04204a23f9097c0c170415827f90c42843c0230823181c0e89264b05a1d311a9408ba06e30adb8623a4d08453005f1431122f6818ec31ba0b4886f10705058105b9413a0087405e40224219714c8a32ea168e8fa603eb0993477d42d1d1ffe0f9707cd83bc909d0043a09e30112116b6865c465d21790194e0caa0338819d009a28082134e25cb52f5898e91ffe0a97497b263407d301f58168e854c0555a62682ee02d1d49340a97054d015301556262a43da01ee131342d1d4c488e87074782d6d0aa485f608008b4742a90102542fa0ca6432a232ad194e0caa032b0197019ae0678066d833d8199c256844af012f814cc260a46a7897fd1c94072916b706c60378838280c44862145f98305c4bc604f604ff88e5c3c4c23ad08ec8c4746bb01b381b6e0dfb03840110011fc887a0245012250a5c0a8a4293031b917b405f1426c09cb87ff83b380ed0877151be22c38152e1d921bb6977a0b48897f030a055744cdc329c34041689168c903342971fb98623219e81a5e050144ff2321860f421bc2adc892746190b4745ada3469194e06801131249e8200223ad168e8c4647ff8935d0a500a66029a093740ab8857e124d08df00aa41f9e12a1217704ad0865c465d2329c19540ca603300332c19b4067a069d019a80d0206a00204a12f80870258a12d003e5c1f3607b205ada86444adc3cbe11d68b474623295d91c7607b403dc02d6d49ea8d4f0705018890c428bf3061503ca90a540a56047f218b9178e05910c7304014475a11d9188c889b044f03a1c1d1e160b460b830a81cd6852a052b0140511fc862e42322236c0b22246a11d68b474623295951c94072911fba2d6d0a540a56047f218b9178e0591158d1d5a4224210e09f84100111d6847647ff8197119748cbb4653832a80cac0ca6066581a040d1404094415810e04a9288da0827216091a9e23c006bb036dc11fc8a8a44939e208ea8a130049eaa51146a7825980d8c266e0800847645a3a3ffc15760f9e43a50395c1f4c07ba03eb02d6d16e6251149d9a377d0de28d4a06a781b680dd406ec06bb02a29149605260523812251e4c892702cc055b80b40844845952197119748cbb42b70329c195406560653032d80d14040942c12256c114c1062080285a44623a93d51a9e06c60378837b8209c156145b9217b0098205d044cda30ac09641d514425813993cfa8d9b46a501a980db40e0f054521498637411d9188e8d7606db8376c1bf6070805452292c0a4c048946372249c0b300bda0ab7016810be28448458f02f181974928f158d084608010cfb467f2329c0cac0ccb065d9d5a925d215f80ab88cfb433f2329c19540ca60665819a926143e791616576a1ffe0f2f4eac878e8388875451d3684c0480d0fff02c30754820023ffc0aa404094aea054301f3c8b070f79040045a3a31194934237c123f22fac18ac0e8f03dc01698189407d642ee0154843220f3652502329c493c84380204a195119540cdb067b1db4866d019e8eda43ff80d00069405e5a1638200a11d9188e8fff058d02c6c0b1c0721073f83b380f6007c2448503e590b4085dc03762376d1a940d4f06b50373c1bbe06c608270558515eea19130b323a34653832980cc00ccb066d019e81a340d2f069d01a84477e237c02002100511d6847647ff81548081284be0415810e04804846112212177027668f9e43a50395c1bbe86f04378a37991a9406a606a7835580d6c06da0374035d80d54082a522181d61489008fe44652122813fe8489460b90af823b2249c118c04894ad3079c821884748200a11d94872889e03a528fa02c168c2a1cd70c8a0c5d04004475a11d9168e85a442a901025097c082b021c0900908c22403072b83e9847f08b5b45b98905011fc8927046301d61209c8d4f06bb037ec461890574244a2f3c091c05f14473a17b00d6c926c16e508eb44770119111b404500ea8a1300480c0f2644ad827ad08308cf346578cb78258856690a5c8fda47d08fe211d6a3db4341234190cac0caf066b011002ba823ca11fd0440119521911c5f1d5142600266d1b1686c643530353c1b2c0db706fd8415d179e0526118290a485a3a3119188e9db544ffa18a018fc0c1705ada188516e60e07498e22988475a2d1d188c89fe060f8110011fca3c011e52195819761d5a453b02b38159e0aca064523c387ff8331c19fc068a02ae2160908a0237a44c4056145dd862e82c81e9e8200a16911ffe054802a5016e01c760e7703d922068103e05b003dd217700aa404be1164018852c168e0742308352813fc0dcf079522bd908d21c400ea30400432d019700cc40678067d81a000d100d16034a01571108c8e563ab21f421e570401423b28df046cc8827044d822781d0e074a42ee0582d0c240c2711430311d1ffc2271056501585178c0bcb4f3b82dcc0e68a29827fb040142d22311d1294094b025301dc50bb8099b46c52362d1b1c8d4a035301aa41c1c0d960705818850c240c6e429310a4823b23ffc45c80f9e472b83e980f74232a49d9a377d0de086f14379235280d4c0d4f0354835e80d9406d2036d01bb01b360d76038401b4446722271043d02b28435e056142b0213c0178c1e77058f03c990b408a470258827d90b3004de42470489823b221bc2adc8927082ba1225179e052602ca01379124c894f02588227c13d63c9a08008b4742d228c0d10de04380ab721025124e0654432c232a80cb20cdb067b03478097c0b5b45b988c311a9e06f106f702dc90bd804c102e82305c0c2c09ff0f390d9706db837ec20ae8bcf0293026ed0be284e21515047645a3a3ff844e20aca02b0a1581178c0bcb45bd879dc163c0b7307932291c09620440113d08a3d0b40848a02cc012251ae68d4a0357036280d9406da0c1ea55a04cdc1005168e85a447ff03ffc0bb822c442a4015281c7607b243da02068103e05b005b388a1844e20aca02b0a158117968b7b022008a3d0b200582446d1ceb860b830a813fe3caa1a94373e168e8c46515d22eec177c062802b0a864408701f4e0f310b47462323ff8450a8624114302b280ac2856045e302f2d16f60b73114c01885182e22a80220228f8200223ad1ffe08ee02c80245c0b048418046f210250ca88caa03308336c19ec1db4119505a44703a38291a940d4f06ef837ec16e485ec0be304004475a3ffc11fc8592466722b7c0cac041825fb04402add04004623289c008128cab432b033380d3c1d5a43172222d138c16910dd88ddb46a50353c1bbe06c605b9213044cdc2b29131423ad168e8c4647ff010e01594056142b02898817968b7b031721061122e897e188c8561431c05608475a34f90cb2066827e908eb462323ff81ffe0a2f028c014640a340a36038d039bc1d7c0760079d03cec0f420f4643d203d281e9c87a803d4823bc11e60c4e0315019483f400e9e449f87f9d0ad220fb44e70273c09d004e9053b029bc1dfc87744515886401eae858802ee041391a9e06ce06db81c2010fc21df1104a86441e4e9f4e421c02a6844248ca7032d033ec0d000688034a0883c0ab88aca02c1215812b440adf08310cda033d034bcedac2d1d1ffc0680034902eb91594542643e8a205043d07d390d843ff808700a9a10fca329c0cb40cfb0340034580d24055a50340bae866d019e81a5e1db510c88f2790d3a2a6810f40ab650d7833ed1e4e8ca7066d019e8097c09ff44ff2305c08c206214383286851aac043106b9047485a3a2d280aa221910793a873c434e8a9a055b233ed194e0660033d0119013fc8b960a01040047ff03ffc43669f6446538222c19ec865a065f0335c0cf00cfb034001a200d2806960655086d01796065402ad22b1908128582456f82b790d4c2a69025419e83ec8087a0793a311d12fe052c0545213990a4c6a6613dc04ae083110064653a1978336033c8f44c2a290a5c415e08028e074705a35280d5206a406ef83638105484322ac30cbe066b819e019f6069610250ab68eac9f4a843f0858842e8217d0f0fa33ed19fe8ca70657840191a6e0438054d01879187ca13950a7a306c17f6765e08008d1a468f2329c0cb20cfb032c015711534102608008ffe09dca17501a348d1e46538196419f60680034a0196017960409421c02a680ab48aca0ac30ffe07ff82bf842468438054d0853d1a348ca7067d81a001a2c069402c901581158c8aca05e5a175055b43ffc2772212f109c82ad9428c8ca7034003458f4fc198019b4067a069781190097c210444ff01a691e4e8caa0eac87d843c5433ed19fe8ca706578198019b4067a0697834dc08c88412168e8ffe07ff82d280aa20ab6433f232a80d020d17069501648f06c1001168e90064204a329c0ca88658465f0335c0cf00696034c832a80cb2045803308336c19ec0698068f011902772210445a50257813d6078a43008756418748c1b1e4f0b4745ada12f813fc0f2743080756418748bfa0f151d62105c8276c3e5c887e0515a0ea865d232ed27a88caa032b02a680d020cdf055b213290aa249d6168e8fff0fcf0787d27720afe1067a10e015340448455b232e90aa20caa05ada32d8197e0cf203408345c1a54059205632179016f61e77022c841882002401908128ca7032a219700cf81fc20655011210a78878a4330833d808740441030c811900ee88efe428007564793c283c13b62098450d028580f148f27443f07e783c3e857e057f03cfd08d208be0473a1ad90d708d4a035481a901bbe0d8e09d987bc8200c8ca7032e011210874044103ba2756477f43d5d0b10201b02ee0821010fc1e6a44df081140ab48a9a08032329c0cb80cbe066b819e00d2c0448421d204a85a3a21f83f3c0441077f2811440c28ca70330019e83aba9006465d232ed08700a9a065501958156c8cb603408345c19ee206805ada1720171c046440490b4747ff816f00b740418456322b7c2c9410010cb80cbe066b819e00d2c0448421c010e80812865446550198419b60cf6034c08128156ca03745a3a1720171c046440690a9702a603cfd08b00bff403f040042a8880c5194e065c0224210e00812865446550198419b60cf6034c01190097c0c1e050303c9d40147d2a0cc00cda033d034bc3aba8464025f0307819768a06032b03c9d19ee808a140c0f27450fa13c4fa5410e84d5c1dd112bc1f42027c078a87ff81424142e0f2743c527fb54014865c465da329c0cac0d1a034504f703ff885520a0a0ab68224210e810f4044103ba23bf9148e052c0545250410db485da05ef03528934c33683aba9006465d232ed15340caa032b02ad90d020cdf02a8849d40990844112fd0b47443f07e7827b81ea74f0a0ab784ed87ef116160a2b023b27f45139e04e8077f21dd13fa093b342ec02ed80de2906c06a782d190b448d760fdca14b895347f3c3f6a11da0ba20ad602ec02ed820d81d620fe302add3f86787e15fc1f341e7f0649203905523f3d0cbe033c019f008b0053c461b89ee87aba28b80b107ede20e2859924bd047642ee0413920928d4f06ed82d193f58168a168c85a24819a12600b3241c6188e85dc0827241251a9e052e06ed837ec168c92500b4508da3f2106a61b570400468d23479194e0659032e0196093142f2c55fc1001198e0cfe0238a109055bc1084238c15a83e1e857e04ed87cd9139e04e80274829bc1dfc87744fbe214f80a84141a46bb2353c0de21b2702c08f57820022bfc0b020f3f47aba17700a2c1f4203c527d281e4e9f5a4201010e015341f6146550336c19ec067e034c076d50aa20ab645a3a1720171c27fe1ffe0cf203408345c1a541e7702c90ac68f4302d1d19ae0678067d81a583d148b4a02a607d390aa41e8c156d04004204a1951195476e20a58097f0615018851c0e8d4a06cf836a89f04291c09620c0b0eac818891c0e870446a501a981b3e0da6027809f78f982283cf97c1689168c8598059792cd8f92016041ffc0fff0aaaa329c3aba865e4657833e81a8e0c9a0a790400428501430143c0f2743c523d5d0bb81ba80a0127bdd1c0e8e0b432e235280d520ca7035203638194c1ef227d91e070f72a283c14de050a0286028781e4e878a47aba563c13b605dc0dd4050091c0e8e0b46a501aa40d480d8e0f7907bdd3d0c197208908441021d03bf93b341dd20802882b021c020a9089084c2065d2266d1954094f0258819d009a81dd213b604004f4403d5d37501e9d4201010e00a2c0a9a0f522329c0cc00cda033d034681a5e1ea70f65011c5198c86644655032bc3cb28cff0565055a85a3a3ff81ffe1ead02ad219f919fe9d624655032bc139e04e803408345c1a540664077f21dd10b2404724563222981796878a45a507564097c0f27460f09ff82a882329183c09ff422084be86551e59827484f703ac415721ffe0cfb0340034580ab485920565056085a3a756d194e0cbe03310335c0cf00cfb034b0555508e484e80274822d93d14854c02ae216f016ec13da17fe095e09ed1e130f39047286539d5b8623a1bb00df805a245a322f99191e0598259b05a446cd0377c16e485ec026084e685a3a3ff817968b7a05bd84f68f16a13c4f34c197119768ca7032b0346819fc787e08823bfa08008fff043f0791d0870082e0f2aa2b283cb28caa033f0787d1a348ca7034003458f2b43ffc0d020d1702c9056085a3a79110ab48b4a02e9019f919fe9d624655032bc14ec0d2e069b8180461f422d9200c8ca7197d040045a3a3ffc0870082e02ad233ed0cfc8cff4eb12329c19540caf053b034680d020d17069b82d6d27720592061f22de856341e29114c1d5b4653833ecf0f414b012fe0a0e44cda36a91a94362a08742f2e256241b2149612263c2e2d1e08008b47443f010250cb08659068f04ee4156e855c42a89175833121991194e0caf068d033fcf0642f2c5634769527720a9a055ba154880347671139c09cf0274013a414de0efe43ba277e1144e051603c523d5d3b3c9372273d1de5429f050691aec8d4f037884ecc2bda8b3e0d9382a5c1eae9da50ed804e781e4e878a44bf812c499642d1d152e1db30ee783c9d3ab2078a422a011c90cc48cc643322329c19540caf068d033c819fe09ee4ca022ff80aa22d6e3b86866243322329c195e0cda033d034bc19fe194042a901544edac100108e2847244638229c0812958d032a2650119540551066d833d80d300c1e025f09ff8ed2876c0273c765e08009da50238a11c9118e08a70204a56340cb09d860ab90d1e2773066243322329c195e0d1a067f84ee42ae4115017f627ba3ac4765608741352141e050a028603c9d3ab21e2a08008a970ca0215710aa4055102e88761408909d79421c02c2808128f57432c249809dcc2d1d0cb88cba4653832a81a341006465b02d6d087008a702de04188200211210870043a02208401908128774493583bf9194e0658432c8347827720f574aaaa283c0a14050c0793a1e290a58504219f68cfe46538195819760448421c021f880345788475c25fc0a58566a2b4e85520ad40650108e2920d19ff04014443820a90d4886aa46a5035581aae0d8a06f302198ab0c2a5c2a4684390a5e1bef8200a16911516054802a4815280e38073a073b81d881e760f5f03d801ee01034081f02d802d9c2b8e05163a4d044849e301971197693dc065381958194c489a39d607764274010e815ac088702242197119748cbb4653832a80cac0ca606858343c1a5c0cfe02ee073e918de1be0031121c111c1686a603548361c1b960d5b06c702198133e84b64278874001eb68b2615d70b47457f82a5c3334855c45bb06008623a73cd1a940dcf0707031b9165e7372110e0d5706c3036281c0e0866031122fccdba4177015ac1c400e29872990a3c0a7a05258291c1e2e850c0e6d2736d1a940dcf03090af687039c828475a11d9188e88870637238391c1e870a46a501a981aac0d5706c501bb01c0e06c0037401af010cc05a04310a1225163c0c170493872bc11fc8ccb43332329c1954065c067b06fbd139e0a6603c0a267912fe096e07952140908c22bde08720451048d219a919540cc6046f221e808c2126608ec8c47455d8719d39021c8a0545272411a9406ea03760381c0b40862145952323818dc92cd4707a12580d4c06e815ef04764623a35cc1c1c0489452f8c6e8623a1b691b6e8d4a06a7838381c140c6e430906218443871c91a941c6b0545236d91b6e8dba43530353c1aac0dff06ad01b181bbc71b6110e0d5706c501bb01bfc08660e1385a08623a373c1c1c109818dd0c474443818891c0e8e0a4705a35281a9e06a90362038381b6e0d5b06c7031b915148866052f0296c1316267a188e8c5e029302f3c37c01be64311216501c0e87044705235280d4c0d4f06c784e7533e49071429709a6823b2311d110e1bbb0deda23fc09141c260819a353c1ab406c603800382810cc06224310a191837c00c474637238391a9406ec05a322c9cdf8c23ad188e8887059b06f9837da06224310a2fcc182e06460637238391a940d5706c501b681b940dfe043302a290a500c2a07952142837e2857646058227c1e2e9bfe0df7a197119768ca7032b0332c198e08fe446308de8475a29ac133c899f44b70253c13e4867846538332c0cf408fe44630502860b212c44cfc112108704fda188e8e074705235281a9e0e0e06db907d85e786f800c44863e438221a9870bc2fcc180e0c06078ba68007adc11d922348c474443835cd1aee86bc46a501aa41aac0d570357036280d9406da037e01b240e140866054521924276c6de208ec9bbf0244a35cd21808d4a262d0476424c042b1233c493a08ec8a4b02930291c37548b3602cc012251ae68d4a06b3037281bfc0e07045f818890aec305a08ec90c02235040142d2214f814fe0542049d824f836c48a8b038e038ec0e740e7703b103cf81ebe07b003dc02068103e05b00a0d235cd1aee86bc46a501aa41aac0d570357036181b1406ca037e0381c0d92070a0ae38221c15ac086602ee0311d0c44862145f986dd135d0183d42f8a269909c2267a0eec84e8021d011210cb88cba465da267d194e0caa032b012d9194c0d0b0687833f81816199a1eb708eb42d22311915761b0e42c481628162c0b1702c601c801cfc0eca03d101eb81f0c0f8e0a0d235cd1aec8d7746a50353c0d520dbb037e0371c0de206e0055d03ed936548b0e059f02cdc16760adb07bb23eed1f748ad603ee22a5c0fec0fb747f381fc00fdc0fd703f483f381f9407d9454f217680b822f9e364e0eef456b1b208d91a2ebc2e28859c305105a445b921768d7dc2d1d0b4884e8021d011210cb88cba4653832a81a34068102b122f180bc80b5b45c582dc90bb46b9a2fe28569059f016700b3c05dc0c55067c135e81af70d7d06bf835f68719073703afcd114219c1c3e0e2735d31aef0b490e3f039f03b2cd74c11241c3c0e5e35d305a4471d039d80f3c0f5e0a0d235d91a9e06f105b922f38d72c6888d73c2f3cc6941104d6c45069188e8d73435e235281aac06fc070381c280be286224310a322c0c0431ba0802847642d22311d157608870d3722f3835608d8a46c5a1b191b1c8d4a03530353c0d520d6a06b9836f81b9e0e0e06af036581bf60e0b02f8a18890c428b8703010322c09bc8c6e4435821dd1cfe040a0555030a8d424100508ec9a9c03112381d0e088e0a46a501a981a9e0d8f06cb037ec0be29aa0443593178cf92269909c20966133705a445c3869e4d4c42f6863741005133e899b4427069fd1a940d6a06b9836f81b9e0aaa0d44a25fc1e0e0e6628350401423b26a111136089e15ef04764623a506908d8058e15ef040144438355c0d940866420c93178200a11d9110e086b040b0206c09bc899f46cb221990d4c1ab20802847642d222dc91bbe86f04378a1bc91bcc8d4a03530353c0d520d5606b3036280d9406d206dd837281bfc0e0706cd836fc0dd00d76036881aa80c4486214d24a21ac086c086e038b2272d0bdc26ee080284764623a68b90b1c0e7f031883c1d344e1a3907bba302c0aec88bf4259010684cfc10050adc0c164258830a8133e899b42780130013ec841a10550401423b250691136089e020702aa857bc100515760a9f441f820dc4cfc11d90b488c47451d838d80e7007aa0d0502dc91bbe86f046f3235280d4c0d5606c501b281b3606aa0b2c96478655010e40b200681158d0bce0cf921a980e08062245f9830280c080f1643d02143015fe0454023921989198c86644653832a8195e0ca606858343c19fe666a1abc0d96307b047645a3a311d33328a2f051d81c641c6c0e6e039c03afc0f3c0f4b03d50319c1dd484e8021d01121278c065c465d232ed194e0caa032b032980ce20d0b033a0343c19fc19b245b982d6d0aa2194003d0218100c448e074705a35280d5206a406cd0363808008401443f010251056082a4b23a100509801655138f04004238a11c90ab488c72b21040042d222dc92ef40ddf4378235280d4c06fc070381be80be2862245eda2fcc137c04d10ccd01e8118160f16451f0135109584fb232c010020800847642d22311d325a858e071f81cf81cfe0ecb03d083d780f8807c8063301de109d0043a022424f180cb88cba465da329c195406560653019c41a1606740687833f8326c995205b925de81bbe86f046a501a981b1406fc0703835ac1b7e06e8037d017c50c448bdb45f9826f809a2195c078da302c1eee8aff054b8650115b456b208028a3e026a2253c133e899b4427025fc1554046c15ef0b4745b982d6d0aa20c2a0ca003ddd0c0806224703a1c111a9406a606cf8359c1b4c0dcb0278193e857f82a5c2ad410050b488604057722bad0b88083e04fb88bf8310a381d1a940dbe06e78100515ec857c442b0aaa8200a11d90b4898fa0310a381d0e088e0b46a501a980d520d7306e78377c1c1c0e1706ad8363816e4987b4200a1691188c8c47444381c681c940729040b0206c1c5698d90433013a008740448432e232e9133e8ca706550253c170e04b4069d019d00c7c0e2e4637228f818fc4d120b488c474c7382dc92ef40ddf4378a35281a9e06fc0703835d80e1005f143112322c18dc8c06060398c28623a63451a940e0e0c6a018890e088e0a43530353c1c2e0dfb0c6b21798c6941005102c081b2f090c47431f18ab8623a18080c2431ba0b488c47437e0381c0c4485c00605018100c0405f14645831b90e148d56035e062e028348867070f8389c0e340e3a0715a38b931601c7a08920e1e072f039bc1cec0731439a239e909d0043a0286028f815fe5a8a2ec017c60b4885ae0c2c061e0080285a444438623c30348410040b0206c184e06214703a382d1a9406a906b50373c1ab60d8e043302679173e098602360afb823b21691188e8abb02c7018c4184e06214703a1c111c148d4a03530353c1b9e06f806fd817a00be28b9b15ed141a444d822782be4100508ec85a44623a2aec1474073803190309c0c428e074382238291c168d4a03530353c0d520d6a06d50373c0df00dfb06c7017a00be28b9b02e702bed1414099e4213046c823b2311d30141837451d838d80e700c270200a18851c0e87044705a35280d4c06a90352036681bd60d5e06cb03638307a85ee0b28820a92fea591e08028abb0443826ed09b8883a10ef0401423b2606910d6086e0613818851c0e870446a501a981c1c0e1a06cb0603c4ddc16911ae686ba435e235280d4c0d56037e0381c1c36070a0310a603c173417c6302e8d4a070396048200a11d91ae60dcf0a0d2226c113c0c270af90c4742f702f3c18dc86110c9504764623a16380e420c270310a381d1a9406b006cd0373c1bd617fc02208f0782d22221c0bd817f5022101399173e2bda0802898a0273210a42e84100508ec85a4456b02c282d9617b34437017702f9285ae0b8d25f7127b086ec4377235280d520d8f037f0576c4d3410050b4888870b8a25c8d081c06fc46fda35281a9e06b006c7836681c14044204d3218850bd80b9e09cd040142d222aec110e17054b6c25bf027b48bce09ec037e91bf6971443530353c102e0d5e06cb0382810ee04de45c386228200a11d92e8e886b024402058103605dc02d22221c2ee017944bce2353c1bf60be642e702e680c428e0b43548356c1b1c591a0b48888706ad01b181c14086604cf22e78310c1691110e178405f3a1bf11bf68d4a06a78377c1ab406c6070502dc910cc062245c3899f82d22221c2ef485c202e0018891c1686a906ad83638b1841691188e8abb05b92377d1a940def0703817a10c74188a0b488c474baa85d7c27b40be645f3a2dc9179e0ddf4378a35281a9e0e07038401885191631ba0b4886fc46fd235280d4c0ddf06cb02dc9136e85c213770c474b91a1bf11bf48dfb46a501a981a9e0e0e06cb038281376862145e7972482d225c210b5c0baf0b8d25ce927b08ddb43772353c0d520e0a037f16508200a311d157608870b8a2205c2e4686fc46fd237ed1a9406a606a7838381abc0d960705021dc0c44862144dda18e80c2231ba0b488c4745f322f9d17ae0b9a05e7818852c0631ba2e2a8c47455d818c4218e4f622e1e141a46b9a35280df80e072be50401423b2226c113c17090b038be68b0685a48b6d81770b82c286cb40c5b6116e616fc09ec0590c28348e1e0398a13a0b7ac16911bb686ee46a781aa41c1406fe2c8b0401423b22d1d2c86141a422482268113c0e5e0737839d81d0e0e8f0398a58b908741601022424f181cf48cbb45ada2bfc152e065602a8941b82ee05b612ce45a2e0802847642d222dc920d80ddf49ec035282c8606fc0a0d22268113c58ba08ec8c474517828ec0e320e36073701ce01d7e079e03190319c0bb805a44b2705a8417cc86fc46fd237ed2c020d4a03530353c0f408ddf06cb0382815fe0b7243112170018140b87078b213700a180eea4274010e8147c15720891040142d2259b51a9406a40358036681bbe0df305b922f6d2d1209c74992a212c133c86c646c72353c0d520dfb07059645855d8221cb4441300b3f44f69179c0dfa4353035781b2c08771377043a098524f189ee410010802882a4415859c81dd484e8021d011210cb88ca7065313ec89ed22f3812d60dfa493f84dc82d222aec1b1406ca06f781bf01c0e0be743112170016e485e84378237990d4c0d5606cd81be80d540bdb4200a5950138e933b4425899e826001005105493002ab70be645cd06218613818851c148d4f06fd82f990bd804411dff0866133d062242e00be782d22311d1ae686ba46bb257b41a9406a606a781bf01c0e06fa037882f9917ce8bdb45b921700191630fe10cc267e08821c5a0b488c4745f322f9d2c4806224310a17000c740c8b264105a44623a2aec1c0e87044705235280d4c0d4f06ef837cc1c1c0dcb06eb0376c16e495e002f3017000b820bdb45778323caf9c2e6c173406214703a35281b9e2bea1bf68d4f07050309c310c38391a94381e0b4886fc46fda35281a9e0ddf070502dc90c08188a17cc8be742e002e685b944d744fbc2ca859fc311d17cc86224310a322c9b8435cd1aec86bc46a50353c1aac06fc037881c2817cc95e017cf0448421c93f482d22311d17b405ec09870c6e82f60be68aaca13a40a740a6b053785734a83c23ad08700440047f216401156246a148e2a2a2a94150a0a8622b5810be0a972b8b0b0a0f750ffe2ab1040045a3a3ff816140f5703a4856a408e28662466321991194e0caa0657832981a160d0f067f8349c15b4055c42ad22e3c175c8b7602b8a229c0aa410262b4e8421080104402b0d0a4b02960a8a8259025fc4cdc2d1d188c8ffe02b021585163e0bbb05bd8bcb8523812c4151486da46dba35281a9e0ddf036304ecc4cdc20b8204c3d5d161c3cfe19f68cff4653832bc200c8664045384728200223ad2af20409442d8229c08e4866246632329c19540ccb0335155a8475a329919568ca7032b019a4199c556a197494bc4655019a8a6a4100111d68438021c9010863722f3c4ddc138054542679133e84c1026002dc912d420aa0b48899e44cfa130412cc2dca105484b2133f14d411fd0ad62aaf0b0a1f57155045850f5787ff03ffc0cf80d46064d12848a840541d0938154b454b950c8aa1a2c283b843ff819fc0d2605d7055c82a8055a85850f968aa0a2c287d34100111d68b474a93a1128112c044c03a301d2511be8b0e0331233190cc8873c4653832a8195e0d1a0687833fc0ae2855c42ad22dd8171e2d6e2a468438021c93f689c788fe820022d1d089093c6032e232e919768ca7065501958194c0cb6067f015710ab48b8f0a8502d6d0b7805520204a1061114e0b0a058307c0858507d682dd0561842f82c283ac44ef8475c179012be1352080285a444a50252c4cd41691188e8b6b02db017800bc205e20635818d80e480e4b074301d100ed40f4a07b383e1c16bc05b203180418d20d806fc46fd237ed0dfc8d4a03530353c0d5206a406b9836681b2c0dd606b781b702834145e42bf051f029a2885f28f1043902c80114848d45248295c8a7a0a33852b016160eab424e02c181ef694c1423b22aec11fe0498059505a1823b21225091414bc02b504488200223ad0cb88cbb465381958194c0ccb0663823f908e2847242310229c204c2a2929508b0b0755a287816143e9e294c51e2256e332e08ec849c058303ded293604894245014901e3e84540a280472823b22aec11fe0b2a02d0a24bc139604411e17045208e509cf027403c2d0ef4948c058314848200a29e8137684dc441d020a90980087a13950476455d82a2913968a4b0244a2ca8125e1686141e0a7b0a2c851dc16163aae09381474028887998475a11d928c8048942450514008e284724463023f9160c0f7b445393f08437810e813761dea08ec8abb047f816600b428b0616550b4642d12512114fc14584515941d8a2b028ac755c12700b3004764244a1228092250fa11d6866246538332c11fc887a043f8272c785c11d9284214340755a12700b300489424501244092409bb03bd213a00874056a0475a11210cb88ca7066593f48200a11d915761429447f824b8165488e7423a21178086220aa080284764244a247c11d488e74213103e822109ca823b2215c10be11131d57085f1d57046911cf0cfe0ab5140608ed0e97449f924b87ff82ad9156e8a970b0513f3168f046208e3060416e504764523850091c0e8e0a46a50353c1ae60db70545224ec9edc353c6dbc2dc90bd8139a188e86214311230980c284ff20c449355269508eb4655a1958199c4fd217b4192a11d693f0022008fe85ada12c012ee132208008cce432b032ac10fc102611d6887e022010278200223ad0d1c8d1e432b01964199c0658260509df141505e002f1026e83bd447585a3c24f8244c2f380bb42f9e08ec8c47458d02c6c59fc10010cb88cbb4978a329c0cac054c06530337c19fc0ab64204a2128264c2a5c2ae423ad1a34868e4653819580cb80cce0224224d8126e23fa1a9e413a175e05da16e50b4742e9017505adc2f3c63744d60475c4ba882741691176c05d816e50b474623230f90c3c85fc05fb02d6d0c1818ba265a311a19541a6a08720a3f02c80115848d422b8083088fe492c865a824e1319823b24b6c623c4ad8331432a866343528990c11d914fe0542049d824f813ee8489482f06d289080cba892c0ccb8653865c8200223ad15ac0a97057f811c90cc48cc64663a1991194e0caa032b032bc1a1e0cbb067f815c515cc844842ad211300b200438021d021180eb2401a215a331a269841fe08ec8c474543824ec127c0be74244a18e8964411d9188e8a37051d03c590f5887a045150302c13ee862246d321a983824289814541e260d4c372e0cdc8ca7066592e982d2238390e108d4a06a78381c0de2062246050b7288408b4789750c6e86038c6e852d0119824cc3ff80ca406511f5704d645e5062e8623a2aec0c7817a208ec8abb04438124443bc221c0d620d9b264508eb432e232e9194e0caa0665819c40ce808fe4268814844d5c325c95cc11d90a84093b049f044410912905e1b150887029f024ec0884271e1ae6122618dc8b7243842353c378c3528179e0e0e18dd0580022a047284b304de8623a1bb00df80b46431e0be789100448821c010e497bc17985b941990238c14b0505c13b8280410e808908cbb432b0337c099484a9025412f18204a21ec47f41005106c0419136f0cab08130454023922b99198c8caa1a1f04004475a21fc087c4042183430ea17ee30ea168e865c494f02d6d194e346a1a94383a194e198a1a9e1c2210fe23fa1436263e0de22dca080084014475a11d91054848944158122880841798637421fc95ac16505a341ae81c1e40720d4c376a08ec8abb0244a35cd1a9406ea037602ca85a34376c09128b27168d04764623a2c9c164c0489463721af11aac1c2a08ec8c47448f812251ae686bc46a5035581acc070a023022c9863741930317411784154329c34cc329c33d419b924b24a920b2831ba0cac4992188e86ec4377235280d520e0e037f031b90bcc2f9e105488b70913101b20af1089168f08eb447f224dc94743298204c353c6fdc1480317410010cb88cbb465381958194c0cdf0204a25dc264c10010870082f02242158119748caa0d0308eb43372337d194e06560665832ec92bc3ffc1f2e893f1d5508eb4623214600a3214f21a9436aa0d4c365a11d68b474623216280b180f8605ada2dec16fc2afe08008b474623210e012ae082f05ada2eec177c15861a94377e13ae09da0ee505a446cd0377c09cc84c416e50cbb0891043808130409421c0448832c8d1e82a60ab6823b235d824aa12261954066a12350ca719970ca719f70448421c88fe823b236dc1bb60a8a42490b468838a323c5f344689215c2f9e09b0134a080285a447ff03ffc0828094a04a581298129c0e26038a01cb81cbe076003b081d981d9c0768476b03b5c1db48ede076f81030103c05b102da04830244848b61a9e376e13b612254623a48591a940e0e21190bda09c90cdf20ff12140b450c47462f0276c2428487e212e331e168c8594023b248500b4491ad0244a35cd1a940d5706c5120f86eda353c1ab406c6241f0caa0ce908870433099a865786648623a2aec110e0ad608c2a317818de11e44245029380b280b4646ed2376d0d4c0d4f06af035ec1b2c06c6085b01d69087804e8021d0249911740764454b8276c8f64329c0cf027ca11d6911042e8826690bb8085703b8a2bf8892411d9188e91d404ed847640b448b4648d6818f00912905f17cf0ddb46a781b1888842e9c17562d6e08ec85d108cba47311a940d730244a276c8d6c3119188e8d66035b01b480dd80b46463d831d8164c09f703b223ae908c00a9704752215c0bb80771450d02bf817f6055c467da33fd194e0caf069d034dc0c5c8c97187d0476449781260233c11a24354836781bee06fe04e382f6c2f94311d0db806ee08580a8a8623a31e80c780a8a45a3236e91aac377a08ec85a24376235281ae60daa06df0373c0e02048948c52125814b44622119c050402ee030b815542bee08ec911942e88451122ec0b2f02d121bb11a940d7306bf8122514be08ce043d049984ed917482a60b5b823b22aec228a86ec46ed21bb91bbc8d4a035301aa41aac0dbe06e30373c1abc0d7b06cb036980dbc0dcb037c037fc0dfc0dba054f82cbc22a810964248812380bb80aaa214704764623a2aec09240524048f0292c0bd005f242ee0322c0c120aaa02bc02b6c57b42cbc2d1423ad08ec8c474637238390e148d4a06ab01ad80d9406ec035e01689168c911b424502c9c123e0491024901d9111d48a97042b8276c0bb809b703b8a1d6915fc04e8021d0157119f68cfe46538195819960cbb047f224d8224411d90b301226188e910f0637238391a940d8a222104744475224b880b4276c4cdc43d9220686ee46ef21aa41aac06fe06dd0276c188e8be6486610dd823b2311d0b448b4643248323c092410f8054522f99215c1b7213ae04411d6f04764877816890b3210e84244a2768860411d90dd88d4a06b98122514be09db21b904764623a2aec0b320c8f0244a35cd1a940def037e017a02f8419205454311d110e06ec4377235280d5206b006bf838380dfc0c6e45f32166417b4088604670499823b22aec09240a4b05a3237690ddc86a6035481be00dfc05e817cf0c4746b9a1af11a940d56037601bf00e1405a248140be684ed10a48623a31ec18f40b4648040be7863d8b4682cc0afb835486fe86550cf2823b2311d0b320498063722a291c1c8d4a0db50bcf09b90c47455d8221c13ec09264304810f10af009da056d82a29191c2bda0cac32ee188e8abb0545226dc0c9005e80be506a90d710ddb0b45048942ca02cbc637412251a9e35da0cb88cbb465381958194c0d1a066f841fd174c0baa16b704ca483c84c986372192454542a2920e627da08008b474255025580812897716b70a0709e10c8618750c4746db81c2015148c7b18dd05a4437621bb91a9406a906ef81bf820c62dca12ac2d6e0b488c4742f0017842f941bf11a9435ce1ae68d4a0dd904764623a28dc0a382a2a08ec8c4746bb036dc0e10048946372292c14bc2a2a08028d4e20850400425003b18204c411920668d4f1a9d040144ed840cd1a9e0d6f0363040f508620432105504014475211d12018899e420f010a8415410011d2c0750081304764623a35d81bb60dfb0384012250b448b4645f321650191e31ba11fc84004665a3339194e06560337032ac099484c942508409863721650244c10011ffe0ecf03d88409848f84898200223ad1d2c0e9e03a8023f908128cce432b0cab8515899f832902f99168c86fe435486ee8200223ad194c0ccb0204a3ce80f5c23fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21763 25858 == neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21763 25858 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 1 (by decide))⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩, ⟨(sz.scIncC 15 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩⟩, ⟨(sz.scCapC 21 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107)) (b7 : f 7 = true) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [15, 17, 65, 73, 77, 79, 86, 169, 193, 200, 206, 215] := by
    by_contra hno
    have : (neg 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 43 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 15/2=7 by decide, show 15%2=1 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b7 : CertH5.Sinz.extAssign p w 7 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b7 b8 b32 b36 b38 b39 b43 b84 b96 b100 b103 b107
