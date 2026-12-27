import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 81605370723245044522893318)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 31337759285257) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 101715094462601) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))) (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 59927477723173)))))) (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 131403384971431)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161687) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 137221566992417901034094726) (leaf 1646665))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595131529))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1663051) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710733) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 61029271330891))) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 114912858267791))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510599237781) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 144476007398866557538582734)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 1974385))) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867061)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 2023543) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66527500640313))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067180253) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4276537))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4211019) (leaf 4243787))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4456839)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4522391) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4440509) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4424133) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 1925235) (.fork (leaf 38119047188) (leaf 38253281302)))) (.fork (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 5210681))))) (.fork (.fork (.fork (leaf 43491762747) (.fork (leaf 5390985) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 45639508545) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 47116083781) (leaf 5833407))) (.fork (leaf 5915337) (.fork (leaf 49263829579) (leaf 6021709))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x142412dc0b5e30f69879914d60e96076783c6c1e3c0f9603e801f50192f7d32c3cc8a6b074b03b3c1e360f9603e84514b0f0a3cb81e6e050904b760198200a1241c28284120413811241134089b0227024fc1cf60741074b81d381d56075a075b020780938050904b702d78b648886b30e281d41bbfe9558c2850aff30a1839f90aa0ddad064b829a8172c619c44dd86a642778cbec28181823519de867a433e252380ea48ea7452b019e019ec0cfa0745385111d1e8d9b06d581b18207085410318b0d441c9e861903a321b700a140e0609f10e875c3e985280ea4e14b02dc01541177c8bbf6ed688dcc9af0616c664d03a29142e53520274b860c0be485fc04d7872150e8c8bea98ed0bbf4657376b41c9e87284394a1b701b760dbe0733837d81c1c07380863832ad19548c7b0303019a58b060ce70675014104dd41541177e8c5b2ed691dec935244e5074532748142e535203a3213a539a809af02f92393d0e508729436e036ec1b7c0e06072f0399c0dd2073804858431c091c8cab455d031ee95f53298f83c1644c2880ea742ea1221086802eeabb5b4dee090d8492bf497eb6c2728e9b078f81f281f6e0fbe028482d7aa3942ef90cacddad309522f2c0bcc0632065d01d600a12096e05af16c9110d60c97b83d60f8028482d7812dc608e3091e11685c5de4f820022ef9bb5a081604bb812f012f4097b073f83ae80ebc0f1a0795ddd8ad92221acc21a8c97074d01da80f9207da2f3d877e864b983f4c21061016fa9db24aed681d640e7c8e9f6d923476810fc3a1ac1fe8fa7bf1d602043bb609e8234839e80ed00ee62f3d875c8243183bd1cf4075e076b83b981dde050904b7608a82a822efd195c8c970535182f518d60636033301d640eec0f3607d381f781fbe050902a8225b816bc5b2469c7a21ac170e3a763060a26ec27789a992fcab818119de867a433e214a014ac0678067b033e80f90913946cd836ac0d8c435107b9a1530e6341e99bf5a8c2a291fb8728284982e11e56096e05af5f90b04e982c4c154896e05af16c9110d77d4ec12a896e05af16c910880086b2fd80fab85af0247dc13c892f04b716c9110d65fb02fd203a7d1d0ce090965b096ec12f0b97075503ed80a12096e05af16a5510d77e3abb5a0e9a03b501f240fb5823e170f7e36a90e1e860b5d7802c10e606043f882d78b52a886bbf2304014248215411134089b02270227816bc50302a4416a551d4e87524d4c84ef116be0cef433d219f1291c0678067b033e81d148d9b06d581b180c60863161a88311c0c32074642850ad1d4a908adf02a3179d02cd41541177e86564657376b4192e602205af140c0a91060206a3916a55172c086b2e0826a6427788c6b031b031b81dde05ec07ed21fa5976e4f440677a33c90cf4867c5d3b01ec10cf00cf3067b033e81b360d5706d581b180c60c351062383dcd0a14387c15a3a16e08a54c60a0657895211b6e854625f7a1b70174e0bab06eb82a5d146caaf60aa08a6a2ed682d78a8e45a956f3d821ac1e15704208028bbf4415812e8097c097e04bf81d000e840ebb075f01e380f200f2f03ce0206c17ac5fff03c33170d22d286c6467d019f016bc13bcb64909bb2fd8a2bfc8e9e05506ff883c3d142e5dad05af16c91a56c886b05c3dfd382a822d78b648d2b6443582e1cbfa885602ff303bc9171f79c2090c5dad064b830a809d08dfe46df8376c123c88df2ab6a7844afba04a8078b23c9d9a724c9a8a2d5dad0273237e91bf686fe46ff237fd0db80dbb06df036fc0dc20dde0713039b81b9c0e07070f0397c0e220ddb0735838b817145e7b06150431c1de49c6f4655a7ebc123c848e6ed69181293f52cc43c9576b415fe51daa18b5f9e2fd392cc40ea00fca07e3547487cd37e610b5d2cca0a105fa16fcf8e9fafce23b690b5d51d60fac85aea8e55f9962c283e6afcad7e551f3485ae25b0df4c85af117140ea00fca064bdf8e873f83c6a8ecd76b6fbec1241bb5a09bb2fbe211a412760e7a03af01da01dae0ee6064b82d78bcf65f5042831707ad4ad7dc914d60e96076783c6c1f2c07d0064b82d78bcf77d32bb5a0c9728ed17d810c100b5e2fb423cac0fb45b040fc55dad028496c91bb865e502fac23a7d0b89773abb5a050905af16c91bea65dc32f2817d5cbcbb707abb5a0eaa074fae472f0041d501e5607dab66b04906ed681278b6e61d82092085504657214e00a72053a053b01d300ed20f9707d5033281df68a6a2f28a2e1cbe248608028497c4c0f40c00942e201541bb5a0f9a481c24ef11c9e87284677a19e90cf8948e036e036ec0cf00cf6067d01ea91c0c0e0e06838366c1b5606c60318a18c186a20619062383d990a1404f842822227c116e233a1854fe820aa0ddad2f66a16440a12534442e203e69bd2e5ed203d5352200f408a17241717be48a3ec4e523bd87c1cbb5a49d207b3331a10ae57baabb5a4ca6295eb0cc598d0857202b502c28ac9c0f866b2783ddd149e5ee907b3362c0f68c13e8151c4c0e2f7102ab914f6431b98c10bbe6ed68187017ce431b0e42a2ee90bf84cb845d38658d0cf04c744453835bc163416529a725ecf2a4407a084dd9326a4d4c1f39bd900f9a4284817129a242bfcbd7c07a0444701424bb5a5ec0260f5861aed6921d2c30c247d0aa0ddad04dd81420bd2e5e964248940c0b52a8f9e49de26a64a6248cef4679219e90cf8948e0715219e019e60cf6067d01ea91b760d0706cd834181b5606c60703818c586a2061907b330e9d0a14089f09f1086bb52b05506ed6940c0b52a8f9e49de26a64a6248cef433d2523897d68714433c033d80f5488b7036e01a001a0e0d9b068d81c180c60c42d062384c087b341218bce085082f3aa3c781f2d798abce714527fb81c66158e079005c5de23aed697984bcca8ac703a703b5c0f200f9607db01f78bcaa1e86bca88f1e05c5de5185c5d344af0022e38bbee0f96bca35dad056381d381dae079007cb03ed80fbc5484bc470b8b2f27a142695b414269a2439fe8ecc1001bc7884080224839e81d360eaa03ac83a7d0a125dad2f2003a19bc084bbda3b509bb2ed68325cbc0947f60800891f6f0ea26ec0a1054722f119789111ac046c075ba29688c288689468b219e019ec0d7b06c381b300da806c106cf045a62c7c325e9a8576b40e9c076a076b83ed80fbd489abb5a5e15456381d381dae0fb603ef147943d0c1424a8e45e026f06239ec1d0ec74f064b978129c5c1541bb5a5e03695c211a40ee40776029a4b058435db24875fd25283a803b6a92d42bfcbbac05c42efa977dcbbae0ef343d083c2e92cc12e80f212cb60a105ded425d01d001d76078e03c810c08779576b4bbcc8ac703a703b5c1f6c07dea3b9040045df376b4a4648977025e025e812f60e7f03a083ae80ebc0f1a078f81e5ad4b426eeee943cac0fb434902d808782aee197739171c0e7ebb750bbe6ed6976f9158e0bce074d01d380ed40ed707db01f7aa43c1d280ed007ca07cf814263b441001bb76880f965b51d9965b05506ed682e380e7c0f0a077f01de00efc0efa03ae03c180a68050996c10bbf4657217b817bc0bdf030b030b8185e06180667819a01d5c0eaf03ba03ba80f3007d107dd03f6c0fe405e805eb8331c16bc050904b712cc01f8e8c97228a015411e0e8a6a05cb1696d10d65d8649de26a66e1043d2918545c9e5bf621644994c5d5646c3a1b111b1486c6433c033cc19ec0cfa0683835fc1a0c06a006db0346c1a6e0dab033e17389123e855045df219590c5c0c3b030e030d81ebc89d6065f27215142e0bfe05fd90a180f70987907c72152019cc8baf25f9849985df3750d1afe86c04361219e019e60cf706b501ae01a160d9f058f173911876061c061b02f3d17fd73ceba308cef4679219e90cf00cf3067b035681ade0d9b0350036d81a360d37035b036ac163c5ce4448fa1541177c86564317030ec0c380c3607af22758197c8bcf450b82ff8abb0428607bfa1ee130f20f8e42a40293c66be8aae45d7ad63820021541177cdcef461d81870186c0f5e45e7a285c17fc55d807bfb73f51a0e8684433c033cc1ad44b77434801ac40d700b1e0453829e830e8453e0800dcf3433c033f81a3e0bba4cb1b1add114e0a7a983b091f434112ddd64e92fd2b9c48d07434221a190cf00cf3067d035a80d7006d0058f0ded093307216177cdcb1062faded0390a8beb02fa02fa8b98e867806870351c1ade1de3243b1326893f00f5e43dc263cc30f255d807c723dfd149e0a2a453dc9dd848fa19590d1806b206b5035dc1af606cc22f482c780b624c9a24fc01ee131e606284c3c819c019bc0f8e65f192ca45bf41001123e8d9b4367219e019e6068c0349035a80d700b1e20ae8205d1096042604672229c0932d57786895c202e49972451b0e8d8a433c033d81b360dab0318370a8318d0d3c868110120800891f42a8371750cf0068c0349035a80da806da2e31a533897aa44dc64d482c780d9c8d9f47af233cc19ee0a17035c03578abb00f7f64e901ee130f20f8e4527971a482ba08174425823f8119cc5cb4453955dc24cc195986aa061c065f23228175472fe88088fcf42ce123582b52c8d7b8850d0706870349c1a8e0d9b0368818c10c62dc2a46d5236ad1b5c8cf3067b033e80d4c06a206c503478b882440447e7a1670189e48d60ad4a63cc2eac5f2a123e855045df230ec0c380c3607af31ac818ec118c111902f3d142e07b861b481804abb0187907bfa3e3990a48a7a259498e4832b370890d888cf30e8892ed50c382580197d43550afac404a289113965dad6e74b820846903b91705cb6d8887fb725055044dd821f808800eb7476d229aa862c12410aa0db9f44dd821f8088013bc4677a33c90cf4867c433c033cc19ec0cfa0683835681b360d0606d581b18b7ec849e03ae2cc1414d4c60a0cacdbf0465d81fc00fc89e58a15504904657245a40c608631430c96f4117360b9f07cf83f191e0cb3052a44140c022f00fce47eb21eb916be0adf02cc21c650e348e36436e036ec1b7c0db70727838a81b8cad9ab79887cc4e802293a862c1541660a5488281810d4422f05bad6862a29380abc0ab70298029a80ef4877c55a3a95210c340a8f159d30e9d0982089f04f9a38191c0e86dc06dd8393c1c5410389f7d0550477fa1f810f588a6a166aa29580a500f7b47c52190011de3f4d425c45d0adb6221fedc5c1005177e8ace0567815a00ad20ed603b601f280fb80fbeaaa5091f6dc5a11a4092c077207759698c75bc12410aa0b8c34677a19e90cf88678067b033e81b360dab036316dc9093c0768077701d8142e44731429a10d4422f00b870c7990d4ce57d6c150fe03a0f47a5a1e113cb144bab6cc5b62477703ef80fc8d1da1e970469076b03b69a3b43afe08028bbf6dac22b38159e056802b481db00f9407dcaaa5049042a836d09093c0768076da1d8170fc05342da581d71172c2373395f091f628304edd19de867a433c033d81afe0d1b82ad5b4047cfda8982a836ced0a684ec307e3558a82a821e90a4a48f466862a29a8e02c247d0ee20ee607db83f6c1fbe092704950416d1afe8678067781a30718613bc081db3b0c7a3c247d0aa0daff45cb81d501d560771077303cac1e5c07d003ed03edc1fb60fde07ef8249c1254105b46bfa19e00d180d8720b403d1d192e05342d8181e09b60a5aa82077217202e24731ad80285c8171d1cc6b5b440ee0800891f6d67a203c081004490497839e80e800e96074d83aa81d5c075803ac820188bd08d074342234290d0c86780679833d819f40d87034a01a600d6806d02d6c83a7d0aa08c972d6c03a190a6847559d87217220a9136a08b4841304fa08e9f45270296814ac05289e0d0bbe432b36a9d179605e60319032ec0eb40eeb077703cdc0fa80fbe03f801fc8741e86082d5a230780fc8dab8424302e5aaa141e118a0c0a5a05c5b8bb87a5a1541192e05342d5501e11b55607e463aa4ec385c7430282430172aaa14223a761c1001177cda95440b012e812ee04bc04bd025ec0e820eba03af03c681e360f1f03cb01e601e6d526ab4fa8a6b074b83b380ed0078e03e481f281f3e07d107d396a2096d63cfe82a6416843e62361d0cf00d5a0e802293814b40528052b4f0982002247db4b6840a0234839ec1d760ecf076b01dc80ee80776040381248b4c00eb76d31a26ec0aa08c97053516991170e0b9629190edaab9e547682a823afd14cf562a0aa084862d2e1562c75fd4371b054247d0aa0d7372ba716779149c055e055f01560156e59ee2d23b1d3c0f0cc16846c5233d814d40d1b21500ef2aa3916909170e4b2d20b4b30582a8214d00aa08a6a0533014c0b46c891f478521e998a0c2b3c866b55f82d1781d801de6b87903d002e2e91341001123ec15320b4352208014d030060b04e341b0e86c446c52362d0d8c91e00304019e019e60cf6067b833e81a0e0d2e06a3835681b360d9a068d835180cf808cf423421265116e089f022802518094804a21c4e8205d17748aae477d83c180eb8077a477ba1e050f008eff4425022e8174e0baa1ac4b144c0c5004c1062fa186413e68e06436e01ba22c84100509208826041382268113c093e049f83abc1d6c59e123a796724743c2e1cb2d84b781cfd04014248365a5104c0827044d02278127c093f075783ad8103c0c972b8a16655b3920e876cc42247d111c578d1cfd0400448fb054c82d0d4882005340c0182c4fc243a82361d0d888d8a436321d490c100ea7433c033cc19ec0cfa056f82d7c1a0e0d7f06cd836681a36067c0467a11a109328b8b0228039f9102e8bba445d02ea80c500c5f430c816690e32871a471ba1b701b7606e10727839b80e68b8a6b31c0e8760a9952208014d0302b80075084dd91450b314d54589b3478e2cc3955143a84247d15fe4d782cbe81d49615a5752665315238aedccffa0aa08bbf42c88c6d015be0ea7630432d89b0ea0e8a450b94d4809d28c0e02f921ca13feb14b2170e4b2d05cb0750acb0a2e1ca56c5472064b94d10965a05c8a4b50bbf4657363cd0be005f10635818d818dc0ccb0333033381dde05ec06631640c0f4cd94f6ca73477aca5218208a28575225b154cb8200a12410aa08c5b05db019511cce87344735a1cd90db80dbb06df81b841b6e0e2f038e01c901c9c07300391037f80e2c06ee2aa283f29b22c8591185695d49994c0b1f07ed352380f608a170274a7185321684fa057d0136008620866062d01f21170c0b5742ed32d5412be048e1e1507e9448fa154115be058c63042a0f9976ed90742b00285c273e07b0478528f9a1504100509d484e94423b84d848fb054c82d0d4882005340c01f948d8a43f4a182068c60fda467b1221c1a3642a01e150400448fa12410aa08cae6c1ea12800a700539029d029d80ed20f1e07cb81f48b168c15320b4352208014d030060b13f091f348d874362236290d8c91e003e723e7915be06780679833d819f407aa4683835fc1b360d9a068d819f0119e8468424ca227c08a00bba440ba2ea811740b8b07b3218a01df6850a062fa186409f08e064703b605c38241e81192e53376aa2d8ae86fd34b08d5d43e69185458aa44473f7a9fbd2247d0aa084862c462c2b4aea4d2bd6653152380f548a172417131a10ad4588f02342227c114e1c72424ca13200d188d1b47bba19e019ed5d9e123e8d0765fd86848200a1541177e87ce456f96111b0c2859c2c35961d40f54c15a0de4920b83806c6084219123f091c4993342b103038920413a6123ea3e618c601265114c053e02342341d0cf005d48f4d0550450b828580f548f6658c6022fc189e358a5726986282a823e7966ba8b5f038a238a90e2c8e2e436e036ec1b7e06e10727837c81cd60dff298f1612009d2856002b09178119548cab463f4b2882a822efd8650856260e3055058d992d880f548f9e450b82d7e5dfc247d09208cae6c07a2e6c173e0ee7079781f700fdc581060a9905a1a910503007e32361d1b1491e007e723f590cf00cf603d722b7c16be560706838346c08d08499444f8da680b328f06438ca1c691c6c86dc06dd836f81b6e0e4f07150371974fc325eb04c1005177ed7b74415812f812fc097f026003af80f32081b05eb14ad90aa08c5b2be381e19afc28591185694fbcaea4cca62a47018201e1e8a1704e7237e91bf68dfe436e036ec1b7e0e6e06e70381c1cbe0e6b0863832ad18f606220942a27b9150e22da1e4e8b8b0779355b90aa08c2a044702b7caada84e844b7837e91bfc8dff4e3221b701b7e06e106ef038981bb60e2e230201239636848e6162d091f60a9905a1a910079246c5247801e4e8cf60787a2b7c1a3655a3024cada64a0863bcaa8e40c972bd1226ec82a641686a44100299f8491e003040d018171657a72ae6ad9da862cfc6d1dbc87625fbda295a821c10050920d78e446d0236c08dc08de077502068103e093603b035834af1e8486048d2246d659eb482673345140eb94514af15389d024cada3c34655e10ab140ef36aa29573559ad42ee177e8cae430b017a0198e0f4a4783b5decaa8b525e0aa08aff061515d41615a57526653152381ebc8a172aec03dfd123ed760024ca1a311a368678067b0341c1a1c0d2706a3835fc1b5e06a2243b48828453829e808d0b7f14683a1a1108e406780679835a80d6206b8058f12660c72d2f548ef7181697004b6288090ac703a703b5c0f200f9607db03ee80fbc5487291321e85170e573a02e203ead192e0b8b03bf22bfc3f57427e0aa08a6a05c5877e848fa12a009225720456381d381dae079007cb03ed81f7407de2a43948990f428b872b178325caad28a5a0294029589df4a8c2080284906b6fa2098104e093e049f83abc1d6c0c972b8a159deb88c2e1c965a05c80ea1556942a915c1daa8a07506b85159d0743c22381cfc8b8bac27554503a835bf41d0ed0302a44100291d4e87524304537b84dd830a88f1c4d782b742c2b47f9a8550665315250a91c0e8a59ff2285c149e0bab0274a1d2509ac0746422f55e083a922b7c63680b164753afe0115dc0d07433c4cb285dfa32b9ad0885f002f8831ac0c6c0c6f066581998199c0eef2b68958beb6742e1c965a05c81f9504016b5981e99a060415320b43522080148fda47e52361d23c007e943040d18c16be067803400341c70e484684733a39ad115c86dc06df820ba2ec426ec192e049042a8355a5ad28569907e5230a870e48e67439a21cd90db80dbb0370837781c2e06ee0250b5a681e148a5703e0a1509fbf4e9d8e5852cb5690453ef05c70fe1ea65cd1dd0c100c2a18d9914501f9487b0478534fbc110c088a0e692e9d80fd2bf7d6b160db78248232b9ab7e54722b1e214e40a74076903e90325ca6888b872b3b2293aac4d59a40f40c1686a440361d1b1491e0033c033d80d000d07068d917e8cbac26ecaa8a0f9a461501541aad28b8b077da2238ac8eb0ad1fe6b3298a57ad48e03d52285c905c43316634215c81614564e07c32293c1eee88ef97894a9b0274a37e938fe86dc03240386c52541541175656421fc38c6ceb1f42ee90aa0938723cb81ea99732cd76ac608b87209f2325c0cf00d8720b414d39965a525a45cb1584e92b558b9149d56aaab548552ac574bc57665040142482325cac1688da046d811b811bc049e077502068103e09362b0c01d8182d08a5a052b04781f8dc26ecac1a561203ae2fdec8972d77a090c091b448d2ce656904fd621baec14f46e756046b0391450aa8c3c1a82d08a5a08f0453385dfa32b9aba28c2e030c157e81e94c1532a440d032005426ecabee45141e0f055045d5957781ebc8a172aec03dfd149e0f8e6aa29525d111c0aff06151565530f2059118568ff350f70cb33022f152506b14ae4d98bf318c18d9a1820690437ec6651548e82a8215040c8008ef0264014697fba4046ab904b6022c6955141e8c8eff6005218208670e47215fe55c344dd90029ab8142d2965650c5566b50b5830436088200a1541177e882b025f025f809800ebe078f03cbc0f3252b645c3956b1a91053ef03c321e490a6956921e4ed5a9064bd5898527155b915be55a303c3355b5fb44154114b40528052b03bc97daa878c478b223bc097005d110e5019008b2c1466177e8cae430b017a0198e0fc762022fe1da060060867e705342595cb60aabda2e1c0b9438af077d83bf81e0c077803c203c281cfc075c077903c1e913555cd0f300fba03f9554a8547815241f1cc60f0f715569425d01e401e6e5564a56d55450f2504904615022383f6e13a2aac08f1b07cb01f50a688a2cc2a4f02ab91717543608028bbf6aa722b1c159c0acf02b4015a41d3c076c078f81f701f7c0fbf0207010440bd40bdaa8bf553d43cb03ed80fe0550e116615278aa1a2abaaa88b48286730fc659cdd24d8f2c01e113f4a391c4942433885df219594598549e055735471179605e60633818d00bc20bc7032c032d817560bba46bfa1b090cf00cf7067781a300d640d7b03660342c119ea2e31999822f808b834d1057b0b7e82a834764aa1e874e076b81f78a44c85c405c583ead0efc8a6a0fd5cf54aa86a2e2dc57c1959a9f08caf066b829ec14fc5505515c0d0b848fa233d45c654b242560d2081774cbef0361233dc1b3e37b424148c5f82002247d0cacd4a30467a11a145c604ac022f0117032e8197552e8a2ee997de0678067b01b01270e0cef0346034ac0d420d4b06c381b501a940d4f067990d7c102e8cbe434081aa4106e54d365bbd4be85df219598d3686304318a178019bc05f687470550475b03bbc1e1487e947ed21e9914d4538f42e203f29672e0c2a910f040045df219596422081760b402f3d106e0be702fa0317d19bd2142123e86564467a11a109580bba436021b0919e60cf703548367c0c628cd7027885408683a342d0cf00cf709e09972848fa255c12b41f316b15040605e302f2a8e2c15411e8c8534a8e9061c1bda08b8d390a8d0764fe068485df24780187604541bda066e657bc26ee818d521016bc096ea44d055045c3951e80efc8b8f05c703ead0a681f800fe051da864b817101f56888ea3b50eda42e2523287e392d807a341005177e8ac7056702b3c0ad00569074f03b580ed80f9703ee03eec1f7e040e0208817a817b4096e29e9a2e1ca85889bb02e201f5917160efe681883ebda06007d945af951110c1011694d4c816211b0e8714433c01b701a0e0d7f038e0233d116ed04a0920c00a6303a21ac19de948e02c4a19e01eae871447152366c0db80dbb0318237780e380de7062387ebc0b5085aa5d9902598250c15410f44d3d442430299ca7e80faf42e2012410aa08cae43eb222388c108c2a038a238a91c56871647172cf150db80dbb06df036fc0dc20a1e06ef01be80e0c0e6e06f901c441bb60e6b06ff87ebc218e048e6305032a9195684a1463d81204096204b00334a457919ce099f450b813a5158c89ba44f5850482c894fbc0facd3ee259987d99a414b3b8248232b9111c4608461501c510e2c86dc06df837780e380e6e06ed839ac3f5e10c702472247919548cab4475831ec094286694258012ca569c2e2c77f4325ca796c514077f348d0965a534e444707d682a834d4113760534259681f5918544302295baccdc8dd60b16438a238a90e2c86dc06dd836fc1bbc071c0737037380e340ddb073587ebc218e048e448f232ad195488f3064314e61a742859124cb11adc1776a45746bfae18c2d8c3ebd0920d2d2047581f6509428b5f0258012c82d4d13680c628faf61f8a186413b608eb05b38116859b42efd195c8c6b031b524a8200a1241104e093f075783ad80ea0c4d9228a039f9172c537a226d01d49917c0ea745afceeca9ab21644932c4d7802a821959994446b7264d02eed1d14b3fe618d835fd142e0746433c013a539a80d4b0359035dc1af606d4036d013400e9285b1065f2293c19140548051f22ddd830808fe15ed075263c70c6d0a5a43a9e0aa08a1732ed534d67e112cb69a551cc48a285200074381e980f440f4a03b001e9290541241195c8538029c814e814ec074c03b483e5c0fa40faa299b9498c3d04154113760534259683e691854531f4fe02223808880db7477da1b7085448e16052b814a40b900f7747c32190070c8c5d2432441b8a181531b82a82190023632c561df68b9629889136887e2c8be19aeb22c4860a3d9a16bf3bc651b852e22980a1644932c4ca2235b94af51776cc9a218d81ea931e60f6664ee34b0cf68c10050aa087ce69690cd751f3c8714438b238b9916252bc619402d7c8bc086dc06df81b841ecc88470477836dc1bb60dff020b23ddd091c84e944830285c1f0cc53e0f55055045dfa15880ac052d029690cd750e288716471721b701b7e06e10727839ac1bfee2720ba848831777059124cb132888d6e4c9a295ea2eed0f54c31b241703d993da2ca5f46fd23158135e06dc03830a06831104f8a6598f9e871730ca00dc20dff09d14514077f52568200a1541177e882b025f025f812fe04c003a103af81e3c0f2f03cc81e7010360bd6293114991965a0792628a03bc914ce0c2a05cb013a138c88dfa46fda1bf91bfc8dff436e036ec1b7c0dbf0370837781c4c0e6e06e70381c1c3c0e5f03888376c1cd60e2e0fd78431c091c891e4655a16e051b8526f02a82316c3c2208eb02da031ec0b188b1662d912399158c8b5f0545a22d80c444a160aa08559050b828581e1e87894f08823ac1e2cc5ac229f078c83c330c0a919c21aca4bc078667e13b38a59681e49111c45141de50edba4b141398e630fc707e5524e878501d701e0e0f06a3cb07a607a501d800f4948361f8d489a0fdc3822266407a482a8229a8a45e523403d332cb41f948b9606150195174ec0e67439b21b700dc20db706ef01bb8123c848e4200a91a4248426eca46348c2183d1cc635334802321f05a210d6522744dd9059480128fca430402e59a31d2cb59cbc2ef9a3ca520d42f201e850a1051dc07d5b2f98a3fa886b290801df914b4455c02ef2247d0d8286c2467b033dc6e6b157e0aa08a6a05cb1faba39901424192e055068fc147f41e8cc302077fa29a8a40086081982b91c9d9c340c4291f0fc60aa0d0c54527029a80a6143ee0aa0886b28f303d19a3e0451421868b324779c1820a3d2c506225c905a5149c05c86bd905504779accd9664d3f0a004c14240aa08c97029a1477918544754a3b54b6047d5b2da50c11155a15ff3b0e08008bbe440b012e812ee04bc04bd025ec0e820eba03af03c6c1e3e079603cc03cd8080c0bc605e501424a35e8b8728db03c2da378886b2004b0ce159aced3a192e3b4e42a8229a80b88509f0f2309bb02e202e2c0f2287785c3d906e6453544441e16d17e443581541192e053402849462866b0195028cf146800ef0d12c0bbd1cd242e51f80848fa1244668405de478721b050d848cf6067b81a600d900d0b02342229c897c8c1f457f90ce10b94389d0ef10550450b828581e1c878859a10247d0cacb35820e48658ca2d82eee123e8550432b2325c0a6851124284944b40ef0d165450b828581e1c878859ac0cd4c839205de46bfa19e00d180d3f036a0126597c232fa66b0195028b0a172a5a6c247d09208550432b232b971c486080fa32e9480c60863168898393d0e5286dc06df0387c0de007380863944e80bbc8d7f617a819e00f10868c06a581b5009328cbe425402a580cdc04a16898019a51e2e8a8a82bd091f42488cd4c231c43f20787311d5114e46a75a9588ce8645011f851fc1821c714121a88ac247d1afe86c04360a1b090cf00cf3067b033dc0d1806b206bd81b300da806da035201ac41b2c06b403640342c09328bab853f087f225605dea5b78656a761879184dd8142016bc50fc03bc3440d149c0528052b03c5d0f14c40d03c8a11020a9d3de10c1c1558060f01e45172c2cd6a18b0a5a9ef350ee03c103bcd3cb00efa075b81df80e7c050805af140c49f844f4487e3091f432b3438ca1b085cc03aa01dc40fb40fde07a3a142276541d281d9c07c907d303cfd0a104ef73a014f682847a1a259ddb1806a1a687a147c3a2d7810fd2d560a120b5e286581001123ec2a24235023590acc3a198bd08748443f0342911f44e269dd450b403d083c2c1d0c0ebf079f81720a17684b6a1710b5e285b91eb49ea83bce15544f54228a0ef385df219590a10509f45e58179819760758077582d780b9050a11d07a1820722c4f5403c2221f8171705a6096c4f540f090b5e27d113ecc12dc0400448fb3f989fd2507a4205024ac100e049202e4142189ea80eb7443f0d8290d148d164679833d80d020d0a4aff5082230093d509ed23ade0c10116946c3a19e00d12391c075ba2e2e30a41001a0bc840802e4141c40ea2c5e84683b3bb65eac2b7c8bd08d074343219e019f40d87036a01b4022d215f513e823a9910fc0b5f039f322184f7c8afa0b13040045df340dd0ac80acb0405020381eac85c8282103eb9a086077e448fa21f8243286c04360a1b0919e60cf6067b81a041a2c0d0b023433bb845741219815412419ea6077e490ca35fd0d808678067981ae0229e457f200b4514024829edc660a4f532817077a97a34bec8dd39144a2e6c1005123e8550432b216e09f7e86080308040e18014cbec0727a1ca51cac93bc43c021b701b7c06e10677a33c90cf4867c628902b7c0e280719073b01ce00dc006780679833d819f4078155adb2d791b360daf06ab836ac0d8c0b5f057d019b80c60863161a881059197c8c47030c83bd908b00cd70cad09521153c0b3742cd22ee9567485d105a78169812b404c11394228d854bc1d281d9c07c99e2d0a5a0294029589df44f06278113f751df4cfa81eed055067e2a18202070c00a4727a1b709f88cbec09de22e1c19de86781fc50366c1dee877a43be21e010c628541030c8190015bef2c29f824fc225f644b78c87916985c38e4708f1c4fb9200532fb02778c512906711694dd38361d1b1486c657a148338200220581cfe0eba078d025b89f4e8a5a052b01de10f148b969e594fa545c5cf79824821de1172d3d4e08008bbe67bba205812ee04bc04bd025ec1cfe0eba078d02f1812dc4f8403bc22e589e58078a452b014f0723886080270242ad1a5e8c3a067981a900da40c76493f0a5a043f105c11a5c8698433c033d80d180d0a03608ecea143c21fa0c14e94827053c449eb08486025b13db50e940ece03e48740122dd0c7a0800cf61420513da010fc9aba0d128d16433c033d81b0e06d406cf11bb82002247d9eb68408022502258ae9d14511716087e83014f1a27a921df9172c04905cd1b91ca78e13c8c9e684f4b475baccd09e593cc29e84330527a321cf99e583a3a23084f3d0a4704ef1fbcc14f009844f3808c213cc922d286c6467d019f0277847820800891f42250225c279434e99e4234ee291c13bc7ed50400448fa11a811af180e6800bab8081c2393d0e5286dc06df0375c0de0d0361a8e86a4433c033cc1b0e06d4036711bb868db0cd88c0c1d281d9c07c904b7074011ab4867806c3845a609c42aac14b40528052b13be89e044f06277f21f091df4c40d1eed3335039f21d2175863a3a1d6e87644765accd1d61d3bed22d289be23c1148e8b9b077e43de310347c3c35690d5c8678067b0361c22d32f1a0b188b1742b84b1f84a311ba8857916982e411e3899d4247d0cac85cc03aa01dc41e5607da07ef03d1d0a104ecb4304040e11c9e8729472b21b701b7c06e106eb81bc00dc04ecd03c122e583f5e4bce1c6209e8e5f7c296817172fca9d8f2fbe97e485dc48a81169852d029580f04c0340f7d091f42a821959137605340615133209c1685912749217301734065e03aa01dc41e5607da0493824a816bc050902a82e3880b90478e26bc02b7c0f04b1b4058b212d80fd48aee082dab2711afe86c2445d822fc0cf00cf70802a3db919de0d0b043b028583da223e01eb70400448fa15410cac8b5e272e214180ac00a17050b139d508940896044b824bc0eb007444745a25b88bd08d074342219e019e60d3f036a034ec32ca4540197d476804b7017205b104e60266a210018f1c0adf18da02c599c1a8aee0ab7a2e2c1afecdd0433c020581d74450699650bbe42f303bac8f021e120800891f67252203c125e075804b7014248bd08d0b467b81b080b9038f7039f31e386368156f9a710bbe428491da012dc4e3145e5817981dd605e105e38e83d183e8d8e436421b250cf00cf6067b833bc0d180d0a068b8e3880f088b8b8547040045df217209c284b05456502b2c0acc076a02f10179071c4478e26bc02b7c99a8b1b4058b22e2c0fb0c838248392de42adecccb4318a35fd1874067897c10eba1c7111e3899a8b1b405c592ec43ca41e500fb12cae0aa0cdc0428301580142e0a1626e502d7812dc0bbe432b337d88ed04ddc2665b37e09bc08b9626e64d7b85c382e2e6e6c1001123e8656422502258112e092f03ac01d450e888e8b4467230ec1a0e8684433c033cc1a7e06d4069d86594236e13d2177c865663b413745179605e606330319c0c680c6a077581784178e0658065b390da6e74ccba582a1daa183537305c8535ee090c4cf499a5091f432b22e680fcc8f5b45ad825b8187604540c89905ba6b8216b00a1205c826c393621090c04b626d6a1d500ee20f2b03ed133f020b68d7f433c033bc171733fa0800891f66ce211280898092f03a8a2e2c0cacc6b9231082eed17540cbe436a219e01a0f17a208008bbe63b402e2c99e84d782582a2b280acc076a02f1017901f5ccb7926690177966204ccb617a87b447b3d33de6bdc2ef90cac8bcb0633818d019740cbb03ac03bac9af84cf60f0904b67183073e03c103bea66a432b91bf48dfe4e3232a2d0db80dbf03234963848fb35ad0930074a0284cb6ba67c1348c12dc4d34269b014249aa04d38669e2d3690c384d5c2582b355899ee1dfa0800891f444b011308bd0ae4d4101040045df32c1515940acb10774be085df21959178c0bca03ca23c99299cb4da46bfa1b050d84861c033c033d819ee06d403640367c197c8c1f7f050fae03a881dba48dc30eda6d41f601d4d2c1616b40b5b1f970bbe432b22f2c0bcc0c660633818d018d40758077581784178e0658065b01fb116b40509721b091f432b2173017340f2b07ef01fa90fcc8b5a02e4025b817748d7f436021b090cf00cf3067b81ae80d700d9f268183d6d905c058c458ba15a815dc0b2742d0a30d818950512141e0c3b081aaded0933105120a1213b763db0529052b83e2d80661efa0b9133d6172c4b4d5c85478e86630bbe475d02f1817940f2645ad817799070335806bfa1b010d8286c2433c033cc19ec0cf7034601ac81af606cc036a01b680d4806b106cb01ad00d900d0b214fa307c66211ade0efc07789657040045df32cad0ac80acb07d722d6e2a343d580e880f0e96570490465722e5c173605ce05cf02e7c1d54077203cb03e7c1f6c07f00330819900b9132de941e195a99560f06425b02d7a656414266534247d0d180d6a035d012650b1cb2f20a131452090c096e028482d78994b313e9478533a994285d4244221646599c15411faccc2c07e7332680f5c8a1799090c3b022a128e499204c9408ac8bba832b22eac17544bcc197d040064cb229f894461159260db282d390a883b02b72ded121501ac6177c87ae641710cc598d0856a0585015c815cc4c5807b7b31d10bf81c85461b017d24ffc1005177e8c5b0e3f864cd0be484e94394210c41b760e3a0398b89b82a822c590af80afa24ee242ec0ac4490209d54a1393dd0692069592ddc3252c88804ada23ec4d5410053da29aba46fd231580db80db7038e130c420b410050aa0cc1e07eb330b01f9cc9a923bd913940f5cc9d2050b83dbd905c1ed16198a37e91bfc86dc06df836dc0e380e4f0735930c116140ae60e3fa105918ac08c616af0550630b2b2e90ac5236e0aa08c5b056f8c6d116be0e2a46dd81c680e440e5f02cc271d4188c8a17977f4340299d08ce442598db830e122950cf00d6a058f02c9d0d7086b94679833dc1b1e06ce036cc8a2848fa35691ab68d5f65ff219e019e60cfa0248835a80d700d86058f02ee9164e861c2783091f46ad2356d0cf00cf30346035a80d700499458f114f82488229e1d3c12d8978c91400bb9096e05af09edc5dd513963035002527788cef4a47019e2278c183814b60b8a97bb114f4c890bba822f1965832b21b5032cf15e612dc4bda05af4b88832b22d6897648b5a031343298683a1a190cf00cfa06c381b500da113720aa0853266eb06d446d5219e019e60d07068343a7833d4137836e0de682a8213200a820a2e4e6b04eaa5cc120b98da41cf9096c0b8f2495a1824182f05321fb48b5f0fd30bbf46572185a30752e1d870465402ade8d7f436021b050d8486780679833d819ee068c0359035ec0d9806d4036d034ec0d4806b106cb01ad00d900d0b02ea429f850bc82ea417016290af80afa085d864cd09d4862006fdb2c391b760458037101c68166e8b6608494b7f432b2177932a006c14318a33d819ad17ba67e72c160bbc86c2617a833dc96d40d9f0c6106088af10b5e8545091f432b21a300da806da09e081265908a32fa19ae331025b1a30e8855c1f2a3b452da032b49ea20e152d910ce00cde08a60bbb8caa0656a26c0f0ea1a0478082d7475ba5aa32cc65ae415418c3c32ba1db4096e05af12d41090c1cd265979f808294b41484b702d7896600eda969f45141dff451425a48eff8fd7acfc90de090bd3e8d040142482cc143f0038e24fa32393d0e5286dc06df0375c0de01faf116cb8df9899113948ef638c32302b2bf41a0ea51e89b94a3f69b50b8e965b05ae02e24b2d85c38cc158e62c6b442e50aff05af4b05823f04998200a1541177e85f24303013a509d08a170423899f85dfa15f015f405f2658c844ec727c1005177e857102b810b7838a238b90db806e106db8393c1bff054608028dfa46ffa1b700dc20db707170105915f4162a1854096e2499a164493388b8724530d7ba5794361d1b148678067b0341c1a37181608d08d074342219e019e728ee953204014657216e017140b8b075b9174c0f02c15423c712ad495824a8b0275213a509824ad203bd31429099410bb654d8393d0e508729457d010c40db80dbb06df4a9686738b57822a126a595928a7e2511827a9390a8d3b485437b4a51c83bd995441cd422e901df11deec89894cb040142a8215f0955cc608463d833b815cc0cab420b239ad09b471660aa08a16050b83bd90ef48454251cc9a98200a32b90af8460845730105909b404e946fd271910db8064639f10bbf44d70231809d29ca06545a1810e324136009b264ce18760c36030e4a828733838e81ccc0718039c02c7c218e0caa464b2339c0ce82d5e177e8dfa46ff21b701b7e0e4f0735817c918fce9ee0aa08cae45c502e2c1d6e077a63c70285c947e4a6b24dc83bd93da28dfa46ff271910db80dbf0737039ac218e3a7b4cf64a5f85df272150c5c05fc05fd9299094b82eea0aa0c31b252523bd90ac41aba4f68a15ca481419591754196345d5832f9114e4811036a236a90cf00cf3067f0341c1a3e0d0621d3a23391174636e1afec31b0c78219e01dec866e05d501b683da2b32442a30ce68a6727c1d0c5c715e386c715e1ad406b821a31159020022ef994448a7e05dd22eac94461c8545fd0ded16f6e8d9b4367246c10cf00cf3020c035a80d6206b8058f18e5a4d40bbe85df2195994261c8545f51277d0cf00d6a036a02c78197c8b2a462701ae12150317e0cacb7b446cda19e00da806da065f2152a0c24247d0cac8caf05dd22eac236048a0062faded00932862851b48d1aa4fc235fd0d8086780679835a80d71268a123ec9ee45dd22eac93e00499434632698347429fc30fc778e0cacc9df433c034ac0d340d3f036a01b6813ac0cbe462702ea80a9445ed46450ce686b78778c32c62eea08028bbf64ea813a909d284ca086b10bb86fd271fd0db9236e0800891f64dc818c51b3686ce43682c2b50cf00cf3067d01a681a7e0d6a035c01a1813ac0b1e20ae8205d1174084e0467227f9114f0c2a177c8656461b018702318063046cda19e01b0e06d4036d0c9d1179e8cbe43010152a32251dc98d9c2fac0be926860cf00cf706b7835b8163d266208a80a7e04f530ccd30f834fa89b4c95221811265a4c442ef917ce5fa2177c861c0ca8017796f6845d306bfa1b010cf00cf306b50361c0d700b1e2fd304004200a15410cac8cae42ef235fd0d848678067b833bc1aee0d7b036a0367c0b620cbe5982819b88d6e4954245303bd982a8478e050b07f0092be0817441701059135c04e946fd237f90db80dbf0737039ac0cd28c7b74f7040144250105915cc46084577016f116ee88fe0643073543be50c6d189d05aa0800891f423502358100e493442e4017790aa08bbe436021b0519e60cf6034a034ec1a2c048a42aa014a414ae0ecb43b2300cd142e0761461d8115013d48beb131d475492510400448fb246d11ac046c03b731d500b9124aa0a5d17e2924e8b8b1c710eb79c7103add15be478e058b2c6d015dc0edf4ab7a17501afe9f8c0b7948a7228a122f186804512245f22e1c9224886b8f0148d6246b8e3880f00877a641702b7c162cc90746fd2ce2648142efd09d484e9426503038d20437e91bfc86dc06df8393c1cd6b2ea0802857e057d842ec326684ea4310037e91bf686dc06dd836dc1c5e06e2038d01cb0082c859005fba1160166c8b670849040145dfa219c18162bfa177ec8db436e0375c1bf44531460704e986db8393c8a14902f273f435031e70400448fa46048a7ab1b346cda1b390da086780679833e80d340d87069d81a1891808451020c82339117e08be04ebb3598a4225d88cc1d1a6932a114f69166469a45c3922980aa0877a450b91d50905d20ce6366886b91550714471721b700dc20db70727837fcffeccc1471c4478e90674844444738e286c70366c1b5e0c5f5bda17678453025291a3e8690433c033cc0d040684874f091f46bfa1b091b0c8678067b833e80d04068c06858357c3f128a8f054701265114d0e9e08bc626a6368871455f7c3428a67321ca42d410010cac8bba4cb1a29ec32b41c855bda2335890a4a232199484c6820030d74473521850ba80bbe4e88a2ee919e60d7f436131e5d1ad606d8033c033dc14fe058e06cf86568390a8bfa31d306564e88a33cc1b540cbe42eb02ee9177c8d7f4fcb219e00c5c0be706b501638c74c145186d428aa0d8086c146c3233cc19ec0cfa034081a900d520d4f06afc3a3854b335fa3aa12101170e4302660b483146cda367d0cf00cf7034601b08299d20de17166542123ec78e2419b141a0ab41e0163681e069010855423d6c81d838a238b90db806e106dbc50c86bfa1b010d84c797033c033cc19ee068c036601a041a16442d0c51091f43c0320448f1c31b403c0b1e5c3a228bba467982eb81a3412660aa0853e053d01de91dee8a170264019008066dd2e8f58905e460b8361d1b148678067b0341c1a740d5a06bf8346c1b56191103c027eb40f02b1b4438a238a91c5c86dc06dd81b841b6e0dde0727839b81bce0e7706ff87ff41decc7c163ec9142809d484e943bd2130471c80c3a20e4a3bdd18be89f602960aae848fa12410aa0856002ae0285c0ef48c3a062fb1f0c093284a8022f01524094288ce455721744113e052c04a7a11e077bc2298732eda620aa086564657232f92318066e02a50317d0cd28aae430c817400a58052a077ba1df1808a8a8603210158466dc2e2e151514500f00c7a823c3878182ea10c2c177c865646b501ae80da8058e19990721517ce05f4062fa1898197c866c4cdc1d11848fa35fd0d848678067b81a301a160499445f1b77838a21c590db80dbf0737039ac218f160263688714438b21b701b7e0e6b8abd0b8b861344ef5cd9a19e01b0e37ba74a9068c468da34790cf00cf6067d0366c1b140dae89b904004f83840d518760454228ca366d0834067806c39484848fa195914d60536053703a5c1d9c0f1a03c701f240fa20fa607d3c75a82e3475284b702d788e9e475163a9b04c882a87f028e661f3218371cc68e66474e0f9905340aa10c2a23a522e2c71c43bea71c40efa639d917900f848529047d02ab91ab486ae433c033d819de0d1609db891682ef235fd0d848678067b833bc1a1613b7807f05c41a5711ba9149c0aaa055591cad231d17a20800891f6378211a408d408d6023601258125c0e7b075d83b3c1dac077203ba01dd8100e4715075ba21fc8dfec4ba0913471258740110237fc3afd8e1c886b187446ff9c71217283e8c9f800727a1ca50db80dbe06eb81bc03f5e21c61c6201d91149e3b2e177c86564318a18c161ce46f52379a1780743619568d4d06564657c69d85df2e8518d32c9d68dda4408236085dea2040e86c2ef41f28ca84247d0cacc6d342e601d500ee20bb746bfa1b050d848678067b033dc19de0d87035a0367c0a120bbe43182e30c160eba1b20cb091f432b31b090a6c0a6e03a503b3812dc05090557235690d5c8678067b033bc1b0e06b4826105098d6b0bbe46bfa1b050cf00cf606c381ad020482f3e0c3819130bbd065645d530e0a359c68ea3138d8784b746b085df3187032b42ef90cacb0e80318a18c119bc0bff2353a186a09fcc38032b42ef90cacc69d065f29b090da88bee033c035982c2519f40c3519de26fea5aa8a290fc6177c865646b321ad10cf00cf606c381b501b3c0bcf5fc18cbe82002247d0cacc64e4657919a111ac046c0403919f48cfe063146cfa33dc0d84a0da0c34061c8cf10d66435a219e019ec0d9e8cd9096e02ef235fd0d8086c2433c033cc19ee0d8703588367c8c3418c21af60d87036601b521adc25b889b44664228a4535820022018177c85de46bfa1b010d8286c2433c033cc19ec0cf706c381ac40d680d9f23290fea8318c2ef90bc00ade05790581832b3190d1b368d9f433c033dc0da806c2065f22ea85dbc2ea8673418c18c56096e1873918e51b0e8d8a433c033d81b56ad1e0800891f432b2c37c197c917803380974519ec0d7e23162235808d82dea89790fc60cacc625065f21b510cf00d7f506d06564338025b8177686c2467b8342e2f4419a50a8913ca19bc0bff4d850bbe45e7a2b780c0016063da29db3162d0400448fa11a811ac048a1d6f43fb39a90bbf4657217a0198f101211d605d1880f0c2a162d07a249de400999088468882c049083b2214f22a0c1a251a2c8678067b0361c0da80d9e89b9091f623b049982ef219591afe86c25c30819e019ee0d87036a0367dc2a4369c3284100113fe8500421489aa9c52040082002247d08940896119d091f432b229bc1d9d17520802891e4a29a375d1bb68571036e036fc1b6e0716020b22be858bd04bc79fc1670fb7c1005217e2efe0b9406401d2345cc89de400a9fed091e848fa2ab914f40a7b024ca4f044adc16b80b89101608028bbf4415812f809800ebb03c701e401e5c0f3703ce116a10b940ef2425b116140b901e4a092085504657237781cdc2ca60943049046ef0386c8a6c12860aa0896e05af100258a28086b09de23bc9291c0a6a0787afdad14ac0528078b2fb5511de3f678a3b0e16470d21b700dc2071e0723b4c3848537e285dda2eaa1adc2aa814b407a1079f83c2c1e8e0f4642d7451482d7011060b2c15410cec0c8f1955455d1957040045df22b280acc0b8b05af455b8fca8656a2ac212d80b90455b0284815418ace8a4e052d0295c0a5207a143de23e1d80668a17050b4306a2b1017790d828cf603644288848fa21f86e7438bd123f3a7b463dc332843f38af9aef27e341757150a0efc8b9672c30550457f830780f42853404b7115388a931522170e0b8e03bf2e3896960734a10d6d39685da38e20efd0c3b02ef21b0119e684aa11ec16f20984144618740a7e09e90a8e3f130631461b818c50c608c3a0313031293614120429250fc526fe177a14ac05287a4b0401424724e7d10ce0dba457f236ec713c100515be434202c4a2be8273e84164376223b81b76072216dd07ce4f838f9e82a8214c80a842fca123d063157b8264846cdc40d50a7846c217170c0a15ef141619de867a433e219e019ec0cfa87fd0e4f06ff81005177e84e95c3b84eaa249091f82a82fe0570e88abf02ac02adc0e288e2a438b21b701b760dbf0727839b80e780e770735913c90bb113aa89d832ba0d000d0786fb091f5fc38c9b9cd9c19a518f6f9c2177e8c8e0675a19490c5267c619de867a433e219e019ec0cfa06cd836ac0d8c063161aa8630a1a785de9c3e8750a26b21d0625bc10010aa08bbe625f21578142e44b744bb812f01e36079603cc03cd81e1684e05c3f8ece108800528052b01de10f228f176206878aa23a912da25bccc397184e27a2710367a1afea1738559430287e3040045df225dc09780f1b03cb01e600ef0b87f22498f0b848fa35fd0d8086c14361219e019e60cf6067b81a300d640d7b036601b500db40d3b035201ac41b2c06b403640342c1b3e428758fa429fa24885de8248b89d848fa35fd0d8086c14361219e019e60cf6067b81a300d640d7b036601b500db40681069d81a900d620d96035a01b201a160d9f214fb0a1d092204ac86fb040045df2121887e28977025e025ec1e36079603cc03cd8178c0bca2206110598860886b0447073490f228db7436f21b701b7c0e0603809110909f409da02ef2247d1afe86c043612a5a90cf00cf3067b81a300d020d0b06cf910b508d0863144a30227c0c32441f0942a13203c5419590bbc8d7f4360a1b0952d48678067b033dc195e06cc035a0342c1b3e0b075ac5218c1167e18a244741faf02e5442a848fa126508bd0df686a6091e446f865400c62c41a03c53107c52d42ca245d50bbb832b2335c19ac05de5c27051482640d00166ea8611205b0f0b5d9c2138114ac052803c523c5d0880079145cb3ac382a82293814ce04e01e1738c27187091e5d3c0b6b9c61415585dfa32b9185c0c2f030c02f5e1fa4366c1b5606c62beb0dfa46ff21b701b7e0db706ef0376dd5cc3f3d4eb03f5e321c1a0a177c865642ef265401afe86c04360a1b091b0cc3400318a18c10cf00cf3067b033dc19f40cef034101a301a5606a106a5835581b0e06cc036a01a041a1e0690034a01a900d52069806a78369c1a160d5f1fd610da48786b31b14b4232f90bec0cde0c9d0400448fa2ef90cacc39614b4232f90bc00bef02fb019c019bc0671199410e8d092243a7425201140155c881761b58297986da050c051fa10a4109c233e080088ce42342212c230c247d0932c37d59998117009a843990557228f8828015020aa8436e61b5051482002247d177c865646578186819ac0cd703142180417fe332d21be0126586fa845c04ab812a4102e8aae61b72293c14340514420cb329a1b0840082002247d0922094a42280205d098c436d21b802ab9145414b7152f055221b581430e82c1001084cda3269268a4f14350400448fb0d8c102e88e644a3154182002100a1afc2339829a233e08008817420c020d823442ef90c6286304afa8feb0667418a2177caf900cad0dd760a7b8f5a1a18631845f99eb85df219591afe86c2433c033dc1b0e06d406cf818c55f2018c21756256e7f5818c20e2c9450866f0d7f4361219e019ee0d87036a0367cafac171198741821ae84cd6c48f49b008b4c19e81b150c7214fccd5618fc6dbe08028bbf42c622c5d15cc057202be02be885bc6540318410050e288716436e036fc1b6e0ddb02472247910cc43da19de0d8708b4c30c85df219591afe86c2433c033dc1b0e06d4193a2367c197c8bfe06270d7885e7c2e1e014c4f8a004c19e0cbac152424cc2ef9860c8bcb860542eb86091950233b430107ab0e2f2156d0be46366918109dbb0ad519de8c3a033c10c187b3b0bd91874a4f60bbc865646bfa1b090cf00cf7036a0367c84ea32fa1f56887f8361040045df30ae51014080e02f1017901ece8f566170221fda72c247d0cac85de46bfa1b010d8286c246c3219e019e60cf6067b833e80d1806d4069d81b201a160d9f06af8307d0a5c42c0065f231380a940c5f4557213c40a7c08ce422f0499853f030e8155c8c5f42a4827d86d304016855a868c433c035fdaf54247d0cacc2ac05dda2ea8197c97d9425642a082ef235fd0d8286c2433c033d819ee0cef068b0342c276f064282d2b8c2276f389d0933040045df2205812ee097a04bd81d041e6c0404020302f18179442392142a1424123ec28942970307d850e887f0248b4faa0fa8325c60fd059048fc15284ffd074c84dcc27320faa2aa810fe0468613da161108a82b7a0a12087f0234218c552d48b260b090a0e06270630a0faa2aa86620087f056f0584832b21e4583e28c47211f832f90cd441c907872e1ec84be8a57029481e2980fa3c5e84ba42081e4d040142a821959830485090435818c50c320cd6066b814480f1485410264013a91bf48dfb436e036ec1b6e07000703827cd13dc889f022c02769119c8416445bb6cf848fa195919bc0626057b1064a0b2419590c1041d32106832f983e0c1b9457f908bc10ff06fa080285504623831380f10b87b0fa32393d0e5086dc06dd837281bf40e060707107d515540a570294818c5206a078a478ba18641e1c854102640153009ac09f3427322829107e085b111f06564657907241e1cc2074284b310a0f8b06e50aa0c1f40318a186483ea8a5703c527d190a8204c80727a1b701c0c09f3444f821fc234421fe0c1428380c508aef518905090c610656465f3072083729f46439421ca51b760dbe070701c0483c4063045530ce682a82311c189c07884284821fc52d4b3515ac52276c0a5208b7027603c5d0a9814120aa08656428302858142e06304318a1e211e1c8c3a32450a0f667106564657833780c608c5e4507861e820022ef90ac80aca0b0341834555029680a5c41af0bbd0c2a0f2337bf432a2399d0db80db7070d8393c71c8292a69ca3eae177c8d7f4360a1b090cf00cf6067b833bc0d180d7b06c381ad00d900d0b06cf818c118be8be720cd2179082c4307e177cc19645e50d4a460fc2ef9179e8bfb02ff418a847b02eac2df41001123eb5481ac5211a16a881266123eb5481ac521265095204ac0b7d0baa66bf4180048fa142609dc1001123e8bbe45e702028101c05091c57817791afe86c14361219e019ec0cf71b9a9005820022ef912ee04bc0785a14204dfc30ec62fc142609d426ec0a1011698013050882a504994284b89d820022ef90ac80aca0b05054c158d040044178106859541bc134168dbe039490939aef04999469c15382e41fa582d70307a005413a571c813aa0db80e4f3e8d082f115d0400448fa2ef90810044a044b02f3d5c9c233a177c87da082da45405e7c2868513c643c5e7c247d1a0e0d7f69b338af717d355d71770b8e695d0b5e826d13e2728d096e0e80300254f2e356a212690b53f8138c3806b040145dfb0194813407cc42d7103f109a004d8026c813580f648a0e2084104241df484b6203e237e91bf68dfe436e036ec1b7e0db707278385c1cd6041642f922f980998404b433c035683a008a5720808f768fd7c1048200a2efd1cdc98fd0e7110c702e50442e0234431c18fe0ca64291023c828cc1541177e8cae4274a37e91bf686fe46ff21b701b760dbe06df836dc0e120e1b0727839b81c2e0e7703888376c1cd640ca04b70142481b690c72042a323c0c90066942f92fd52044c3dd981ae0efa42e538c485c7021fc14ae1d0046ad21ab91abc8678067b033dc19de0d160685b8b182a8212d00ac4055a055d07ebc1df4850905c7021fc81700f76450d8295c0a489d00447984e2435742efd195c8c972054a1320814e8c8f0324019a50be4bf54061f844710a348b6619b707a9605301901bec42efd195c8c8f0324019a50be4bf5405f30dfb41f3684541a9490eda03303be9096c0b5e203e237e91bfc86dc06df839b81cd610c702e40447019569c64463dbcf685430265c145e8520158d055046572df610c7c0669454d82b191456292a0b9100ce09d49cd40274b0114098207b242680136009b20f764507042ec14ae1d0043d4a35691ab6867806799012d1a760c3713cd1faf80b7040145dfa37790de086dc06df037e80dbc07291c2984ea85dfb011d1b6e86de437021b701b7c06e106fd0399c0e700e560274a13640be48b9622390bbe46c384340213c2f3e172c23f971890bbf4275213a526708997026c90b6820021541142c0a1703d921ea508d0b58a4228822e840bccbb020042e59a004eae03f8013385c28037e938c886dc0647819207ea8e9ee802e330e1982a17791afe86c04360a1b0926fe06780679833d819ee0cef034601a041a2c0d0b6607105b46bfa1b050d848678067b033dc1b0e06b406cf818c165da05c80fc509bb048fa195976708b871ff8a126014d60e9703b403c680f1c07ca07cf81f441f4e065a032e0ec9575588a4e052b03dd974a205c40f9905505db28ff7d172e0eab077303cb80fa00fb707ed83f7c20b6ba9549c6a29a814ac07be5d28a98a9fb10ff35fe0c43ac38641b700e0c1412177e8c5b03762376d399aa3f946dd836fc0c900722039709cb917e630ae123eb0ad0318a187032c60bba46bfa1b090cf00cf703460342d907cc6cc123ebfa1024ca1a311a348d1b468f219e019e60cf6067d01a001a0e0d2e06cd834181b140dae0318257d5fd4c2ef92792195a0c342f3e0800b58a4234222b9080408370230a27ec270c2eadfcfc17107cd47cc408008bbe5ac5211a108b8045e05dd235fd0d8286c2433c033d819ee0cef069581a601b3e08174318220ddfc44e9447adc1eea23d2cca2117c358a4683a42bcb11c1890318418983184e1cdc3a43a9d117cd62a08f014620802901a09210b8b0eb90b8b1df706565f9584745138c867804c38366c540406304318a40d4187426c24338a52798152fb282610fcac4e342e2c7794154115741faf45172c76c6ef4247d092204a21e32a29380aa40554052d029580a50fd3a0aa0855a055d0c76993642efd195c8e4f0737017c90c8219a66366fc920aa08bbf462d8f4e911de3a550324819207af43f38436e0375c1c2c0e5b07338f3bd12348abb0523032ad7ade146609208bbf46ef0393c094285f24240824690dd8a3f946dd82fcc0e449cba1a5c8698433c033d81b0e06d406cf11789e928fc6c7daa3f0103be23e180f900f8e03a4bce48200a12410aa0841404150236808dc093b077503bbc1034081f076521d890a820640028c238591c2e86dc06dd8372c0dd807340e57ae9ec22441241195c8bb61f6a8fb890a700539029d03e5c1f540662077da3ddd11de0640028c238590e188e1a436e036f80dc20e1b038f01c981c8e3a7102d902db90b6cbcfd174d0401424822efd7da88ace074f03de91dfc864004778f3710e42ba330e453a411de505505f1083c281e0e0e7e03bd23bdd0c8005411f37a1924191e064802e203bfd75703db7436e038581c3e072107250395c1cce0e761f3f8fa8d11be3eb546df01ce1f53c2efd195c8bb6071f81ca40b6405f2481c0266c0ae41c755a0802fdd19b42e9a195c86695f380dfc83c0410050920855045dfa14610a34bb200523014881336099a02f9210590e5087294395236ec1b7c0dbf06e381bc00e7007200250a431c0b640cab456322db90a140b0f058583bd910d4a3eb0231078182a8232b90ac40cab481c21ca51b7c07380334af9c00f00b0ad0318218c578f2f26e0c42f28a0802849042a822efd79063c7d1f27215880ac00ca74733a1cd10db80dbb06db837781c9e0e170250a12b87c5237de428d2237c11e437f2020b21e01136c09b704ed017c90c4027ba78cc840142482154175703c9f4733a1cd11cd48e6b436e036ec1b7c0dbf06ef0393c1cdc0e17038881c5809429038086382a68158c850a077b28fac0f02be29028d2237c11e437f2020b21e0115f4e1d208028bbf44cd826680be484164242026ddbef41541177e8cae5f06231ac0c6c0c6f075b017a40bd807c143d82e9d80a8208ef028c2f4fd1c2e86dc06dd81bb1e98cf8217c1206407add06401d1f0401424821541177ebdab444d011381d5e0e8f4745223bc0a823dd10e668f1f47ba68e67439a21b701b76071e0727839681c2e0722028d21461133605f25ee9218407bba21ca048f224690b64052105b722b7c0b0c07524607ac2b488b415410ac004f8430c818c5615a0752456f82db90b7016ca793e05c40ea1055045dfa1924191e064802e201d417b6e86dc06eb838580e420e671e77a14690a30856204cd82918195685f2448da1ca9161e0dbf19aa0b6e85dfa32b91c9e0e6e1d3da17c920700669439a2266c187e057232f73d6d42a8232b90c9206481eb7223bc7b16866007af215040b880fc75ecba7ebd1bbcbb31436e029181c2c1462176c3cfb5e77a1bb10db80dbb038f01c881c9605b202db2e9c85b7412410aa08bbf5d618f5e879be85411e77a1b701bbc0e4f0250a17c90902099b048d2774828d41541177e8c5b055d07ebd1bbcae94436e038581cb6051a42fd0c2b87bfbceb82a82f5841e9e8f7f0e668e9d87a62bce6036e0f3591cce0561194f0401424821541177ebd3a42f402f5c1ebcba760477815047a7e86dc06db837787a6284a1437622a6809020dbb1bef2385c09a0051a42608266809c28416434c210c419ec37e24360b411862d8375c1cb60e671e7da79982a82eb0c74ec1ccd1e98a1b701cce0ca742b0bcc18200a12410aa08db706ef0386c718884a1454d012040a4ca79579e10401424821541177e8cae45cd82e780eac0ee7079781f700fdc07f1078323df90f8c87ae43200150411de05b64390a1c891c8e86dc06dd81b841b6e0e1b072781cd01c34051a44cd826680be48416432402418136eeb9e0b880adf1f350490448d224790902101925090bbf46572393c1cdc05f243250669842f041686eb8385812348a460a313cd75e7327ebd0de0a7b85d292e4250fa3cde83e201ee911de3a5502e20f8a82e207ac966b0718938141005177e856907bd223bc5b7417107bdc12410aa09ccd1d3b0f3051cce8e6a436e036f81bbc0709070d839b80e2204a1486382a6809020ac64525a150450dc12410aa086544653ae268156c0abb0863a128564e007384240836f812348a4b4385023bc50dc2efd1cae0e67073b0f27d191e06481e5121ce11b7c072902f9240e013362fde195c90c70cc006698653a1951218eb2e82071040045df219590c380c36065f273104d8486d446d5a1b590c020678067b033dc1a4e0d2e06b7836281adc04e14822a2c7845508a5a0e008702436e036fc1cce0739398f0e064703a1b701b769ac2177c8656433801890189c0bba46bfa1b050d848678067b033dc19de0d2b06c381a601a160bcf45f7b32882e20eff89c689f4077c8848605dd22ea808008401424822ef90cacb84c453f8a7990bf82a02433c033bc0cfc068c03508352c1aac06d408e8817100b7205d402dd02dd877e206304318a311c0c020c4b030c8187019ac04e24697a1a6119e60cf6034801a904a908546054ba28d80a3c850c552f028a9129484c102620227c102e884a042d222dc783e3c184415024ec093c0eef076f2c0a83b141005092085504413011380e8ca76a1d1504015e08220ac1e3c0f2f03ce03c9d59aa3c3e0802855045dfa9dc077fe3b934567015a01f5e87d643eca1ed11eae8b5f028509c152770166a09208550465722e6c1f8c8fd647e723dbd0f5c8adf05af814284e0a93b8166f06ce46cf2367d19e60cf6067b81a400d300d5e04e3213890cacbbcc197d06565dd7233d80cf4069806c50271909c4bbca0318a366d0d9c8d9f433c033cc19ee068c06ab01b500d200d5e05dd2ef2d195e0a7f537538750cad040045df22fbc179eaa0243008269c0cf00630440ba35a80da811d10367220dc083c083a067981a400d700d96032b22ee912948a7f065f218790bace18a0d2206ac0357036781b5606304318a311c767c06191dcda19e01716075c077f03bc81df60f06073f3b93832b234b8540409c65dcaa19c12e84195953a032fa08008bbe432b233bc0cfc06a106a58361c2bea0bba45d3819c0197ca9d042dc01710171605b902dd02dd819ae061c066b095210bf80601062581518152e84e2451b014791a5e850c46798a9780d48094a45152227c106e04c1040ba212810b488b74ed1040045df212e812ee04bc03a081d781e360f1f079581e580f300f360270a34b90d308678067b01b500d820d9e03182ed3417161de20aa08a6a1da4817103c8ced1114ac052803c52eb0c78bc1959768225a5197d0656465789b812a4419591874053e09cd8cbe848fa8b11ac541001177cbb2a44bb812f074a4138608b2b2961bbc86f0436e036f81bae06de0942091b9d9422939461cec1c763a85ca753f0656432d019701df48a5a7559055045578148028c4ec6d0fb8ec4e0802bb184415bb139d8a8ec111f2eec4e177e85f01d8822e5c1f3eea4a761a8fa707efba929d8521e381e5cea4a76028a6b03e83a9283b403b9865cea30e760287ca07dbba929d4faeba11d560fdb082da35fd0d8286c249c6a19e019ec0cf7052b014a01b0e0698035a0367c0f7c8f8b43182eb0c0fc485845d728b079d6f3a928653a2ad829341001177c907a4300010b0179e85f809c30400448fa19590a6c0a6f074b81f440cb4065c1d56229580a500f7643e12eb0c0f98bac446cda36790cf00cf606778361c0d68119f084a88179d5b06309d5c04a10680090384727a1ca50db80dbe06eb81bc03f5ee3120dc09f98678f08ef1d2a81f31755c867806b30cbb5233e42321b0e27a865db0bbe4e80235690d5c8d5e433c033d819ee0d87129901a601b3e29ff179f3a951d4923be914b41d0046ad21ab90cf00cf60677b94683c12416d14b44e3675208a5a51870bbe4ca8018c10c6285de46bfa1b05271a8678067b014a01aee0d7b06c381b500d303a5a1d37a16c4179e8bab65d50e4f0737040e086941bb11b761c8a0aa085620fd7a6518653c2b7c5d341924120e292e08008bbe46bfa1b0123840678067981a201aee0d7b06c381b500d2805b11d2d02f3d208a8bff03000100811fe2dee177c865642f001868748832fa3f56e93e1b0e06d42beb1fb90d311fab04778d00120708e4f4394a1b701b7c0dd7037807ebc48f4241c4934872a0cac99501c2aba2f8200a1241177e84be026001d081e3c078c478b2190011de0519470b2385d0db80dbb06ef01bb1cc141001177c995005d5018c10c628bbb462702fbc1afe86c1433c033d81a560d77034c016c409c2a457442b09ab85df21b050d848cf6067b81ad01b3ecb56177cb0de05e7a18c121e0361e177c865645e5817980c640c660633818d018d40cba065d81d681dd60eee079b81f501f7c07f003f901784178e0658065b0e435732cb9ab1cf422e1c73deb9ee02e50e4ac3c24e7b514b4e7a673d405ca1ce987849caf817283c24e6c873c88a4e1cea9e58848fae76d14b407845ceb812650d18867806bfb9d69cea81e117376103f5cdb0e6b82ef42e2c72560400448fa12650d188d1b5c8d819e019ec24824344834b80d500d5a06cd819e8206a09c6427122ab93f160540440ba144010ac12220d188d1b433c033d80cf4e6b60d84a3d31c66296a91230bba9cbe2e4390aa08a6a125539a58683834b950e421ac73308b871c872154114d422a64248240e11c9e8729436e036f81bae06f00fd781239123caca74e0538c2277909f7119d39211cbfa293814b407845cc7221ac0b94e45a72f8091f42ef235fd0d84a3d3033c033dc52d4868c068584e4c24cc7ebc094284811235396003c22e58dcbb42eac177686c249c3833dc4704a5aa3cb005ca1cb7219e01afe0bbb5c892891926ec33bc3f708cf6034c01ad0138c84e25cb201f9159ace44a51ae100210d605ca1c882d889c51b93b82002247d7142393e433c033bc0d983946467b01aa80d5c06c106cf02ab91776863045d7025580c508916468ba33dc0d3209c651a304e28200234580d300917448b2271909c4883a4329091f4344835fc99ec21f87256103f43462e46c0cf00689069701aa01ab40d9b12412245d138c8aae481aa195820027ee119ec067a068b01a60122e89164271211c10ca42e1c723c8b8b3cb1390f1c872e441202c1a310cf00d2e04e329b3c2714296814ac07845a0007c083c2292195d287ebe49540b8b0f09055047a5ae3040f088a671c7da73491b6e86de437021b701b7c06e1073381ce01cac1f4602e52e299c7b22e1c71ee8c2a454d33f25b1138db71c50dd7485902efd1bae8ddb4377277a90db80dbf0370839b81bfc07360863813a909d2b1dc1955040148728bbf9c70017296c4417299f941285091c891e424010f6861507d190fc88e4f4394a39590db80dbe03708375c0de006e00fd78e32d0b94cdd6114c510e0f80b8c21c6181728490cb8c405278f8f93548401987604008c870cef85c58e28c123eb89d024ca64383464247d715e049943462346d0cf00cf6068381a240cf404685af4b58a848fae29c1776a6bf4361212a419ee0d0b6b15091f44ab012b1af0c213c57b42eac11ec915e123e895a025526bf8865040082513840983884e9862d0b5782a822efd195c8c5b06ef2377d0de086f2436e036ec1b7c06e1072d8399c0e1c070a039d0431c194e864005f9031ec14360c2b4334a301c1536292a14b4138218541d8218543a1e15be1fa60aa085341e170550429a07a4826501324871c2ea865f42d7db05ce1b865742efd195c8c6b031b0654838a21c590db80dbf0737039ac218e0caa4655a3238ca0c1900517c19e06bbc2c782ca419591afe86c14361219e019ec0cf706c38369c1b3e105e064fa33783184cc6c65f413a509b204d831ef0e67599f0e6b885706c0821a0416832b232f90da88dab433c033d81b360d8a08b48a8080c62a6e64d8506565bb2a29380aa8052e052d014a414ae37e8465b032bc70468b8e043f8e0c10c18d4a608008bbe59ac01779661c86c244bb825e8178c0cf719a98a5a91a16863a7040e0661f8c8c2a0f49381d461501e45c0e43c2c17160baa1bd88bbb820021541177c8b8b19ac0654017540bbb46bfa1b010d8286c25bd8a19e019e60cf6067b825dc12f4040605e302f281e16878a434101a400d900d0b19a98307c1e1c86304318a1504142e04c81a95818646ee6d62a114e046844a521a1119e61a42187c6602177e8bde05ef83abdbdacdf990974da4a6f7a8b8e043f8df45b49412411bbc0deb04b384a18248215411bbc0e1b0250a2a68293437e91bfc86dc06df839b81cd610c7194d040045df219590f34040405e309ea00bbcb52906bfa1b010b088678067981b500d620cbe59880ade8517a733c32a42ef96f548bca6d2516230f9fa1140234430e86318317e1dd4cfce177c8c5f45fd063186bfa1b090cf00cf706778342c276ed5220800855045df219591716376d19ac065400bbc8d7f436021b050d8486780679833d819ee0d87036a01a400db006c80685832f932b40bcf460f825dc12f4074103af03c7c1e168f1743c521e450c62b3380615018641e1c8a170264015046ee60468444f827cd1c0c8e07436e036ec1b6e0dfb0fe0133884358243809d4894a46fda227ccb8c2ef90cac85e60633818d00bbc8d7f5b4a34c2820022ef96d3484ba04bb812f012f4097b03a081d781e360f1f03cb01e600f340f36020302f181794374c443f026fd0d308cf6036092199ba18f0b8275237e91bf686dc06dd81c241c2e050e6869091f42a822e2c66b0195019a983c39142e373202ef21b050d848cf6067b834581a162a5d122f091f432b221ac10fe079142ef235fd0d8086c14361236190cf00cf3067b033dc19f4068206ab035dc0d9806d4036d01a400d480d96036901b600d900da706858357c6df88caf05d50dc210aa204a404672d4ac0c608ce646438c1f832b22ab90ce20cdf03182317d183e861e464f2229c129484710c7904014248215410cac8cbe4335029fc155c85461b67018c50c60b310030c83358188e0f26428901e290a6204c802a0830a8341604ea4250a37e91bf686fe436e036ec1b7c0db70380039b81c0e07110863827cd13dc8ac6422c0276912bc041644d719ca83040307d6d840c5f43362dab50c9805d40627816c448ae88fa152f0550432b2186419ac0512064f21e290c880531026401504152e84ea427d037e91bf686dc06dd81c001c0e09da13dd05504317018a10cd884fa027f02a380c7208ce478ba1e29113e0a5f02640150409d49c7246fd286744ed4da5890cc21f9b46c22980a7c13d21afeb687433c033bc9dbcda35276e8cef433c035fc90cc2e2daaec100108d0b58a4228010a040bc1001123e8d7f4360a1b090cf00cf6067b833bc1a2c0d0b02342d62908a00946040ba10a024441001123e89bb060d0305822d28d874362236290d8c86780679833d819f40d070344834b81ab40d7f06cd81b441b5e0d5706cd0346c1b56067c05af0d62908d08896045b8227c6c10af3c0dd384780092204a20228025180948081745dd2212808500429045d02e9c6c8605b86c590a56052d010050aa086564fd587e9418ee077a477b23bdd082c8baa0285019000a8204210210032f90a34866c438621865aafc1959195c8aae4244026fd0a8c06720260832f9152e86280335028d818be86190fd581de91dec878043c0ad02015be360d02c4215f04ed08c5705a7019a50b3493b81cdd0e2a4d5a1b6f856f8588875ba296935741001123eb5ec46bfa1b050d848678067b033dc19de068c06c3834581a16049948b482d786b148468425481170102e88361af70b3586bda3bce3f4a7f02171612266bba35e545af1219820022459122e842863c11fa50fe004a10779c2f9c62fcd629122c93881a150bab3901091f48b4a361d1b148678067b0341c1a36049945af0247d6b1484ac32eb040142482154112dc3567430703068183c07e4074f81f301f560fc703c901f881f340791076d045a51b0e86c446c521b190cf00cf3067b033e80d000d0703448349c1a5c0d5a06bf81b441b5e0d2606ab8346c1b56067c1ac383bfd14d4358f452b014a01ef68f8a59e388fe416bc11e0179e011a15d2808ef0fd782469085c0481020b21285105c04a2115d0b5e08f00bcf00f58b02a0fc10b5e119f09bf49e28511852d0247d6b02347e5ab6212a48d9c247d0922356d4200219596ade0aae4339032f92374847002388850c102e866c4f8b830e8131e26fe123e894723750b8b0bb9091f5a3f22eac32cc84aa236734ad45af0d5041d3e0fab03c883b681716d57a21d627ce6aac85de46bfa1b090cf00cf706778342daa444638119e846842ef235fd45b40400448fa35fd0d828678067b01a301a2cd516119e846850ac32fc881da12a408b831e009130400448fa306c0c180b8e1a9ba203c0810044a03ac349f82002247d69b034e01a96210240814046a046b01225668685ca69cad4a60c4c0c4e08c30400448fa2ef90cacb4fa4248824980bbc8d7f436021b050d8486780679833d819ee0cef0341034fc0da806b1036901b601a2c06b406858233d08d0b2f342280229c128c04a4025e025e8080c0ade048ba16090aa40a570577831dc08c289ff4627018b8e924d3e11e34d2ba0800891f42ef235fd0d8086c14361219e019e60cf6067b81a301a1e0d16068581265119e846845d5b4df820022ef90ac80aca13d405828795b490825489afd09128a57041b08e782ce217498fa0bbb85df21959179605e60633818d01dd6d3120d8086c249c3833cc19ee0d9606858367c0c3c08cf462fa638008bc18a26984177a0b642daa123e8d7f4360a1b090cf00cf6067b833bc0d180d7b068b0342c119e8468597e040fd11ec04ac16f50550429a1f808c87a1729a5383d191e960f0b03d0816b9a414154169408f3703ea01fc80f088a6769290b5e693d2e4f42e5349a03bc01df869043bfe0aa08a671a46212e81e3607980fd29cd2848fa2518094814520fb407e2482da45410b94d2250f2034820f251cd25a4283f1c1f347e9669048f9607dd1fa590b92361d0cf00d7f22e10c1a060b030780fc80e9f03c883b69720c2efd195c85f002f8818c818d60636063781d640eec0eef079b03e9c0fbc0fdf1a0e0d10d16bc050904b70247d68940fca460f085c90f4c8d8746c521b190ca88678067b033e81cce8d0703448346c0cf806dc06db873481e148b8e19b2ad118c07cd0bc1e14b43c1a22343b82342cbf141ac4e3490cc25b816bc3431078521424686cb43a452d0d0e43d34d0e168547f020f4c8b8b63bb0fca45c7330e82a821504099028be0a12342e5a15128487e52d0a40f4c9cd24e7e0db782a82d07514ac07c1432a21cd11b760e1718d981ec10a8208ef0a312fbe62430a4e02a8229a80a600f0a43e4212d816bc0b8b047d326f82d4a2e9c5dd431fc1336062017ef1faf66eb0cae433403ab81d5ed00a16be1ba70f030cae4667819a01d5c077417390fcf82a82cf885dfc100509208550444d011381d0e8e8f47452285c0990054138e5096e672b055045dfa15880ac01faf46ef21bc10db80dbe06fd0399c0e5204ea4274a32a963b832ae67ae85620fd7a37790de086f2436e036f80dc20e670394b36899c10431c66de337905dfa375c1cce33754655a1bc10de48c7f031f036f80dc2072946d506de4886b36f83eb23efc0f44888e0200a1241177e8ace056783a780ed80f9703eb21f701f76041105ed01e891ef4b337058b21c510e2c8e2e436e036fc0dc20dde037d039b81bb60e6b06ff87ebc218e048e448f232ad11d405160250a12048af43f19111c1e920ec0888e1db707a644470fca85dfa32b90c2c0c2e0617818600cd005e805eb8331c1f9eb3871e9506dc073710c787e3a56a516be0fd74c71186a873721ce10e7486dc06df01b841bae06de03793375836e037781c9e33670200a1241091c891e423b023a89dcc2efd1b6e86e0436e01b841cce0e5619688cab837721b85969c361d1b148678067b035fc1a36655e177c8bfa30f70f9e58da07ce8477023aca5accd4c24cc34ed19e606c00bbd0c3a0cd907200b65053e045304f2848fac9bd11ec0499429f017790d8086c14679833d81a760d1602792251848bc65006c3c14f8114c046848b584f2836e036fc1b6e0dfe26710bff03000b7b861d17d285cb0efe85cb0ef385cb073e85cb0eb79998091f8625015e82d0c12a40954222e119f040049de0411509c2883708d104004ef124ef0650a9ede0aa08cae46fd21bf90db80dbe073701c44218e8fb6177c86564318a18c10c340cd602ef22f3d0d828bff067b330f830e293d86d3864e82ef265401afe86c14318219e019ec0d87035a32ed82e50172077fc1001123e84684467ac84465f832f609330400448fa1140128c0817421404898254822b9106c12260800891f422802518102e847c0913119e20f5109511fd0b07830002ffc5bbc42f439c410050920841404150236811b6046e046f024e81276049e077503bbc1034081f049b024dc6598177a0b088bee0c630bbf4ef5218f818fe8daa0aa08aba02b03214820021541177c8d7f436021b050d84937f033c033cc19ec0cf703b1234ac1b0e06d4034a01a600d680d0b06cf818c50c60b2a2430d02f3d18960601188783b1d1db6850a19518c9f00eb884685941230a80ec084e1441b9045994a055082a822ef90cac8cbe4627018901d8eb0de428502fbc17dc0584076daca310b94075c452b829681d94876042a0830a99364100164f8075c4467aca09185407604270a14a0085226ae0aa0b26c591f015040ec08a561d950550452b829681d94876042a0830a991cc1800583c19590da8192942a50cbe8cb7855090ac0916833c01a3024cc1541177e8bb618d981d89643eb24842e501d710a520a57052d01d991d948760450b81320145c8e16470ba1b701b760e4f0737037bc1bf60710039a0431c097209ce456321364148e05f2463f8ca682a82c8e40eb8b21842b00285c12348760429408fe43b342238395eb0eb51fc8132189b41541176c048602948295c14b40766476521d8109900a170517238591c2e86dc06dd839b81bde0dfb038801cd0218e04b904e7232a9148e2b1a63e6320e45c5815410eb8b217450b8c85172641d815f7c2f351dbd055042b1015698dfc247d114e22e30933091f42a82c77c1db685de46bfa1b050d84a7b7033c033d819ee07604346034581a160a170467a11a163ee8917448b2251891b41d7160888adf5ff104ac119f0b8718ef83b6d0b92075c42ef210011afe86c14361219e019ec0cf70677834581a16091748da011a1106c205e6240b13261cf27b70bbd0bf6392306dc1c2d314303b0229580a500eca43b32c71c395eb1c90224240e11c9e8728436e036ec1c2c070e63830dca58e28dcb86eba1bb10db80dbb070d8385c149686510a31315b03b12c6cd10d61caf46eba1b701c9e31a551b9ab11d8a742b7d3b8c1001123e91e018c6045e10da88dab46d7219e019ec0cfa0683819e81a3c475608008bbe58c201d8162fe23730e57a21ac111c11e0076dac6300c628630481a845e1186e06d445e7a19e00c000d0703580359862222c1a0800891f46cda1b410cf00cfa067781a308fa447a110d604400e57ab12876dc7d191c9e8728436e036ec1bae0e160387072bd10d604e404e581490145c07664765214f062d2063048ce8311c43383b1e123e8d9b46cfa1b410cf00cf7067d01a301abc06860557211a1151e08a6093309db182583b6d6258b134076f2c538605407604fa32393d0db80dd76247314303b0229581d948640028c2385d1b760dcb037601120e57c7d191c9e8728436e036ec1bae0e160387072bd09c809cb0292028b80ecc8a4f1d95313202e230e782002366d615a8678021e021bc88ecc290624c0760579a811005f7c3b7a61d2859111b9872bd10d605c405df2c42d0bc0310f420021b391b3c86d04679833d819f406b1035a01a180b088468420e0ade85df218c10c0027a8160f0400587d2366d1b3c86d0433c033d819f40cef035a01a180b088b074467a11a10838042a102f0631431826438177c865646c381b50179e8bee030d01611197c86b4433825d2821e18018e57a40bc2754c36076f446346cfc19590c6286304caa8187061bc8624065f29478cb4c2ef90cac8bcf53612361d0ce064fa177c8bbf51b9872bd10d630ad0318a18c132aa0619030e0311c23180ec7585a2271c099430bd436e01c181c9e0a0a42f9222dc0bf808cf57270bcf85db01c480e420e4a0733815d819568b6b463d8ba697fda36ec60ea8e4f436e01b981c0cbfe60800891f46cda1b410cf00cfa067781a300d0cbd225f860760584608dcc395eb05a183721b700e000e1b07278c1d51b760dce07038385c116c0a2e027b23b2913b48a4f03b32135829242efd46e61caf582d0c1b90db80e1b07278c1d51b760e170396028b81d948a4f03b3214911496860602f92188015ce0c7e17ef0bbf46fd81cd0139c8cab465521818cf8c2efd195c8dfa070b0399c139c8a2e0655a32a90c0c0eca463d831f80be48a4f0394a1d991b7c0c8f039c066985dfa1320138e04ca07652293c0ecc8524470da1c390db80dbb073381ca047dc32aa60400ede456f8c0c46088076057e1af3585dfa2238395e8dd743762376d0db80dbb06df8393c0e440dfe038b02db909d484e9458b22fd8181c17ca6052302a03b02424d111c0e4f48501caf84ddaf35881c230a81c9e8760436e029580e420eca43200b6e82c88bf256028903846150393d0ec086dc052b038581d9486400a31300f0e57a21ac111c2fbe0ec10dd7437621b701b760e4f06e70381c212608b603b02bd395f7c867809de2366c0c628630430c830d858a0acea1b9c0e07045b09f385dfa32b918b60bb60447072bd1bae86ec46ed2376d0db80dbb06df036fc1b9e0700071781c700e480e4e0727837381c0e0e5f071d837f80e2c0b1f045b013a909d284ca02f9272a80c0c0c0e06050119013b40b86058ba13e10b60862245aba32fc2ed4774851748dcc395e886b044701d815f7c8a560765219000a309ccf1957065653db8bd394fa0067816278a8080c628630461b018704b009b0a08028bbf425f025f812fe0ebe03c701e401e4e8f2e03cc8206c5f1c2f9f48b4a362919ec2f46468d918485df219595f0891844ca221a311a368d1e433c033d819f40d9b06c5036b80c628c36030e117282a822ae80ac004b80fd7a37790db806e60703022d827b42ef90cacaf6e444f8bd390cf00d0706cd811a10c62863049de230d80c38067a433e233d819f40dab036311728318a76885954bdad1b3686785e9d049042a8232b90c628630430c830d80c380c4708c604a150f128e064705214280db80dbf06ef01c181cdc0dea050322abc0a9c0a9e0250a19a511d605d2129f0400448fa33bc0d1813bc13e8011a15e6e233e22d28d8746c521b190cf00cf6067d0341c1a36067c02002247d35321de2423427e8c114e454a0802855045df22efd0b2205ca166aa1820183c0c1a060b0b9c85e2084be04bf83af80f20079245e7a2b7c1b0e86c6572fa19e019f404b4055d015803f5e8d07033e03779277806dc023423818113e13da08008401448fa12410aa08bbe45dfa19595d3c88da046d823780ed00ed707730207c1db6ae4c45e7a2b7c14d42373025a015880ab40aba02b00361d0d888d8a46c5a1b19123686780679833d819ee0cfa043589edc374e0d070697035680d600d9b06ab836681a360d3706d5835e80cf8077042342233d15b609d602d882d7c113e08b707f5a3fb90fec8fff07ff01ff81ff60ffa03fe03fdc5d400499422801290128c0bba42ef2205d155c8fe645d382dd8085208ba033903fbd1fce89bf454ba3b1d197c862803fc21304146c066a062fa3fc90c320ff343fd027cd1fec07f4470323fa90a0206dc15f921819382c8b1048fc4a115b34154114d41fa5174a07ebc5cbeae8b456f825a812d6b9061bbc86f0437921b701b7c06e1073381ca40e74b8a608008401448fa2ef95cbead88456f815d010d60fab020b24e34179e884a06c3a1b195caa8678067d0341c0cf808cf440ba11404588b906177e8cae45ef81858185c0c2f030c03ba80fa20fba07ed817a017ae0cc707e3a56a516be096e0dd38fd785df2b93012dc2e44444f8b9550f200bcf46c3a6a648ccc2ef95b10886b166b03eac179e846846c3a19e0683c100509208550420a0236811b60a6a11b9891a84b7016e171ecb3596c442ef91f56103b49ef0bcf82482b7785c0486dc06eb837981c0c0e671652812851bbe86f04379236ec1b7c06e1037481ca40e742e2602a822efd14d48dde0802855045df22efd195c84be04bf81e380f200f2e020804a15179e8a6a0863818841b0e86c446c5232a90cd286780679833d8191e0d0706ad0366c1b340d1b06d58242c091c886b0dd38b7dc467c12411bbc071e0250a16c811d605d11652a2dad0de88dbe1c8d091f4248219591bcc0e0607338b294250a84a1430c81bc918be86e115a3a1ce8195e10c70314232ad09fc045e032002ab909328a7a1e2d04004200a247d0920855045df22efd0cac84a8024d0b625097c097e04bf81e380f200792479702f6c179e8a6a06c3a1b111b1486c6433c033cc19ec0cfa0683835681afe0d9b06cd0346c1b56067c024ca2ee93a220baa065f229fc155cada24435811a1119e8450045b8205d1174078943140142818be90a7430c81b701c0c4a161e548b5f02c621c511c548716436e036ec1b7e073207370381c1bb60e6b086384a15091c8caa430c81204192c8c5f43c6219b8151c18a25b0c05504535240584358b5fc5aaeacd603e603eac0fc46e9e123e849042a822ef90a8c0aaf02ac01564153e054e02588b588250807cc07d581f88179ea37306c3a362912348678067b023bc1ab40d1b07bda2ab914f41266195c8db7436f21b701b7c0e06038081ce013b40669431084f88200a124159ec848c021701204096404b0166b010010802891f42a822ef90cac8cae43e603eac0fc287e205e7a4e343f4a0d874362236290d8c8416433c033cc19ec0cfa0417010841a0e0d5a06cd836681a360dab033e0205d207684684467a129011740aae45dd217794fb20f6a4339032f90c50066a062fa18645a2086dc07030399c5a0a89f34394a2aec1b7c07380334a67c018aea2fa177e8cae4383039b80e7810c70334a315c4ec68a0a43030ceb82a822efd1c0c0e6704f9a2aec19548cab463f017c90c0c06040cf822829213e39be0800840142a822ef959ac0fab05e7a29a81b0e8d8a436328dcc3f4a0678067b033e81234a795067d81ac01a36067c046f823bc082c8adb081da3ded1094081742280131041f4b3242a84154152f8a98b15a822bfc15be2b5a164ca3b5c0f200fba1664229a8fd5c15412ab02cb342b107ebd1bbc86f0436e036f80e280e670394acba85d7022f82d142efd20700b164655a32a918fc0c0b0be5049053812901520708e4f4394a1b701b7c0dd7037802479091c88eb212f0a9f0cd305504543823ad64ec1959197c861e436a219e0365417444a7c1689177490ea0d75096e020021005123e849042a822ef90cacac39420a0236811b60eea040f8b11910d6138d13e8011a1119e889f045b8b13c0c628630430c8311c177484ac02d0019c04dcc29a5466b8335853a085fc15012180418960bff033c013891d8e8682034601a841a960d560697a1a610a140461424ca33cc19ec042804a301a904a908546054ba29a8146c051e562509cc10a18891a46dd828a915740e07026089f386cda36790cf00cf60677aa1d86eba1b701c9e103846e71558048da375d1bb686dc06df8393c0e2c2c3a45af81dc14f6e533a20701632123e855045df2af110cf00d070697035fc1b360631431821864188e2bc944358afb82778886e0679219e90cf88cf3067b033e81a0c0d1b06d581b18568e95f5030d0952117748bcf559d225680bf80c4b02608126508c204a204672227c57ee2c0a05352c0385dfa32b9185e0618066383f5d16be4f86177eabfd436e0393c0be48c26480b049046eb812394e04a405424026d082a822ae80ac01faf541909f38657239b80e7871e221327ebe08028bbf425f025f812fe091f42a822ef92778886e0679219e90cf88cf3067b033e81a0c0dab0363057d4568ea548430d02ee90a8c095a05e7a312c0f128461028502819119c8706444f81b701c0c27be177caa0204e32a79817dea62608008401448fa1541177e8cef034601a841a960d5606c38ae6d097c097e04bf89edc277827d00ef1211a1116e089f05dd212b0093284a202280205d085208ba027121e250d30850a0853a33d80db80d9e0703018c50c3227be2778138d13e801001123e86564ef1211a1116e1a00044f82ee9174e04ac024ca128808a004a404a30205d10940429045d010a009c48d2f434c233cc19ec06a406cb01ab81b3c0aae4318a18c10a8c0672030c89b980c3c8c4714e822a5d0b7005ba066b017f0146c051e4286228a909829da208028bbf45af816250b18857c057d017c9082c85fa022c10bc85af8589832b21f240cb4065c04b7074011ab4a1c0433c09e592994a9045546aa301552018c50c6086190623817115a2c1959565232fa0f980fc703c903b6c12dc2b271598a186856744ef219ec0d1b09330bbe4677a19f10cf00cfa069701b1809c08601179f065653cb219e056520cbe46d5a33d80cf44ef20cac867032eb040045df219590982041905f78ac6c0c3c86ca433c0361c0da845ca08008bbe432b232bc19ae2b0805dd235fd0cf00cef06bb835ec1b0e081742d882f3d109e042605ff8b7e848fa1541174e2ae4455d015803f5e8dde4378a4ef110dc06dc06df833bd19e4867a433e238180e0406780679833d819f409f344f72341c1a0c0dab12a421b18113e09da4afa82568119c84fa08c30bbe4aac06a60179e85fc06250312c0fc2a7d907b529e5c123e8d0706ad02ab90a8c095a02dc04ef110dc0cf2433d233cc19ec0d0606ab8346c08c20a97424ca2339146c04a2044f8aaf51bae86dc1555a23b8811c10050920891e4247223b8555686dc1556812851bbe8dbb037483838121688c604330a0a8463812014004100509208db706ef037ac082ca426094327971b372a3d151801001123e855045df21959271a27d01528018c50c60861906238a9710bf805e01501218040c480c4a05ff8312c0c0006780271233bc0cfc068c03508352c1aac0d2f434c233cc19ec06900352036580d5c061e432d0335819ae1184055722ee90a8c095a054ba16e00b880b76024ca28d80a3c87920286229a854bc0a2a44a5213040988089f040ba212810b488b74ec7091f44a3046885df2a79853128bef04e3234b90cf0068c151aa25a812d605c420770d9b46cf219e019ec0cef034601a60138c84e2535a225a812d6103b54ce8a8f12e6421ac547a2a3142e2079282e20edb86cda36790cf00cf6067781a600d68a6360cac86314318296013734a8bd0b883eae177c938d13e80a7e10bf805e013d38a7f454048678067781a081aac0d87036a0a8691b3c8cf6034c027194d68138a123e855045df218c1535a95f50623818900c020c4b05dd213890d308cf612a42151812b40a97451b0233d14d408b70230a212941842ef91a5c0d9b02712180431842ef9230899444346218053d0ca7985312896e032b2a6b51b368d9e433c033d819de0d6a129921a600d68058e032e027195372138a0cac8caf032d0a7400c628d9b4367236790cf00cf3067b033bc0d180d5606c381a400d30118404e3213894aae85514d7b0bbe432b2186819ae0bcf46c3a1b111b1486c6433c033cc19ec0cfa068f834b81ab40d57068d819f0138c84e248c209af4557410010aa08bbe42f00262813162983040ba3ded08520532104026a685df219590c62863054d2a17804dcc86714b55065650e00a6250c3c9d00031201b294a3c32fa08008bbe46cda36790cf00cf6067781a300d3006b4081da72d509c48c0604d38a350819c72d55306138a0fb4a5fa0b881f8a177c8bcf52e60361d0c6286784f7f040045df2262c0bf0116f102f096e13db905b848fa195952ec85cc03ed09edc5dbc1001177ca8d914a0a2b280acc07c90407017880bc8096e14b129688360286f83614177932a006c04318a33cc1b2c187a123e865646578177932a00d7f4360a36190c628630433c033d819f40cd7066b01a201af606cc06d30369c1abe065005572a51112b405d4031422a3811fe0c8b16f70b7742de228e8645c19595212865a1491a93c8ca80631820022ef90bbc995006bfa1b05271a86314318219e019ec061a0677835dc1af60d87034c02f3d0b62060105ff8180043a0081742130b7b820022ef9328891844ca801a311a348d1b4318a19e019e60cf6030d034b80d7c067a035e03628179e85b1030082ffc0c000b7b50e8064d02714195951c428fc4ca2246110d188d1e433c033e81afe0dae065f219c05dbc64380cac86b206bb835ec1b0e06d402d8832f9177c865642ef265400d8286314318257d419ec0670066f018900d300bcf45f7885d415ec2dde123e8656429b029b812dc0aae46afa33e81b0c177a51a428c6506d05844583a10b0083c205e4552100208008bbe42b202b280f92058146b321ad10cf00cf6034601b04ca544e35087ca30a15bc1606271a177a08008d7f49c6a19e1418c20b808b0040045df215d011dc28a044bb812f01d74079a05e501e214e60a70546dd81b701b740dd7048f221ac250809bf43c8a1a61183c096e067b09a990d827e060920855045dfaa2390ee80776076329cc14e0a8dbb036e0377c1c0e072203940375c0be484ce50710bbf542703dc81edc0f7303dc01ec81ece07b15436238191c0e86dc06dd836dc1c9e06ec02f92247917cc086b0942044541ed48c1e04b709f4009c488cf4697219e019de068c0c70283085dfaa0c14e040f6a542f817c91c9e86dc06eb8247910d6138d04b71f8182a8213380c400c7e04f9a4a15157609da438021c050db80dbe06eb81c841cce0e3f140527958200a2efd4e60a70546dd81b701bbe0e07039101ca01bae2792048f21084507c283c0be50bbf541a0cae824821541177e85e9031009ddc4f9c25b82ef412b024cc31ac18dc2dba4ec8377a0874447608028bbf540021b701b6e0dde037d01c000e0c071e0727839b8082c9faf026e0a01c1ee607b807b5a3d3913b405f2486381160099c0aea031004a151c0e870446dd836f80dd80734072309e5511dc0c7e0653a2db90b8416ca0aa08bbf465729c151416850a030c04ec82a82375c1c0c0e1f038a01c841cb60e6713e7215804fd2a7df53f783dc81e76852804b727e282a8214281ebe0f3a4294025b93f3415410f62850a0f51055053f1214281eac9f861ece044009c6917082a829d5c4fb2a7d153eb014287b5c15411ed4850a0f59055053e8a14280f7027be0f6d0f5e4e050d074857923593da83dc81ee607b8076303d9c1e768f6b43db21ec50a50096e13db89ef822e03daa0d94187a4e048b5f056f87eac3f5e911e0b1910bd20710d7f53cb938d8200a9cc11b760dba06ef81ca01cde04164fd789e484f308aff13cfa7878fdc86b4832b219684380096e3a010a56029407ba833c034b827142efd195c8c5b0635818d80bd20c2b0ca927574f0f0678067793bc8200a12390840246a08028bbf4657218580c300fcf47af2469808b0091e421089ef82a822efd0be490c7056329de41eb48aea0477031f81234a72e4653a17085b7412410aa08a870250a23b815d6091a4241272e85af858c824821541195c8a7607b321ea9250a850a4ecb05505394229a93b1c9c150db8381a177e8cae53ab89d15185e061802f40331c1f9e8fd747e3a2d7cad4c15411fb487e947b9a3f290f60850a05af82b7c4e0aa730436e036ec1bae071406dd0377c25084e9a0802855045dfa9c180f5887e047b5214284e0a86dc039089cc11b760dba071f01ca0082c85b202f9223b80ae89ca61bec0e0e4e070bbf471f01ca00b6405f2463f0b6e8248215411dec877a428509c150db80e0604f9a2ae84e240a0a426e237d91bee86fc46dd836f81b7e0ddf037b03759384412411c1c8e0f4384236ec1b7c0dbf06ef81ba81bdc04a144850967937c2702837d01c1809b8282a08029fab1202a40e11c9e8e56436e01b841bae06e021ef0550455d015803f5e8dde46efa1bc50db80dbb06df838181bec0e0e0381027cc09b804ec02810f4e85df22fbc0c3409c65299219e069741001177c897705e5027191a5c8698433c033d80d980d0a036082ee94da284fe119f05d40c5110c3207104004346234691a3686780679833d80d120d57033d07c5c102e883a23750bbe48c40656867b0d8a848b2855c5ddc1001123e8bba44ad012653e2e0817441d020dc4a54100108d088cf441ba333873701cd0e63c1001123e846a046b0122075bc123921ea0906082d0400448fa2ef90caca6474537099904cf68d9b46cf2367d4b988678067b033dc178c0cef06ab035dc1af60da6034c01b08138c84e2482d8262c102e84d10269010b010ac2682466f819c80b622dfa123e8a9744ad092350b620b8a06458b7e85df219590c628630433888c804974905b067981b101b540cbe430d01779179e8741078d83c7c0f2c0798079b017103f561e4608008656456381d381f2c0fb607dd01f78101c26550318219c4464005de42e2260f848fa366d1b3c86d0433c033d819f40682034c01a1809c488cf44ab813f0230c1001177c865652bf232dc0cb8066e0657896a90b222628481aa30ec1b3686ce46cf2367d0cf00cf3067b033dc0d70069806af02719155c897704ef047450ac80acb1655040045df29769158e0564056502f380e9c0f9607db03ee80fbc080a0407017881eaca5de04e3213890982260e46cf233d80d6810330fd58fab8248215410cac8cae4318a18c10c320cde0338031381ece850a12e8a33d81a54069606a701ad0131e89ab481983ead1116128446dba1b790db80dbe03730375c1c0c06f0039c07ebc0cd2854404f9a227c116c846842530342d12348cf704798357814768a1f155d0656434c233d80d82966e0caca5c212e6018c10ce025d004e321a6119ec06c11775040045df225dc271a2eea08008bbe46cda36790cf00cf606c381a60179e8977138d091f45df230d80c628d9b4367236791b3e86780679833d819ee0d6a035481ae00d300d5e058f02719155c85f804c502ca909481502177ca59a12d222f18271a0baa1775040045df219594a4ea49d04bb827190d308cf606cf258182002247d177c880a02f1092744b0486ce46cf2367d0da08cf3067b033dc19f40681034c035780d0c09c64557211a1094809de115d06564318219c05dd422b8234410010caca51d12a1a19640cb42548467b01a601b1409c64271225d84aae880a12b2018c50c608cd70557235691abc8678067b81b301a1694320d9c8d9f4368233cc19ee0cfa0340835780d0c0aae4234229f814fe22ba123e8bbe45e7a4e340c34063146cda367d0cf00cf7034603578155c8a7f089f8bba832b21ab81b3c0aae466b863185df219594a4a253c478d03cac178c9482177c938d082d8949d4a64867806970366c138c8bef0c630bbe432b2361c0da80cbe4e802804d0d5c8bef067b01a604e342ef92160920a177c865643e481f680bc40cbe5241219e036a419594a0e24fa43e481f684a140cbe436a236a90cf00cf30683834b81b360d9a0271218c10c5089fb119f061c0318a7688e8241001177c865644bb83c681e5609c6469721a610cf00cf6036a0367926f42ef9271a105b127382f3d186c063146cda1b391b3c86780679833d81ad406b8034c02c78138c85f8164f065646c3a36290cf00cf606ad0366c1b561d000bed063185df21959179605e603190319c0c680cba065d81d680fa80fbe03f801fc80bc20bc7032c032d8496224bc081fa1a311a3486780679834b81ade0d9b125d0271909c486305152a482925ba8c8125ac36681a5e06ce462f24b4124e892a82ef48bdc450688a72333091f424882eac4954248d05dda92a124ec17103f561f920800a45745dda23ec1afea362433c033bc4586205e0984053c0a2506c04361286a50df415410ac4055a0fd7a37791bbe86f0436e036ec1b7c0e67038701c29245c247d4640921e0c920a4b4653a190050dc25685ddc8f700fd0a4054304247a8697035680d940d9b04e322ab90c6289df0c3d040142482919d3f2407e4481c2393d0e528e56436e036f80dc20dd7037801b80123c848e4477023ac9dcc1fb148ac07e445af840e11c9e8729472b21b701b7c06e106eb81c500de006e0056f93a68ff00bbb82002247d0b88243345d582eed1afe86c04361236190cf00cf3067b833e81a560d3f06bd81b301b2c0d9f06af82de916ee86314318212a808fc08570254818790c508aae50d4813b8135427fa321c0cef0346035ec0d98103f5211a375d0db80e4f0fa303d2d4848177a0900046212cf232043730400448f2123911be08ef047981f0116f68a7a057982899102e86a446a5233cc19ec0d5b06b381b380d3c0d970557216110c628630420f010700c3c862844fb04f28200a1241177e9fa511b982479091c88ee04758105909008e0615e6205e177e8dd7437721b700dc20e4f073701cd8218e0caa488e019202f942b190a8819a6189e08bf0467a341d0cf065260d188d1b433c033d81a0e067a0200211a1119e88bb2411059111de28f61175c8e1647a82252430408e810f4415451e8c35fd43261b0a299c8d7f436021b090cf00cf3067b833bc0d480d0b11df824791baea373436e0393c3e8c21ee1e9708df0477828983e0410010802a368430408e18474285510fd28784446e607c0448f2237c11dc0a26420b2351d1a94884a033c033d819de068c03488205d207e88aa1295238f4200a7e943c22237303e022479091c8a7a0477023cc207e8416468d2241819e60f8f43530a3b85572356d19e606a40f0888dcc0f80891e446f8a2685d582ee90d848cf70685a2e38250a37790de086f2436e036f80dc20e67039481ce8218e0cab463f031ed1b542efd1bae86ee4ef521b700dc20c7e063d8393c3f5017ca19e6366a4628891f51a2a124446bc22b646c328c8019f40d5f155d22ba11ad219e01afe8ada08008cef036608ad90d8086c14361233cc19ec0cf7035481a601b3e054044e3213890c6084c403142134440bc13450e0c1001456a85511190017790b882332081fa1a311a368678067b0341c1a5c067a0fd18233d09c48429102f04004453811a11a0e86844685219e019e60cf606b501a400d6206b8034c02c78129498e5441d09c686bfa1b050d848678067b033dc0d98069806cf813890c6089fa0c510f4b517588ad50aa222f710e301f01460a103f4346219e01a0e0d2706a387e8d17f4229c45fa04684342233cc0d2806a4026305128239022a8144c894a46a5233d8348c30ec206a8d9b4367219e019e6068c06b501ae0207e8b1e022b0b2b825408ba045743d7e09208550450b888e845b212860800891f4fd18233d0958045c05dd2205d1afe867819df0bbf4475824791bae86ee4fa2a1b700dc20c7e063d8393c0be49f463f51091f46af2357d19ee0cfa068583618119e84ac177522bb467981aa43f1609c6434c233d81a147e8e0d087e8e206a8d9f467b81b0817562eea45540f5f481aa366d1b3e8678067b81a301abc103f429f0aae84eda295821d1cb18200210784c7c17103f2410011a348d1b4347233cc19ec0cf706cd019e81adc0628458f01344102e841e041b85948200289b01e96a283433c0341c1a5c0d9b0467a7e8c09c4863044fd810a40c50881746cd233cc6794100119de068c06b5040fd163c08a7023421a111a148d0b4679833d819ee0694035c01a601abc059444e322ab9083c0a7a439b09bb112fa19e00d18103f4453811a11a168cf706af02ab914f421c60f810d0706870349c1a8e06a806ad011a13f460aae4453813180a8088e6144f055042ce085d118760f5f511003d2d142e223a0fd7888ec4484533a1a0e0d9b0467a1680318435fd1b0c8678067d01a301abe2214155d0bae446906f046df01b780e521cd20fa31a0b910f888c1112410010832131a117c0bba4200235fd0d848678067b81a481a16095b4467210989eec2ee90d848cf706859ce09106a33bd0cf48678067b0341c1ab40d7f06cd8346c155ca2130c6121e4207f091f45dd22eb80b40103f425208ce82002247d43e6849105d704ef043dc88be0683a1a111a148d0b433c033cc19ec0cf7034901aa40d300d5e04ada271909c48aae442b21c18850903890f5040fd0d18867806838100127781de24fd1915f90f424ef10c6c2ab91abe8cfa06c314ce853d01f0133b80cef02ea02ee90d8086c14679833d80d28069810ea83d2d0b94871a439aa1d050e884ef04e3413790c6c100109c4841909c10400440ba263d0bac23bc0c80090703249f708477819003f001f450e69091e8fc5881786ada357919e60cf706cb0367c0c3c18c61afe86c04361236190cf00cf3067b833e80d180d9606cf8357c207e86314557214f830f41b050d848d86467b033dc19f4069806cf8357c138c863144ef8aae836e0700839421ca51b760dbe070701c0409d8281a0a20150210ac205e0cf00cf703460342c207e88a708d10400448fa29e8094804684342234291a1686864679833d819ee0cfa034a01ae00d3006c20368027191774863044c7a2cec083c1652227c100212dc85c60cf01a3235562efa0800891f4fb7a804042ac84090205011a811ac04960497085690aa80b8b05df217790d809d2b4fcb2453919e605f4036c066c85c5812290bbc91401a2d091f45df284e5124c092710a122f18299c86c04fcb233cc14fe0690036901b600cd88c9710a18229c4a5411c463bc84dc177c94ce4e95a7e59229c8bea02fa029fce91c81dc426ca0262adf091f45df2195942528b9a07958416d229c86c04e95a33cc17d406b8164f0400448fa2ef942168977025e039fc1e340bc605e5053391afe86c14361219e019ec0cf7034601a600d900d0b06cf812650c62a10d064b8307d10fe738214b4087e137f091f432b2827d14d605360537029bc1d2e076803c701f281f3e07d107d3883e01e7e8a5a1009a42bccedc83c90a520aae46afa33e81b0c55be0f84a0ec10752361d0cf00d7f2adf060808a7156f907381ec9189e837e0aa0854c050b01358419e07cc45c70836c18be8d9f467b81b08ab7c2ef918940bcf43060655515ac114e06cf22eed19ec0b3e035a05818200a12410aa08bbe45dfa55bd0d8086c246c3274ad229c8cf3067b833e817cc0beb069d8367c1abe09e6062fa74010f528c47052b83dd90990054104e7237e90dfc86dc06df036dc0e0c0e1b0727839b80e221fc00505217c9218e0ac64324025780a4c8430335f091f45df21959410a14ce46bfa1b013a56914e4fcb219e019e605e005f5017d0195e068c034901ae03a4698f0424ca2c9d0aa217f102cf196682002247d0894044c103d156f832b21ae80da80cbe4313017585a3c2ef93a5685e0323f040042a82293840d8880f0204081bc0a683a1a39ee86b84e719d1082a82810c408a19db433c01a300d240d2b06a58361c1b4c205b102ca3c680f84a013052f8f3f82a8214c07c5c247d0aa0849945d7053390d848cf706cf818c518be8c4f031303128409485301e2f0550482f045a419160534391f055042980f87848fa15410a680a661018a3c681e56078a4ceda53390cf00d864fcb21a3019f40a7b024ca357ceff4808d080087c9040502038404c1d0445dd235bd175c0678200b06c0467981ae0e8242ef933b686780677880501e8e0f3f03cf253393f2c9d2b48a7229ec0c740bea3a4713e240231d0048b490e189c694ce85df21959179605e606330319c0c680cba065d81d601dd605e105e3832d83f7a1f92048fa7f2509227fc20802855045dfa285809d484e944d7826b8c7bc15411c9e9a35436e033b8e3a417501716156f4ca8035fd0d828631433c033d81af606c805bd2307d11f40a5a0fef0f8f86bfa7e305bd428d8123e8b8b0ab7a65401afe86c146c32317d0cf00cf6067d0313c19de0d56068b0357c152e13e205572251c48bc55bd1afe86780346035ec207e8bae05c5823d85bd41005088c0444082d0b8f0297032791b4e8cf6036085de86fd237f90db80dbf06ef0376c3f5e1cb00943049049d0855082ea02e285ddc4a110dc09f983f4b0cae439b01ce8db2c15413f442efe08a411a21b6e86e04e6fa43750db806e1033b019181cce0e5633e506e1072b10388fc38656835d01b50396c16860ba805c4057787e0516ee8d7f433c0d7b84c3013102a04293c0a782aba1afe86c2433c033dc0da80d9f3a2505c427cf0bbf46dba1b790dc086dc06df01b841cce0738072b0431c3e8c0caa4e6fa32ad0c8c67c6399a246a3d729f6a42a82796014d47d66177c9f6545e5817980eb07d223eb29f5b4e8221ae119e606c00367017790c6285803eaf1f4e473f9f0683bc01df8f84c1001177c85640565074110d708cf306b3817102c141001123e9f484225073dd3e1a74423e309f363e131031177f0bbf46eba77a90db80c27030898f582002366d0da08678067d033bc0d0c0817445d88cf85df2195918ce063407759f308cb98d0b82ea0100117748d7f4361219e019ee0cef034601a481af60d0b02290205d0af01f1f0453903f848fa7c7109542dfa0800846004ada1098467c7c54a674134809a22a5e0d8086c24679833dc0d700d0b06cf879a062fc655515ac06ce48ad05968e9621830229c533a0800855045df219590974097704bd025ec0e820eba03af03c681e360f1f079581e580f30079a079b01010178c14ce46bfa1b010d8486780679833dc0d180692036a0343c1a7606a4035c01b480db00d0b06cf818c518be8608060d83078189e06260785a1e21197c8a160be903c393da079a220c0645a123e849042a82229c093284a805d707381117c086b0d058128509701eba42a90155012b6866c4479818e00b941dea091d05ca3ce70400448fa2ef90cac9e66440b025dc0978097b073f83ae81e340f1b079581e580f30079a079b01010080c0bc603c8a1de1299c8d7f436021b050d8486780679833d819ee068c034901b501a1e06a4035881ae00da406d8067f81a601a160d9f0318a317d0c100626065f255603d0204420f4127380e2c415b82cb41838172c1e7b42aa0295818ee19b2123e89bf4435879a1114e0466024ca2eb811cc1ce4063b81e290cd886400477815443bd4091b4479895b8595a1678467415413a0e86080ed8879593cbe8a6a0efd1e5a02a8229a80aa085341de70c1a0e962154114d41e12177c86564ee9a2f2c0c640c660633831a819740cbb03ac01d681dd60eee03ea01fc00fe405e105e3819600fc887844ef0a2e583c66886b02ea02ee91afe86c2433c033dc19de068c06859a8982002744519e60cf2068d034d81a7606a4035481ac40d701dfd081fa2eb817748d7f4360a1b091b0c8678067b033dc19f40d2b034c0342c1b3e0d5f062fa313c13ae1e0e040ba1180ef14190011de1dea123d040042010775c3c0c0596441b020bc106e780a0800841e020d020ec144e09bf42a0026ad151e2aba0800849042a8212883bc888aa02cb2107810760a2703e02190011de1dea048f2158812de0cab4ca304a186eba1bb90db806e1073701cd8869415b8114e165a2778233e3bb80c1f4364233d80d82533a299c86c1467b0369c1714327a080088ab0e48210782cb47744a6744e4870bc2ef90d8086c143612361919e60cf6067b833e80d700cff06858367c1abe1cf70e820317d3a001d2b460d02fa8164e8596458d8167808a404004e1b2233d1016110a1c5c86e11bff04004527015503b1288060403820283b421d2c456d053390d808cf3035c011482cb4456836742ef90cac8c67031a032e8197605e105e3876503a228cf3035c075a4e7dc326c0bbc995006bfa1b0118be86780679835ec0d701d6b39f70bbe432b2744519e60cf2068d034ec0d6206b806d501b6039ee1d040eaea319c0c680cba065d83bac0bc20bc702b702c9d325c867806bd875a519361950062fa2cec16742dde299c86c14361233d819ee06c806858367c183e8c5f44df01678467c10010802891f45df219593a588be6060d02fa80be80beb0593a19b0163614ce4361233dc1b3e0c5f462781898197c8a6b053783a5c1d9c076803c701f281f3e07d107d382498092807cc477d23cfd0f6489e6040ba223831e605c808042212839341916420b22b98e79c5339177c8d7f4361219e019ee0d8706cf9d0983360cbe8e8f82c9d0d708cf33a230656458d864b9299c8678036021b090da80cf3067b81b601b3e066c0e5b0c5f836014ce85df235bd0d70867806798361c0d9c0bcf46250c5f8318a61986cfc28fc52f41001177c856405658b27848fa19590a6c0a6e155d18f40ca904004593a1070595c39b8334c1001123e844a02260b2b862d82ed81bf486fe46ff237fd0db80dbe06df81b841bbc0e3b06ed838b80b604e9a14f6144618340cf303670631845f08cf8657236dd0dbc86dc06df0399c0e70066948639c708e670dfb8e3201541142c72860802888a04430416839a236ec70bc375d0ddc86dc0370839b80e6c10c7194f09b604831979832b272f8197c9096487806d482a40ce6832b2361d1b148678067b0366c1b56063043130cbe82002271909c0884e021f08178475891e8200a124111b408db048d875c85dfa375d1bb686dc06df8393c1bfc05f244d784e9826b04e982a8213a533948dfe4677031ecc86c2efd1b6e86e0486ea1b700dc20dfa072b013a50c0c17ca1156279e080085504527014c01e7c8a8f023d028f912b6842909a90bbe45e7a307d1b0e86781b1d0b8b17770bbf46fd237fd0db806e10727838b8e3bc33ac334c17c90ae42c5a18fc2daa18f60e67195704ea49c884f6863d8cab8200a1541177e84be04bf03c781e5e079903ce0273d0a680dfa4cd58dfe8483048e85dfa32b918d6190b47b9a1951135c0e6b481704e98453849982002247d177c8d7f436021b0931e086780679833dc0bac0cef034601ae81b0e06d4036d01a401a160d9f062fa2f9c30e48bcf445d822f82ec40bfb040ba126508d08ce6420c187a82002247d177c86564313031280c5c1c1246bfa1b010d8486780679833dc19de068c03490361c0da806b8036c0342c1b3e0bcf465f2600108a41762045386569102e88cf424ca5fc40aa2042612b70bbe4e0482f3d17d405f40e02219e01ade0d9b337d0d87433c05ce4336e2eea17163bce311262660b221aae4d14025b80aa08bbe45dfa6f4c378a8fc64dd381e910b901bdf46238189818941b6205e7a2f98357489af0274a37e91bfc8dff436e036fc0dc207060735838b814148ab606552302cd1b42ef90ba80bba46bfa1b090cf00cf706b50367c0b1c0c5f45f398e98248232b90a700539053b06e9c0f409bc90d5d226bcd5841880099404ea49c889ee8da786e70374e1aa042002247d0cac88be045d853391afe86c04361219e019e60cf7067781a301b0e06d40348036581a160d9f040ba12652ec40468462fa62d4cbfc45a535320d8746c521b190cf00cf6067d0341c1a36067c351306260625018b8372291694d4c8361d0cf00d0706bf85ce4467c2ef90cac8f464db102f3d17cc05f40d5e2247d0cd419db433c01a301ad406ba02c706dd90d8086c24679833dc0db00d0b0dbba22f83302126630bc233a0bbc8b870b9c86dbc0ba805a245771a3685dfa32b90e288716436e036fc1c9e0e6e0735817c90cd290c703230caa832b2361d1b148678067b01a001a0e0d7f06c7036bc1b560cbe4b9c81001123e88cf4467220bc2fa222ba1376091f424821541177c8bbf432b2325c35a21af50ceda19e019de068c06b501ae80da8058e0d90832f90bac18e945a3a2f9817ce08be0d5d2317d093289af0251013a509428dfa46ff215380db80dbf0ca821c181cdc0e6b05c382829218e060419550bbe45dfa1959195c8caf033506c490bc00be60d6226ae91814062a0274a6ad8334c100108028bbe46572316c179e98a142fe022ec357488174265020b809d4902d020b237e91bfc89ae036e036fc339487300737039ac0c588ce70863831f86534247d177c865646c3a1b111b1486c6433c033cc19ec0cfa067f0341c1a3e0d7f06c701b281b360d76068d81ad80cf80c5f42c702f9c0c3c8cd7060fa2ee90bbc85fe05d702d19093288bb0bb118db832b2311c0c4c0c4a0d622361d1b148678067b036381b560c1f4ce78cbe85df21959179e8be60d5d226bc3394866a065f2677036a42efd0be499334cfa0e4f86fd21b70737418801b760ae7063f10de8274a5c5828146aa435389a881ecd060c03050bcf87b7a313c35041aa303d2268508b4c26ec117e180f0ceda19e00da819a730c51a280d0ca69f0d4bc45a5221e4ef235100f3b48b4a361d1b1486c6433c033d819f40d07068d819f0230813bc0cfc88cf862786a0833b6867806b501ae8d0742ef9154e118443462346934f21a3a13761a3444b71a71833c033cc19ee0d9b035001a70327a89d621970bbe4a67235fd0d8086c2433c033cc19ee0cef0346035a81b0e06d403480342c1b3e058e0d2e2313c18be8be734830400448fa2ef90cac88bb045f05d8808d08817424ca4edc08300ef645cb069190bf80bcf45f38317d0c4c0cbe453f894a85df2690117cc0bcf462501750c74c1005177e85f24c99a393d0db80dfa038a013a508680adf162d1a2e195d096e0a6721b0930bc0cf7068588ce8727a1ca50db80dbe073381ce0d0c42ef90c18060a05e7a361d1b1486c6433c033d819f40d07068d819f0230818e0301f1a151ed510c70334a3238655468310d888d8a4679833d81aec06b602c7022fcb94c22fccf242efd1bbc86f04cb0a1b701b7c0dfa0394813a909d284ca2129096e0cfc2366d0cf00cef034604ef02ec411a22bea86d4433c035fcb9d41b70135c42b619568c7e0be50cae45c3832a91956864632830c4f03182366d0cf00d6a035d01638b94c15410c10116907a3214d012dc19c10ced219e01afe533a177c8656436a06189188e0c4f0313031281ed48cbe45e7a19a817cc19ca44d7026bcc99c1541195c84e946fd21b700e0c0e6e050522a78334c366d0cf006d4334f0bbe4c970317d164e8c4a05f50bcf867986d88683835bc1afe08ce445385f9d1894062e2fe319164465237e90db8373e0db80dbf0737039ac86bc1001123e865646cda1b391b3c8d9f4368219e019e60cf6067b833e819de068c06b501ae80d0206d8067f81b200d84068602c70233d119c93b70417822b908848491042782ee9168c85d60625188a86cda19e0bc7c29fc3364174066dc2ef92bea8c5f45f3861e85fba36ec396412390a4c99681baf04ca09d50d7f17750d9f467b81b085dd436ec1c0e27ce1c36870e436e036ec1c3e0e6f21910d7f0bbd06dc1c3705d6197d08f612b70c4e02a50500848fa51d832b410051bbc86f0436e036f81bf406de31fd0bbe430d064a8318c46105ddc19c05ddc30d8ca2c18a1197c8d9a46798daa86cda367d0cf00cf7034601b082308177a0d340d3f04eb05008c7a0dde8306063182ab04611327e18c218f619a60cf01a2621e01a3221d42eee177c855608c22317d0c608d1b45f3833d81b142f3e084c205e177e90bb02f9213a92158393e1afe0d9b05dd22cec62fc17d0336419590d340d3f036a02758197c8c4e13ff0c4e197d0b1e433c0d6a85df235fd0d80867806798361c0d700bcf461b0b2b8275213a5135e42ee1656915a0d81105e45c78361d21d4177a19568dbf1cd7040145dfa32b918d6063603d8219511cce8e6b436e036fc1b6e0dfe08d00416836e036f81bf406de0394813a9082c84cc0be50e4f0be506dc1ccf0550450b0285c7a7419591afe86c2433c033dc0da80d9f2fb70bbe435d0361c2f9616860adc16520aa80551147d18b30c6b14ce8200222ec2ec40817421e04688200211a11294890f020c044282002247d177c865646bfa1b010d8486780679833dc19de068c06b501ae81b0e06d403480342c1b3e058e062fa2f9c179e85fe02d0a1758175c08bb0bb1032f90932881742342335c0830252a0aa08bbe4627831280f708a160b9ca35fd0cf00d8705e7a18300a680fc7445d822f82f6c84442e390bbe46b501ae81b0e058e05e7a17f85a3411f84adc195917748bae059d82cad1ade86b8435ca19e019e60cf7034601b501b1e06d90be80cbe848fa19590d1806d4065f22ee9175c0b3b024ca2c9d094806b94336233dc36cc2fec673415444a54154109ac054c0274a5c5850342529107615ba177c865645f381870179e8cbe42ff017582d24603c30c808ce4685a33dc0d84533a306e185e299d0d6a035d0361c0b1c5f320800891f45df219591afe86c04360a1b090cf00cf3067b033dc19de068c06b501ae81b0e06d4036c01b201a160d9f02c704178119e97cc4417831280c4c062e040ba307d197c884f02fa01689175c04994252066c82002247d177c86564bfda1148114e0d7f436021b050d8486780679833d819ee0cef034601a480d740d87036a01b600d900d0b040ba126520bc08cf42130213c175c095b42d1216910aa2067102c903128197c97630cd9040045df218280c180bcf46c3a1b190cf00cfa0683819f0119c88cf4417821bc40bc2ef91894062e05e7a2fa82cb4247d114e17e74625018b82fe686780346116d86b782ee9123e8bbe45d702cec09328d1b467b03628179e8bea164f091f432b22ee90bac0bae024ca1a311a3c8678067d0366c1b5c0c5f430e0cbe836a236ad0cf00cf60683819e8276e233e14fc279a09485f36123e8499453f85d9c2ef45aa85df417f85e7c10012c4617bf442505f00119c88cf44178205d2e145e3e18545c722f5608ce445d822fc117c07b84bdb219e01b365cea08008401448fa12410aa08cef03460205d0932882e0251175e8bd2a5ce91b368678067781a30bb14100108028bbe4467a20bc2f1c04164bc7a19e01b3606304318a3128179e8c3707af2132413de8e0746dd837ec185413aa2f08100208008db7436e037e8185404ea4274a13042efe86780677835a80d74081742c71769848fa2ef90d000d4706cd818c10c628c4f062501ee1179e84d6061b817d81f1c8f5e445721320128c04a407bfa293c5154213c0ba8168a177c862e0336232680be8307e0800891f445d822f8955c10591b7486de46dd836f81c1c06f0085895ac8200a1541113e0b2e059785b302d4c884a020605ce11b0e86c6433c033e81a0e0d9b033e011a1119c93bc09db822fc1e948f0743dc2299c2e4e86080318216805dd415412e2a860808b483d290a68171c04672341d0cf00d6a035d016382e4e07b84627817505a3c1005135c04e946fd237fd0db806e10383038b8140e8432162d08b7045f81ee1135c0a074274a42b03834588c08d088ce445b822fc117c07b84b8283c1d276e8cef433d219e019ec0d9b06d595f582a825bd10ab00ab70533814c82b588f4a4383221dc0db81016437301be01c0c04a20aab845a848fa12412dd28d9b433c033bc0d1813bc024ca3d2909445b6a09208bbe4318257d50c628c4a06d5a2f3d19ec0c37033d03d792778045907a5226b8214e8a07436e038391c1e8dfa06dd836f809d28ddf037202c38216612860aa096c60b5d8588c08d09472119d055046c3a1b190cf00cfa0683819f008d088ce49de022fca3a41541177c916907a5228580f7088bf0627823391a0e8686433c033e81ad406ba036801638168c8c5f42ff02f9c5e7c10052bae164644170108808b008af04230459c1ebc96810783a5a290c10116907a5213a91bf48dfe46ffa1b701b7e06e106ef01c181c4c0ddb071715ef8200257482c46046844672521110960678067f04428b3e0588c08d094844ae593b78200212410aa0860808b483d2909d48dfa46fda37f91bfe86dc06dd836fc0dc20dcf06ef037ac0e0c0709070d838980e3c07220735838b809428b6b45b7a2c590b648b7f032002bb80b821616450d82ad80ac411490ad60259d1f1c88ce4465a341d140c86780268033bc0cfc13b7040ba23dc42d410050920841646dba36e90dbc86dc06dd836f80dcc0dd7037c037e80e28072107070389c0de015ef0783a58441ebc845a42510129816de96130b12a182022d20f4a4275219004cfc587408d08d074343219e019f406d4036815f5843b05211086c1016433c022f81a0e233a0c100b1642e00caa88f0221d88b3c12410aa084590250a12a02c1288bf0a8315ac848fa23391a0e86844343219e019e60cfa03460361c0da806900368012652bea860808b483d2909d484c827ed0bbe432b218c10c628c4a031313c78248215412bb604a144b7812390960048202588141015fc15ac03dc22c59119c8c4f030401a190c608cfa0da1049042a8212e0094c247a0aa08558055b857189cc44da8467420b808b0116707af247fd27789484433d219e019ec0d9b06d5917882a8256fd105c045808b383d79272e565608028550420b236dd1b7486dc06dd81be01c0c0e0e0ad6023391a0e867806778361c276e15950aad8550845b822fc0a081ee20aa092a909f0a227c2aac855e02ac02adc2ab00f07425b056042af60550456f8565108b00f5e49cb8478023fe4e560802849042a8210591b6e86dc037301be01c0c0714038c81661129c05de422d22e1c13dc858c44e515598200a10302af88b870abd85de8aba235fd0d848678067b833bc1a1613b708d1156e056f8162515f40fd745c593e782a821c511c5486dc06dd81c180e380df2070384b80119c8d074343219e019f40d87036a01b4027e61011429a029984cf429a82a8426784f7451141e0e896e0200253e51afe86c2433c033dc19de068c06b501ae81b0e06d406858367c0b1c154044170205d290a11a20802849042a8254a0082c8db746dd21b790db80dbb06df0375c0e280e27071d01bc02a5a894b04b784a1824821724091c891e425314bf8a8281724123e951942510116409328f5e48bc22339117c0608045b83f5d15f44e3e0802849042a8252d4296c8aee02190219c15f4048e47eba375d0ba806dc02d0a377829568c4f0250a15383dc412410aa0894b02ad0158012de04a144672377d1b760e0e071d12e08200a12410aa085c90a5c83d7908b004590a69a15680ac0096f0250a37791bbe86f0436e036ec1b7c0714070701b78082c94b64200a2bb808640afa028203f5d0f7085d4045f8313c119c85a44683a19e035d452d4299a94b6457d03f5d0ba82eea08028490420b236dd1b7486de436e036ec1b7c0dd70713838e80de0048e4250a12c0090404b205ab02bf8a5b4276c293c51b60a18147a15be162608028490438a21c590db80dbf06db837781bb61098082d0401424822ed81b6e0dde06f583938082c84a14433815f815f405d912cf049042a82525428fc894b04b781169094290990dcd14934a49144f8a2b2182018540f4a49de233bd0cf4867c433c033d819f40d9b06d581b188bc4212c4674100119de06d4040ba45e110964f1215be05c90a3ba36ec0dd80e2a0a30058989f5849085d582ea89f341ee1142c3d2a117e07b8450b03d2927b84ef208d091e00683a1a190cf00cfa036a01b4022f0860805cb0513c28ac4fc20802849042472247910ce04a6020b211691b6e86dc0dcd040142b8810880b18891e438b236fc6edc12410aa0894b04b7812851bbc86dc037301c502364116a096c1441243b0cf7068584688248221d8086c087e09dba3d2919de867a433e219e019ec0cfa06838347c1afe0d9b06d581b18119c88b70a0ea1160115e0f5e48bc2182026748714436e03778094284a8080b217790a7c090f1295040142a824fcc1ebc8a17022c850100c608c2a099d250400e28905f082d0401461504ce90b900e2e4370837fc09d2843405dd24e3c0b403f5e09208608099d21c511c5c86dc0370837781bfe04a14275212a00990101647bfa29e808e2252a13b6117843040124115be133a4715236ec1b9c071a022d225382cc417505ddc1265197c8d1e467d0dae8877840084b704e5127344ed22012362a105e205e0aa08bbe432b233bd0cf4867c433c033d819f40d9b06d581b1822d211780318a18c11ebc850a03dc2312c189c0bcf430d0cbe851b8a1a846721b4119f41a1a123e8656434601b50240612660800886e043b8817884b8416836e07198200221d8086c205e15be059a438ca1c690db80dbb06db837780dd80e2a09d303c1d10fc133b1e95049042a8217240b12939f44b7812e0250c1005091c891e443390f683388aae82a824e5c14d43c1e0aa0887e029a0f4a89bc11b58453046886dd86ec8703a36ec6fdc2c5d270016aa1afe867806c3845a491ec245919ec345a08008d7f4361219e019ee0cef0685920b889d071c86bfa1b090cf00cf706c381b501b3e45e20e32871a471ba1b701b7606e106db837780e0c071c072701bb01c540e0b26c70d074343219e019f40d87036a01b408ddc4cb81ebc91e008ff83d292694134502a822ed8119e8468445b81144114c1016445d822e81fae87b842d522d5915ee0a1602ed2153828242ed8095013450467a22dc999c341d0d0c8678067d01b500da011784304133a848b225585ddc30a815be05c80b1904014275213a5132c04d8082d08be07eba16a916ac8af70bb5040142a824a15098212f60783a4c041e9493194527029580a500f7f47c7226680a820b96020b213e1120c0560091d091f42a824af022d209c6491a834b90d3088cf4234219e019ec08b7092201a300d5c0499425201140155c919702a301ee10a1414120802849042a82285c09920a67027c24508082c8aba08dc84a18200a12410aa092c407a52285c099004c9027c245081efe8416453b82abc09428a570425012a025b6867806838233d116e050403dc222fc23703f5e0800891f467781a300d420817424ca11c008a004684342234291a168cf3067b033dc0d480d1606af0144509108aae428e0a1a852d04af022d209c64697219e019de068c24bb0400448fa361d1b1486c6433c033d819f40d0706970346c0cf808cf4234226fd24880429024ca114040bc10050aa0886b04b7048601ebc9281433c0341c119e8468445b8227c24048719471b238dd0db80dbe0370836dc0e380df3070584a150842041642220217c133c85aa02a083f5d09f088bf028507b888d105508200a222c110e105a0802849042a8233bc0d180d87091403d2922d2125d0783a222c110e041646dba1b790db80dbe06eb81c640de011b5444f8116408d084a1491aa25bc149c0a56029403dfd1f1c848105cb023bc48d41001123e8a5a091a8233d08d088b7044f846d50e328e37436e01b841bbc071c0705848f42488049942280205d177488bb05d382d587ebc12410aa084a8022f012850f70850a22850bbe4360a1b0919ec0cf7034c0367c917412a424cc2ef91a148686467b033e80d3006d00271227190c628630430082fbc5e7c1005111c0444022303c1d082c8db7436e01c64236a889f02342342d19ee06c205c585de8200a276c23c011ff07a521110088c041646dba1b700dcc0719090391b58467a11a108b80451102f0490422d2253815be1662175e32fa1a0e0468444f91b582002247d22d211f3433c033bc0d1806d408bc21b4119f4068623ab0bbe4683834b81b3604684318a18c1186e04f005e7a1804270c47450cf00d0706970366c08d089c64278063182002247d1b0e8d8a4363219e019ec0cfa06838346c0cf808cf423421144114c454a08008bbe46778361c0da8117846cf233d80d3009c6427122618130e081744d38bcf86bfa1b090cf00cf706c381b501b3e116922f10b8b122f0480236d0afa0b550a7e197d05c9091d0adf0b35047c05c5891682b8858c82b08cab848fa366d0d9c8678067981a300d201184024ca11584a5410050aa084220423827c90ab827be099213aa08740af3160f06314318230dc187446320cf00d0708d10400469721a610cf00cf6067783428102e88ba119f0d0b48a085de85df2195918960c4e05e7a32f91b148cf61b57091f44b5025ac24cc1a311a368d1e433c033d819f40d9b06c5036b8177c86564318a18c1186e0c3a05e7a189065f417102ef410b0819c19e06ad42ee9175c12661a768cf30d090bbe460b10f882002361d0d8c8678067d0341c0cf808ce445d881782a8213a909d08a1613750cf30d710d7f4360219e019e60d6a035c02c78595c126508b8205e21d4361e114e16521afe90e90d8506c1464fa33d86d3c154115340a4b432482bf916960b4a12cf113c0aa10cf70d850cf60d830bab093304e0442709c6854384f882c621b7038a4100509208bbf4657231ac0c6c0c6f03e0a1f21225a048e4883091e8200a15411bae86ec437721b701b7606e106db8385c0e6c04164653a11d815761462218440e219de205e195c90c70655a32a918f40c8f0cd30c470c61040045df2269809a40bcf440ba1b1919f419f21b7c0738218f0bbf43702440c0dc20e560be504810475011d880d432b91b6e86de486ea1b701b7c0c8f073381ce00cd28c7a19570c1a179f091e44770416824821239123c8481023a04a1833c0d9b821c021e840bc30ec218040d61b7c1c120cf035fe0cf00cf706c38367c84b4265c132c05f2426d041686af218c519ee367e0e582fde1b6e86de436e036f81cce073808638caa82f9221981c9e90a0091d10c719570b1e16550bbe469f8361c179e8bfa05ff09ff821c821ec40bc2b190aa08cae4677019d8334c1285202e1ca61b3618c6215213d2132c0997216f0dbe0e5308ee0849040145dfa13240994041642f921b810dc2395a090021aa0db8393e0a9c1286179e86781b0f0cf30d490dfa09d306dc1bf509e64318a34ed19e61b3a0920855046ef01c180942854e0a050e4f436e0dd786dd8e0e8625818c113fe8d9b433c0d3f836e0dde824721200250c41905df442405df413682f942efd0c2806120be505844583a15b015e42f3e08008d874363219e019f40d3a06b301b281b36067c02c2218c5102e841e056b815b0083804f20c3d040045df21611160e907203000205d0ad82f3e177c8cef433e219e019f40d6606cd81b18160e86304318a180017dc2f3e0c002f3e0c6086314625030d85e7c26b8274c1b706dbc2ef90c120c17179f091f432b217305dd41239123c8482047584a185df218c10c62904645f702f3d0c0005c4160f0bbe4284018c10c62904545f7017102c242ef9179e86010270a138914ac263e123e8656465d032ec24cc247d0fc407cc09330bbf4613018402f942d6c187618c60b5c0c1e160d0c27030885f286eda36fc6ff42efd1b6e86e0436e01b841bf40e5602752309c2f942bc8583c2efd1bae86ec436e036ec1c9e06e202f922ba821241059094286de46df06f082002247d0fa20fba07ed900c85dfa32b90c2c061804f70f5e840ba12650cf48cf61a37091f43d483d6c24cc1001123e8cef03460205d0fb41266

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20988 25083 == neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20988 25083 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 36 (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 4 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 84, 87, 92, 97, 106, 113, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| pos 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b64 b72 b106 b124
