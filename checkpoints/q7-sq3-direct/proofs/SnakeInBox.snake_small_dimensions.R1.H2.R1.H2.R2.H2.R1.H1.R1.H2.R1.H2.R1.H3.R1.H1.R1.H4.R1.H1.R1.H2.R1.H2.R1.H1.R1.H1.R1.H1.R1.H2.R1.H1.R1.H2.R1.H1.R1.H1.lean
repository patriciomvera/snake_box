import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 4496384003) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311358775427)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 21442020368391)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 110511187370119) (leaf 110511187370117)))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 18143082815497)) (.fork (leaf 44532435656717) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 101715094446217)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 96218744414351) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783085)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 33538661720085)))) (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625469003)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365)))) (.fork (.fork (leaf 59928820162573) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131406606491847)) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51133264076821) (leaf 48933972254741)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254343) (.fork (leaf 65426915254295) (leaf 65427317907527)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653084887)) (.fork (leaf 122609976533143) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212113))) (.fork (leaf 141302345490653) (.fork (leaf 123710025179297) (leaf 123709622460577)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 139104127590573) (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 140203773452495))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 132507192107241) (leaf 132507192107185)))) (.fork (.fork (leaf 132507192074417) (leaf 141303419347177)) (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124873580752) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 70926621139033) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615707)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116061638510497148659695712) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4309255)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4342087)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4227457) (leaf 4292993)) (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4505997)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xacf8568307ff15adcacf80e9a074d81db01e4c07dc03f656b087ff03ffc0f928f9b6b3db59fd09b357ae1ffc0fff2b4181ff01db40f2703e703ee81fb40fee07f783f9d0efc84ac028a22a7cacfa89b6029281988198e4ae34396239691cb6872e472f216481b2e06cc06cd81b381b3e5201436e01c000e1c07120707038fc1b340e2f038283718159d462e1ffe567b426e03d5dacf68666a2e70ffea50f182eabd705146b35159dd136d57ae0a288fff077d03bd80ee40eee075301cd01dfc077c43bc01998136d4a2e0a288c6f47ff82a7c08e409b62afc21978147e0a4602928293c6d2e86660330833180fe40fe603fa01fd40e900749076781da01e3c0f1f03e481f280fb007d907e781fa00c92872c472d2396d0e5c8e5e46cb81b301b3606ce06cf8371c0de8070e071d81c801bbe0e0e06cd038bc1bae070506e304238153c0401447da14510b6c8fff054f83d5dac028ace0d6a216140b200bfe02d00e4c4181e882745ef9582009900f3e45f7a26bd10f605d402eb011140920845e027601ed90a0204b404cda1a391a3c8ccf033481ad00d800d7b929108fb42db217d095a605cc424821115915c3ffc9558520142c2816400fc4d09e28050adf1d6454941a2e655f043a283a380ecc0ef66342cc97aabe239ec1cfc075e28138eee828a211c80950043007ff03ffcabb40e9a03b603c981f3607ec07f3b57710a4b368eaaf88a479b470400447d23ffcab9c880e0242812180e90874a03a7019984cbb51aa18dc8fff2ae2a18f018f407f24333155f109b81eb21ffe55be03fa03b3c1e3c07c903ec44e88333156a8ab728786135e557caadaa3e18aaf884dc1e9f08fa6ad82241caaf884dc0eb336542abe21370ab5607ae954f07aea59908fa42ca03a380ec8076603c603c6c0f9007d507d701fa81fb607ee047f81208ab3284dc0f55558e456b81644163607f067fa83ced617231731799141f03d555604a8d885682ac22339d0cea8ccf066b033381a8ed95e113c844e421e350daa3622c68162e07f0676187e1828a216d51ffc552542de02de80bd4074a074b81da41dac079103e603ed81fac0fee43fc016e4aa4c84720254155810b0a546c458d02c5c0ff4cec31f8d555803fd2cbd415ae315415b490c506fe01eb20c5c5529456702b3c0ad0502558b98c2e416362f3207e3210c0994855454667819e08e6c8475423535b0847d219f01a7e553d0487a21e80b382d9eaa570401447d211f8aa5a8440183aa1104127607ac420a029f84b900bfe0413a3df93adec312112e887b03d6341f079fc10c0994839fba9ef50271df505b5463723ff8a9b28b7b02df03058182e060c060d01d381d3e0edb076f01e540fa007de07ef01fe40b740c7607fbb542d0b0a5501264b8efeaa8403bf99fed325e0a2884a82a80b540c0b223fee0c5c54daa9fd51604567015a2812d329073f60ad62a7901f95a9e68568044f211393b1e087a60f30b1ba04b0fff02b714ab5618007ae42b4011d5a04a867858b98c2e4199e2f32069f835781acc507c057f215f90f448a7e42d3221ec0882225ea23145260800851442daa3ff8a8d4852902950295814ae052c05bf01d000e840ebf03b081e280f8807d603ed01f711f7608070203016e016ec547a2a41a18b8a9088472025415259159c0acf02b41409562e630b9058d8bcc81f4eb64f2a5115290200c8ccf0673819e008ead4a55af4b41f07a7cc17844bc22bc0b391a4a18dc84681bf2a11d50b480678433ca333c0cd206c003571439c63dd521415ae511c599f8bcc8a90e28e6585c82c6ca0f80f37443d8d93ca90cb7df113d364f9e654ed4113d04319d7b4ff8a8d70fbf6a3f81de1164d51ae0a28847202540d93c0b2351ca0a2885852a35a11c80950546d07dfad93c9e74b2f5056702b3c0ad0df3616340ad7a04b4c970ef1040042daa3ff8a860895a02570257812be0736073781d500eac0f0e03c483c680f200f2643ca02b5ca88e85852a24350c50d108669068f0ada456ba108e2a210cbfd0f028bdf043d84cca64b8772aa2201dc99fef325e0a2884a8a883501c0c150542047d3409516360f164218150c51a1e868a4667819b00cf80cf6023b211d5115eccbe0860261e080088fa428a23ff8a7c28435021b021b808700e66073701cf80e820746074b03a691d3c0ad729fe15031159e460a623731941163604a80743a10c0112e8ce7433aa333c19ac06b4036001afa947540950a288585232822c6c0b2204a80743a1d4511368ce7433aa333c19ac06c0035f500d82b414fb00ea2d3f442c282c98a7d284310e6904321b0fa19d10cd206a915b48ad748628b9060b1004322812361f9b0fa339d0cea8ccf066b01ad00d120d47a79f0400447d23ff8a722889f02280114408a40e6703aa83aec0ec0076503b501db10edc53a0056bd3ca82daa15150a8cb8391be50b7f828a34e99095053a503b8217a48004043015c932aa10cf0867958c70333c0cd20d5e035701d6568d835aa5bffb3d0116ce8d9b039022cd80b44072a06cb94d741d8c8b0f02b9215f90c200c3f18cf4c971d4d05146809a12a00b14501b08e9051442c282c6c8c70c60b4763212a008e88678467ba333c19b606b40360035fe947414510b6c8c6f47ff14a2d08e404a829b2217281836060e0322819180ea00edf02e101ff115ae537d6966314ca9bda17a69bcd4de018ce52cc0ffd0401447da2a7c0e5087294395239591b2e06cc06cd81b381b7e0dfe071381c880e042f3205b3a16d17b761826a5965160456702b3c0ad0500c29665355838b01cb062d48e46436701c5016cecead0b690401447da16d918de8ffe299b220980e700eae03c401e381e4e881605c383cbd56d22b5d02f4818250c14ac3e600102fec193e2be90324a83510e58848802d50365d905c23ed18ded2cd5f4694c890b3007f15abcabacd0bd20524038a2402d0d9c043002fe0391895be11a3575a879e847dafa5d0bd2531b42470fb050a4949b611f68c6f6972a27ec09fc09ff075f024580c820430256f8cbd41e6cbe7c427c14c0465885308297bb1ee82db21c010e028d9706cd81c580e44df5a080285b642a0015044a2e8d9706cb01c58104eb2ba0b990401454f82a69152c8536029a94ba11b2e0d96070301c180e2c0827454f0109506cc369c0dcc06ec40d90401447da22386956aa9015378102810340489021a0f6016ff00a9a451d827b84a2e9e2b02a00365c0eb48bfe1a3607e950ac42d9e08613a960b154aae0b0a52c45f5a34ab1159e0b1b29478f17a94ab4018a55652b618a6816440ee2075207d301fc46af88ad717992ccfe88e42b3862a8b14d02c881dc40ea40fa603f88c5cd7994c77e854c10c27bad42886cd052a34667219a9199e0cd606bd501da94da333c0cf806c01b2fab78019eecf419291067806bd0d97d19fc8cdb06c3d01487ff0c169163607e46946a2b3c086135fa5bc0eaf20ab404309afb0ffe294283a6c1db4077e42c94ceca929149ad9f3a52642900a2b38159e05681ec6149e91d0d3eeea4ae84ac0f21149d11cfe0ebe992f526d264ba772509ec09ef075d3274875bc10053d0823eea4a65201456702b3c7b184f9d293121d401dbf45ea7d1a08fb692ba12b03c843e97427c817a49b584a9542473ec1875383bdc1dde073569570568a4030585056bd09787ff03ffc0fe40fe607f3a1fd00fea074803a483b3c0ed00f1e078f81f240f9407d803ec83f3c0fd00fff07aba2ff8a406077c6909a215c56f8d0110667219a919b4b17315480c2e4199e0cd6066d8e0101af406c206b7148880c12c8255c8f2b7815c743ffc0bd2108e43fb21c595bc00d971c8f01b70a402d1be427b027bc0f7cc9d20f6d051442daaf5e10a30304a68b9219f119f6887b0667833581a1e068e035b0b1ed7af72a9a0a2884a8a25b0ffe07ff945bc0ab451b307f303f9d0fe807f503b403c7c0f9407d903f401df1955851b828f481fd909f25011282e120940bd2ca7611f48514463723ffca022505c18b992094552030b927e9ae01040d0905915be2366c199c866843352335d1cb60ccf0334833580cd8296c469b835e80d880d2e067d81b081a4c071658250b7801b2e06dc28df213d813de07be656807b68200b45e408f88a9a454da150505741494149e3d6d472db4044ee543ff8153e518a03fe03b681e4e07ce07dd03f681fde077e4256130290a4a4ae343310331c0e588e5a472da1cb91cbccda368088365c0d980d9b03670367c10ae287d036e01c000e1c07120707038fc1b34070506e302a7a69b423ed0ccc5180448d0246c1dae0edf24000dbcda0b942caa2f44c97077d83bbc15ac505ca2154c971dff0fff02f4941080fec87e256f02df4856bd05c87ff8ea9d743e3cfa080288fb47ff03ffc103c081f048f01d250e980e9b43a8019980ab40ad6282e4f72828a23ff81ffe04a828a2345410e92874c074da3a7c0ea0066628a5810c04b261a55a295512d68a3214940ccc04309b470b1aa2354ca5a24104004217010b0407c1508a022adbe1ffc0fff1b4b944dd182c07d003fc83fdd0fe8c805021802b580ab53eba1ffc0fff289703a6c0f9c0fda07f3b3a950862dbcea25804309d4f0c6f6893219140c8c07502861b6f3a88f010c095be1a55280301568a02244619f5d49560218b82787ff144547adc14510951431e199c8ccf06bd063182ad143c90adc5106282e144200ef00eff077d83bbca12e4fd342192b56825602c7a54ac145109500f4f02180d7bc90de07ae287db2a9d99d20b1b56df50f32806143d8628e4f699fa74ce907ab02c6d59fc2c6e7b1543a1a0b88f4f021801eb80f52caa768620adbd9fea69561e9f4396166e06120ae107ae047db4305094c0a3e029101490095804aa04ab9434c1dfe0efb077301de41dee0eef18b98490a86523d78a01850cc1f5a13d1c65be3d7e95580430a1572b5664ab010c6401d25580862486f92850530a16b49560218cf62878383d78a01850b115b7b42dc1f1c4fd3421892a543bd414c0a168843192cb4a950777810ca7e9c1451a12ecaac0218012a0625ecff526792e6a98601329060e4047542272c1cc9ed019e20800842e02160203d199c866a466d2333c19ac0cdb06bd5032a32813fe00b220592058d8ae398d5ab5b2231c11a149fec0eff077d83be81ddc0ee6039a81de41dee0eef03ba2ccfc5e64505d27fa83b9d61720c6f454f82ff8a0d487164717238bd1b2e06cc06cd81c801c1c0704072d8d6a90c108a9e02a44fd58200a23ed153e108e1bfeb3fd10e408d97070301c18153c393118a7b4ad98072b7c87ff81498148e04dc282921d181d1e0ece03f43409877bc39d81ffe504a282323a781dbe07f568130eff87ff83c7d1dcc85925e5d502f03ad03ffca0603d5e080288fb45e7842390e2c871949d1a365c1b3e06dc037f01c001b3c047c487f8118643041b081add4052a04e1dd21ffe0e66039f01d040e908e96039a31942558c12b00b252a560ab4d2ae19ce86754667833580d6806c0035f50148361501495b20609833c233dd199e0cdb035a01b001afe2de092910ea6631c4c9787ff03ffc0ad2056a1fcf2de0a0070ffe28020fef828a228dc6094afd4a0070fff1be88fe68333304682daa31b90c648c664310831180c240c27063da2dfd40a01b0a0b241de20b241dca0b243bfa10f71ffa080288fb454f8d6a96ffe8d9b039021c850e4a0d970366038180e0c072c0372037680e600a9e1ca10e4c4629e082742482e524550485f5059f81949134e849a42740c3e82fa84e2daaec14511ffe4fae42530253809500a37028d0c12940f435ef067da33580cd44fbf03fa1200c098c898e5d00a07ba6fab3ef19b683b9a9f653eea0ec53e5e11f6cfb5448d83b7895bcdbce952a2b6f477f48038200a23ed103c091e9ee50401447db3e359f1ccf9f440f0207c0820091e074f93e85305c35ef9ecf051444db4f72a7cda1e567ccc3b99095936d29f2c87de15b7a60b9959d325c3bcd3e4d5d66ba030e25182e1af793e3d1dbd3dc256d2423a9f1414520a28cf6f27c4826da753d3e0d5d6687144367039186b203d5a305c35ef27bfa1d895ed410059eb2881e040f9200c9ee4cf761f34adfe1fca416289948089e5a3f35b0839aa12b0f46d200db79c3ffc1d3e0ede07ef01fd16aaa1eba90071186199ec1d65cd4a5931826933c80bd2f9a60b6c8c6f460b0306c0c1c0c1f03fc02b5c9eb0480356df36401cfda4b006c7c04c644c721ee11ebc8f4644bd0e8c812ce0a0e03e0a13d4143e2bdd13cd05b645cb83a180f8a0fb707df4da4866d8d7f98da0bcc8201685b442ff02fe99c0c10010b6a852a052b01d080f8807d602034eca9b2013c5111f485144637221ec113c8ce7433a219d9199e06690336019f01aae06c0034001aa41a7635c602ab22ab96a9a35c0063dacf45124c0a0720eaa32b9ebcd3bc90b1831856787a11a276a41451665c844e444f2ccb519f48cfe4443021e8199e0669066d8d2881a0e0698069b835e80d0c0d8716e80b7800974098744bfa276c13b40630428e218482834145118dc858a18c2a235808d04ed4199722279665a8cfa467f221e8199e0669066d8d28819dc0d37035401ac00d740d3606c3811d99d8c88bb431c02818143cf5e611f48ce7433a219d5199e0669066b040190d52067a6fb7051444db0dbcd0b133af61ffc0fff05f3354f856b1101156ba2b6905fd90c50304c23e9150e86a246a3a1a91199e0cd60336019c80cf80675067b0ccb8089c8475449b8887847da31bd0b3c0b3e0324a2d5824843ffc0fe8f5e21ffc0ff703fe03a6c1db40f2703e703ee81fb40fee07f783fe99922cdf603bf260b89d2685249b470401447d23ff89bf48ace082b0422c51f6244412253368d99ea0a47051d8148013dc04f803e023dbd11ac4e632736a107812f64e374413a1ad10d6a86b6441b0333c0cd20cd6054b219e00ce00cfb029c4e1a847d338fc21568cce4667819e0572488ae0487a24da72bc10050828043c04b701160104eab9242a0819e5152c8669052fb7dc8200a23ed1ffc067815c92115408b407e4565621c491c4c8d970366036fc0e120dfe070b8124115b60b3e02bb22bb9106c4c6b1eb70400433e233ed199e0cd6033c019a87bd2ae4a080288fa42daa16d9083c097b0413a20d808300a96429c015004dfa05cc45cd02dfd189c4e04270b813c10d2c8d2e4697a333c0cd2066c033c033e80ce22b924212222b92a3423e90a288ffe050d03d6d44fc4e0b42200c385112e8670443d356c8637a8db40c928e5a436601ba01bbf2b4619ce86754667833580d2c067a03448277d572484e2130f04005be4210089120dbce09f3368e0a288ffe0253012a00a34304a467da33580d6c4de826d1a3fe909f21dfa080288fb42ad13705159c056826e3b36c49b684dd5254aa2298114e091a048d83b5c1dbe077142f4c1ea8200a23ed0820048e048f01d300ea00409024501d499b5c85e9027c826e9ec043bfc1dde0efb03bc83bdc1dccfb6e9b640efe077d03bfc1dde0efb03bc81cd41dee0ee6075382b589006df360e700eae952b0569408d0e97076b03eda4fa43a7c95be1ce611f6891a048d83b5c0ee2bf90456b817a5f2f509803f043ff81ffe0ff703fe03a6c1db40f2707cd81f380fb80fba03f603f681fdc0fef07f3b35cd0b0a4d8947ff1362c9b088ffe058db69e828a23ffa6c2c14511ffc305a66c1a12a00b241dfa1ffc0592058d81df90fc8b6688db70ffe02c902c6c0efc87e4586011a4060e4047550bacc0d828a23ff8153e4c9d4317134110cbc0a3f052302938149e0662066392b8d0e588e5a472da1cb91cbc8d9703660366c0d9c0d9f036e0371c0e00070e03890377c1bde0e0e071f836681bcc0e2f038283718153c4d46426d014681eb687a142ad4c08828a23ff89a404d2a4567015a09a6c077e42540e74c1ffc0f5b47ff133a099904ba70f43040142db2416497c8047c522532f64104e85411b21815950bbc180a0a288ffe2692212a00efccbe41eb70ffe12c983d6d98101e860a288acf1b200d7bc9a1284a81cfda339d0ce88675433b2333c0cd20cd60336019f00d340cef034001af00cf406be069dcb0b87ff01df921b09059255ecae9828a33401094c04a89815182e267623ff80a844cf803d0a21ec0ab5339e099436f34567ccf18200b339914fe93fe0b1533ae0b14366826759332099bd32c61ffd326208784cc66b610b1a9285087b02c5472b854f82d3816ce871246cb838180e0c0a9e41634ccc0855b3345199e0672033e01b00110ecbaa56f0033dd8dea8cdb6b490400433c0343c08ec8415131d0cce43342333c0cd2c14e0800840202daa162808d40475433c219e519ec8cf756e70333c0cd2066c066d81b000d08068a06bf8b7805e58898e45cf8c6682c5132b56b6045230cf9058a1ad80225d19ce8675466783358199d327a73f68ce7433aa333c19ac0cce033e019ea5d543ff86d2e0ffa6648b32580efc84ac952b051447ff012a01eb689b7991b051447ff1252d09b41e860a2889b624a5b32200a84dbce08028ffe056702b3c56d22b6c12221311c98c02f32255e241581b36244a46ff81ca80c6ccc6b420a020d821568a96466721500199e40d303f222c3c6b611cda080285b64413a1504152c8bae02e62a0950c00061817222cac87ff036fd0dc28dc646cb8366c1b3e0728072f018d90c6ab6e803f222c3c8d2035b018600225d8e6cb0a8023aa333c60ea86795aacb6ca8200210050b6c8c6f454f8107808044c2e42910bcc91b7e86e146cb8366c0dd80e3b0394036680c6ca44a4413a1068083009a742ea4ae08200a16d50b6c8ffe255e241581b36244a4413a1ca8106c0636454b214e00a8040d302e6211a80fc88b9a061782c3c44fc3668023aa7e6c16fe8678507f225f8199e0491183ab66e82272227910f48a0a1ffc4a950efd0ffe054f81978147e0a461b4ba1988198e06652571a1cb11cb48e5b4397239791b2e06cc06cd81b381b3e06dc06e381c000e1c071206ef837bc1c1c0d9a06f3038bc0e0a0dc6054f12f480efc840142db215a420b2244a423e32f64104eb93142a092db55b4423ed153e045e0230812410b4205aa0b630401428a210c0967a8ace04db12e9d083c08275ce9810050b6a85b647ff12ec41edecbb80263225f8962a8b7f420c020dc1734244a56eb0a978687a1a29199e066c0667019f019ed2eaa5b9c4ba902632343d199e0cce033e01629b2fc10010842dfba080285b547ff12db096b807c065c48209d082810ab4667219a1199e0669033c0343c1af4068604c72131912f44b8844bfa13800bb809be062fa13c909c80466572504c096f1040142daa25e896f00827420a042ad199c86684667819a41a0e0d0f0343026395c8a25fe080285b65c98a150408882b684300082c45b408426122522e9854bc23e90d6886b546b72333c0cd20cdb0673819e019cc0cda0855a10f0112e8887449bb7ee87ff12d5c922004c665a80f6f8687a1a29199e066c0360035f80b1524f6080288fb42daa16d912f404be05bfa2e680b98ab6802a00136172620ac742228209d0b5c049044634ad2828a32c34136c4aac17372a71575688877021e021e8964a10ab5a3a32c81199c88cf0667833b80cf00d0f023aa23999220058c1177040047ff020fc962a33761edf10ab4667219a1199e066906838343c1af4068604c72ee504bfc10050b6a841e04bf0209d16fe897605cd19ba828a226da4a7423e90a28865e1b4ba4b00131c84c6655d12bf80a38b7e30487a12495c04100111f48514428a92bcd08fc049c18c2a23990b180415117708fa42daa31b9121e8a1e5808818e00cac0c5f45cf8c2e84c7213191edecaba24aa223783e0431bd0cc40cc70c930c9b17dd04ca90094aa45af6233390cd48cda46678335819b60d7a0361035ba4a4c1178087c126a130c136295940c7b450312b150a388b3a6b0105b543110eaed18be84be7001051442daa3098140c0c5f464d2311c0be02dfe6c812ada11f6ca9c18df05145d00ae8c9129ebc460a2892b949600bc45129ed5ae35a88d9b2556a26e89d44d6f1edac35b96bde8cdb066d2b7ca4020eaf84dd4aa58e6c8b7fa4021a55a4a7a1a890d488ccf033601ad00d800d7e929306e107138396c16ce85b45a7aa1291a7e410050b6c8ffe02ad127d10a520a5b029702978172e076003c483e1c0f8a0fae07d783ed81f6e0fba43ef03ef8102e040e05c30171815ac2075253b0fa34305c482856df05144317026d893f4482915ed2dbcd94ce84dc0302084650b540b674563b1510389423ed153e2078251b82d9d595805b442d502d385b4486cc06db036e81bee4a3b46cb81bd00e1c0e472526082f46c7687a8450f814a12e5e04990b430c6f454f928f80c9285a1461d8396d117c0a0f06cd823d913ac852846f3121f8637a327c65fa182211f68c6f46df81cb0824c23ed18de871247132389d0e2a8d9703660366c1b3e06d6036d036fc0dd406f206f701c181c3407260396037381bb4072406dd837ec0c92c9fe062b928401ece850802943284c092088be0d1f363b847da16a8128c159209c009be025e127480f78ca08446d814404f3c23ed0920ada20b9622858143e210a4264830182cfa5396111c35bb1aed81119058c27bc09ec0f67641481ef193a4dbce0a2885b64637a3ff892c88b96060b0306c0c1c0c1e060f819100c8a064603b701e501f3e0fbb03f701fe00b840c7e03fe22b5892d009b61b79b26ed09f209ef027b01ff90f7087c14312016d518dcc9bc55be22258199c866843352335d19b48ccf0334833580cd80cdb069b835e81a5c06c20693035ba488d24aa490c23ed9308c9964244126780b688499059f024bc3fcc07e643dc22c380c2a49aa482cb26a06cd411f11b768d9b07af2137031368a1f03e0a18903fbc86315ad5ab7c83892389d1b2e0d9b06cb036ec0e021059420d498e42d502d9d0e248d9706cb041642174b7ce11f68490507f236fd0dc28d9706cd81c001b34105941e90a9f03ff2fd450bd2063444dd01ca10e548e56472badf401b2e0d9b03670367c1b2c0dbf0375038180e0c0e270381036f820b204c9054f016d1420c82920a28856804db4828a437854687ff121041fee076c079303c9c1f3607ce03ee01fb01fb40fee07f7815a649e435b96be2d7be08028d9a06dd8209d08c011f20b10bf02086435ef2437c88c87ff120103d0c16200c648c6642daa31b90c420c466fe505b542a2ada0d0a8c8a7a2e2b3a120c65051447ff0a3ec2116105607ada26d81ffc48ee427c827bc09ec0ffa47b7a1f019218492a03124921820021ad11adc8ccf066d8343c19b404c65b24898e82daa31b992208d0f4344a1a29199e0cd60336019f00d2406960360034e81afc304a16f048f482daa1319131c84be22bf05b54637210c856f8b6f34667219a10cd48cd7466d22258199e0669066b019b019b60d3706bd034b80d840d2606b70b7800c480c5f430a0309816fe8c7b425f3abb87ff115fd20b2485e243683fe90fc88b0e246e9234d56f88cce43352333c19ac0d7a03612fd5863721ad10d6c8ccf066b035e80d842de014550d85c633416d51ffc48ac03e03230416fe8c270587018900c628d7a46bf2333c0cd80cce0345013197402263a0b6c8ffe02ec812f8188e05cc426322e981a1e868a454ba333c0cd80538035c835dc0d800d7e05ddab78051542fda080285b54637a3ff8143e4845242e921450b6885a916d121b30161c0dba06fb811f111ee90fa446f01944104e85284230026dc1ede87a14fef2eb64c43cbaa00800844e441fbab48200223e90a28ae6e421e021e810f62ea81743225387568844e441f824e8127622824407a333c0cd0866a46838343c1a6e0d7a033483358131c8d8f03612e9483512d939ab44100511f6acac43892389d1b2e0d9b06df836ec11ee847c4230822fc104e88da092124448aff0401447da1c491c4e8d9706cd836fc1b7610d84248211f111bcd872080288fb45b3aa2650e248e2742a08365c1b36082746df836edaebc16a811b60b674c2e10d88200a16d915ac48274258812c80f10078e03c90bcb9148e0a3b0783a2ff83f3604d646ef2377d1b2e06cc038902d9d0b6885a95b45056802193825a403215a240e41c810e448d9706cd836580e2c0701082c84239225423ed7b182021096e873b016ce85b45be6a77353cb8891607a7227bc20b2847809a0a36791b360d9f039101c64211cd6420a84adbe09b81eba10f718ae5cdc843c043d2efa87ff02b5876d41614080088fa428a319008d0c47ee443701214090c0b1b02c903a1d0e6884a81adc8897a35591af07bc80514636a91cac8d5ac7c7428c8b781197c3da5436021b050d848d864667819a419ac066c068781a381abe0d67035b0346c080085b547ff8263c133485f105bfa311858f684410210020f80b4c2bfe11f4c77923c1b1f010882093a23d147b9844ba339d0cea8ccf066b01ad00d811d4611f4c7ae4334819d00d100897449b824ec8f3686c2466b2c7b847d231b90d820c7b42d2018848f368937044ba19d519ac06be0c650514428202cdc0a38c684434e219a4362c100118dc8c7b431091e4c15fec78463c8357186af2333c1af418ca0b6ac784433481a301a3c06b504c78d6f816fe85da16f4281f1f25c35ec319423e9121e867c467da33f9199e0cd6066d835e80d6d190a080088fa428a231b908fc0a0702ce0f6958eb88ccf067f834dc1af406c41ae4014718d08475d441f010808ebc0c7b4360a19a41a6c0d5f06b3c750831086328db204008200233380ce406a606af01ad00d80054e229091d2119ac06be5bd10c6e63a582bfd0c480656143d0c6e47ff832bc2d3410010a2885b5463721a041a7406aa03630d7200a38c69a23420203d16fe8c7b421003118195e2bfe080088fa4673819e0112e8476423aa1164115e083e049b90139b3411b6c8e3cade0436021b091b0e8ccf066b0336c0cf0066a067f365f847d31bd48e208ccf0673819e0112e8476423aa11a88e2446e1121f0400422b1b648200223e90a288c6e4667019c80cf80d1706ad035780d80090f42b60281c7b4ab65f433ca19a41a3c098f0443ad72c107c0420234ba31ed0caa2bfa11f48468023aa19e10cf48cf746678335819b60d3f06ad035780cea0d7f02b60225d0882093b057db1a6053f419f1199e0ce7033c0225d60bc11d661800475433c233dd199e0cdb8c5b051442b4022796bde0ce7433a219d587048ccf0334833580a32050102820345c0d4c06c0068f01aa40d7806be04c7815386c3444a2677905144254028dc8c82304a433e233ed19fc8ccf066b0336c1af406b606c38b7a0163605920ef508fa4637216540b2c0b2e0241010010a288b1b02c901f851dec84a823480225d8d28469736c905f105330558862306328200211a80840df9614ce0459023b293e02b8c100119ce8675466783358199c067a023b211d508b2cdee159f1a0a0b243bda0be4061219354656044f2339d0ce886754667819a419ac0cce033e0355c0d6806c0068f01aa40cf446652320823e918dc8b1b02c91199d0b2a0b2f077b312d82ab4d97c6b721dea080088fa42daa31b910dc086f021c01214090c35cb2251031ed16fe85f905a30abe828a22538129e04a8051b9193d0b241cd211f4c641058d816480ef48ef61af78243d0cf88cfe46678336c1af40d875bd105926ca90400447d21140120e0484028a318dd095005921d4d0b1b02c903b191d4c8476433c233dd199e0cdb035a01b001afebf5611f48514463723ff86d2e439544fb014000a300519028a8281c0a0205042275b1449159c0acf02b4118288c18889f073381d541d76076003b281da80ed8876e2305b4aba28ec60882c8877083a8a1646237518197d70c16a11f48c6e47ff1168c8bb60e9b076d03c9c0f9c0fba07ed03fbc1ff48f6f55b49168509f0244422bd219a10cd48cd74667819a419ac066c0673834b819f606c206930225d121e8c7b44dd824dc126c0ca622b4018d55e2e0c3f04ef07c09ec6023e911f68c6e4637afa348b64891f027f027fc1cfe0ebe03c4024580c820fa643d9217a409f03e7122dd83bbd8b6608974673a333c0cf8068203600243d18f684684dbd0a9f15cd06b510c6c8d9b061b8387c1c4e83de0880fd128b548738075701e381e5e878442f4813e1ef1516910fe2aeb343daa13e05680ca728abcfa5e1ffc3de00ff9040047ff115781d360eda07ed03dbd56d22b6c027c091108af48ccf0673833b80cf00d0f034f01aa0112ec57d22bf81df911cc847562c2916056f95130a088210ab425a902f04c3c10018a8623ea0958105657270400441f05f30855c23e918dc8ffe033e01a480d2c06c00487a26ec18f689360653115a00c6aaf17061f81f0108d8277a0e50872943952365c0d980d9b06df8b6881c4e2f320b690401454f817a48a4c8e8f07670bacd0f6ac5344389238991c4e84f806cb81b301b360d96038b037f80e02072a1225218d9106c0c37061b0a6f86cb87068487a33e90cfc86690336033981a9e088742a701008107e08bb456f01561132c261e0b6caeb343daa1c491c4e84f806cb8366c0e2c0701039502a590c6c854057474520473ba13e1f944333c19ce225e107c221e69568eb7427c41ed87ff016500e8a0e8e03b303c6c0f900fae03f501fb10fdcfd4a0800889e4673a19d10cea8ccf033483358199c0cdf033e01a081a2e06a606ab81ad00d800d8e0337034781a7c06a90358819e80d120d47222c9120589ce858515c72c51d871e0476423aa11a808b2447243a2880f87ff81d201d9e0fcf7af10400447d216d518dc8ffe224a912bd0b28059502cb02cbc0e8a0e8e03b303c6c0f900fae03f501fb10fdc07f043da307790aac8ad702f4813e017be05f1200102dfd7de805d9077b312d9898008e6456f8105829a429ec08008aba455da17e0107c0c0e4407ac87814ce1f8608008476423aa1058101e883e021141d98200223e90b6a8c6e463db128510dc086f021c1128816fe85f91c1c855e9ae105b58200223e90b6a890f42d282218127cbabf42fc82dfd131e35be83b50400447d23ff8113e045002288399c0eaa0ebb03b001d940ed4076c43b701dc111cc0ad702f483a998004fbd21ffe4460223ca399c1d7607650767b11683b843ffc88de858515c7211d588e407487af1314758b1216443a8c964d1ffc0fff021a839981cdc073e03a081d180e908e96074d23a780ad2d2ae1cfead5a1ffe0594074701f201f9e87f042c8b6f387ff03ffc8778444042ca03a380ecc0f1b03e403eb81f9e87ea03f621fb80fe087b460ef30e4015ac04f805ef8ada456ba4314200143138200223e918dc8ffe07ff831ed194c441e444f8114008a20906073381d541d76076003b283b3d0ed4076c43b701dc111cc0ad6075331010164c0ec655b48ad740a604314109022cd961f410010b6ac403220a015190a6405310407a2dfd14f415161ffc0fff021a839981cdc073e03a081d180e908e96074d23a780ea28ad622020b9e8743c163a1f5c16d51ffc0fff02c290f850a640531029802a1816fec3e9421a839981cdc073e03a081d180e908e96074d23a780ea28e87456b0ada457d30efa080088fa4487ac1d4101eae3b42daa2ed9d61410010b6a8fff21e9084810a9c0b3b456f02ab90be2099605bfa20bc101e8a7a0a890400447d23ff81ffe0435021c039981cdc073e03a081d180e908e96074d23a780ea28556456b0ada4166c2b5d218a2c3e8200223e90b6a8c6e61d890e8510dc04380243031ed84cadf6211f485b546372121018f6c3a6429882dfd0bf20b460312be4b82daa1319131c854445dd2b82a1cfb0961b35423e918dc890f463da1694110c093e4200214e411af0736830e856821a4216140ab50e3a86ac1fc286e01dc20a28c38403b801fc00ea207d21af78964d129c094f5d0d435621b8437182002339d0ce886754667819a419ac0cce0353034780d520d471ed3a15190a8a8532053d080fa1b2c35a8200223e90a288fff0228011441d9e8b260753212a04d54239e080088fa47ff821b80e90b61f42c7019d51d0e8cd602982c4887ff90d25164c07c95cdd08fa428a231b91ffe0595059783f3d0b1c0b2603f0a3bd90a6004a838ab36545cdd0400447d23ff81ffe42c7444f8114008a409060483812101cce0755075d81d800eca0ecf43b501db10edc0770618682b5856d22b5d218a0b0f980040b36218fa291c09f02bf6197fab8c91d6c8bdf059f012d01d8c85305b2d2dcc5721a1840167c0ec6429802b990d5c85860334835182a34b8e82db431bd587cadcc460721938186ca9ea85de089e4673a19d10cea86764667819a419ac066c068b8355c0d6806c0068f0351c1a76051442daa31b97af60b7f429d01511131e35cb04cd231ed0aa005f9839d05144253028dc145c42e3435a2333c19ce089a422001d6509b8d8ce0b6a87595d6c8137016fec2db46678339e16b4345c0d800d8e04c790b50113484406c6705b54637219d10cea8669066b034780d1235cb0263231ed176c05dc83c705b64637a3ff81ffe4296460d818380c8a0646074f01d401dbe0f9f03f701ff10fea87fe612d82b584b2688fb428a212980950304a477fa19f10cfc84f90667819b00c6886a806a781ca10e54854e06cb8366c1b7e0e2705b3a16d10b540b36024821559167c05300fcd0ffe07ff90a451fdebfb81fcd0ffe2143a39b81e4e8f2f428a2964d094c04a81f8cb5528200223e90b6a85b647ff03ffc84c684350437021bc1ccc073e03a081d180e908e9a43a8ad87d19ce86744667819a40d680d1e04cd22f7c0be20b7f42ec82b58656a05cc45e70997597fc17e40a74157a84bc8f8707d741fc82390cbd5994509690b280f8f83f936164b2741ff612725938200223e918dc85950597815590a640a860407a110a0ecc1451094c094e04a79091c0fe007d283f708fa42db231b918de8ffe07ff90851843484fa04fd039f80ebc07c947cdad951179c05e4027c8173183823647038b238b91c5e889a43d8a365c0d980d9b022001c481cbe0ddf0370837581cb607a64264013706c3236995aeaa19250c0c0b5b6a253616447d231b90b2a05960597c1b382db23ff81ffe4208173723a380ecc07c807e7a1fb1179c05e46aaf0ffe07ff839f80ebc07c947cda2f380bc80ad620c741fa473f03a384b26b6165cdd0401447da3ff81ffe41e744530229c12340768476d21dc515ac41ea4b27075a426e0df55ac541451094c04a87d8f0ffe20f003e9883c43fea168c19621ebe84dc6ab7419260e62593847d231b90b2a0b2f155f08d7101f08fa463721658165e2aee11f485144637231ed121e849442a89006455d4d4ac407c14511ffe04a604a7812a0837684fa03e4ad95109f241b40f4d0ce7433aa333c19ac06b406a3b51d87ff9064d0f900fcf477b213e40f5484dc6b1541b04221029da0cb4da2c835a3ad9834b0400435a235b9199e0cdb0354033686a3c155a080085b545bfa14e80a8885320407a40190cd08ccf03348343c0d5804c645db0aba9b0fa2aed3116339e6c6eb9ba1ffc0f9b03f60df214b26b04a433e2333c19ce089a42212e6e87ff03ffc809c07fc074d03a6c0ed80eda079383e6c0f9c0fba03f603f681fde0fe747fd2c1680ad20ffe20ab212980a48052602560bcc90efc8dbf4370a37191b2e0d9b06cf81ca01c5e0e5e1222018d50c6cb6e803f222c3c63be3da54220102906cd03d7b202f0f5ba0a6a2b3c6f9084421b0fa339d199e067c182525938200214510b6a8ffe15b60ada420ac24441225241640efc84a81ed2a1100814a85210523904650d1c8d1e468fa1a45199e0669066b0336c199c067c035301ad00d100cde06ab0153882380b7f42f8812d86f94055844c3a2cd8107e05b44407a1c491c4e8d9706cdb73682db2176481a2173211f485b542db23ff87af640f84667219a919b48ccf066b0336c0cf00d1a06b70263c16fe899742ec8259c096805cc606983dbd0fc88c36189b218d9126e0729447321b3008ab037e080285b542db23ff881580b7f42ec81731598240d303f23037881780987508d012d41ede90ab461b010780c6c88274394a10640d9806f509d90d0f43442333c0cd20d1703400263c602209975ae5812d53754b2b130b8d88608008ffe205e0261d423440ba425a83dbd19fe86804855a30d8199e0669041f018d960ea8679047321ca1115f02ba0800883f2f9b0ffe04c3a8468096a0f6f4855a30d8088206364807a1ca160220d97192a87e4820021ad10d6c8ccf066b0343c1a35018a80e08400447d214510b6a85b6463723ff81ffe068e468f2347d0d208ccf0334833580cd80cce033901ad00d10069c066f01ac81eb6c07605bfa2e680be204b61be501731130ead9643000150012f4083f11242221d101e850c023f020bd0a388459064b0b3b82db23ff80bb205cc5ecb84ae47b7cf5ec08008ffe07adb01790d6886b646b72333c19ac0cdb06878346819b4098f04cba12d458fe42ae0b6a85b647ff02dfd0bb205cc5ecb83dbd0968099744c7a345d1a348ccf066b0343dcfe4100111f4851442daa31b91ffe40171ffd210d410dc086f021c01214090c0e66073701cf80e82074603a423a581d3c0751456b816440bd240021f7a01cd1095008974673a19d10cec8ccf0334819b01aae06b40360034781a7635cb04cd231ed0be20b7f5a55a145118dc8acf02fc82af9195e06540a390400447d23ffc113e045002288399c0eaa0ebb03b001d941d9e876a03b701dc115ae059102f48fff86956c00142923de19f7a03a99159e87320a2884a602540fbd0753414511ffe3fd707f301fd40e920768078f81f240fb20fcf03fb2f5e10bd204a602540c1290ef8ab8e033e219f909f20ccf033601a381a36056a07ff86b511b36072204c783d5d133484dc415f3f8d4687a1a210d128ccf0334833580cf80d17068f019d47f848738075701e200f1c079203cb03cbd7d680ad77d3f05145fdd2161462982b8e425402279159cfad67f1c3fb7456bbd8c828a2fec9094c094f02543f799ef202279112e8ace05678fa3408803fa3451f014880a48052604ab8d5e47ce2fa5e11f68c6f5fa10fa5d0bd23f460200a23ed7f2834ab420501224131e075a5ec40997873b213706fee8a3b639304015fa608fb856bbde0828a2fc910d6886b646678335819ce0cfb1fac21298129e04a815c70fd987ef63f7947cf81fb982543c3c1e36c12a7ece8acf056b8fd847ec43f6a427d039f80ebc365443e921e9909f2202102f4b624982521f207df01fc20ad2fd921f2e07ea60953f611fb02fb683f8cfba03f04fd6c609484fa073f01d79be6c3a380ecc07c86f9b089e444ba2b38159e04401fa8bf509f9334ab98a63de09ec60fc987d1a3ea57e9508a6045388f6847da31bd7e843f39427f027fc1e9c84dc62eb08fb4637a16640b342eb343892365c0e0c2b410acd0401447daf9a50bd23f2f1a55a102809123e5f427c3df98200a23ed08743f284523828ec62ea39da7d8284dc1ced05851f5a3eb3856b814517d7a84a604a7812a0571c3de01f8c23cbd5e5c84f91dcd3d8c1f8581f800ee20fa603a90f6cd0f008a47051d8148013de04f6269105e91f82213e81cfc075e07c38fbd1b2a4fb7d159e3ee81f7c239fc1d7c0eef427c86b511b3606fc101090c89f79a3a380ecc0ef6427c93a89825219f10cfc8ccf03360339c0d1c0d1b044d2c13d131edcde080285b6452d0296c0ec407c507d781de54042d5fa7db8876203e2abda9f6d3ed28753bec2847da31bd0c900e8f0767012301dee84f927313ecc473f83af81dde84f910109dcd8200a23ed7d8888a6045383a9d09f23e5e11ed3e53427c81cd5be6c100511f6840902453d809ef20f7d0113c8acf1f53a161462983eb417fcbeb382c88f2f82c881fc00fc0077103f883e980ea43ea91897a13707afc14986f9cbcca7bc03e9b439c03ab80f10078e03c903cbd0bd23de245238d554783cf6307d1a3e9603f883e99f34c23ed7d22891f02f48f861f454fa3d0bd2f8627ce085e97c91076203e28cc303f0423ed18debe7044fd813f813fe0e7f075f024580c820fa642f48f9c4564e0a9f02942ca701bee8dfa42da21b300d9c0e1e07230c9982d0c1499be94f9a1147c05220293012b012ae32df03b8bd9b9f3281dc40ea4df36080288fb42f48f94d08140489135c3d80836e236ed1b7c8d9706cd8367c0e580e27072b816d17b082d9e080288fb5be6a102409143d80426e039d9be6c31b90d800d8e6ab10401447da16d918de859902cd019201d1e0ece07d781230190c07f15759ad5e57be807124713a14980a3c04dc044ba365c1b3613980220036580db40dcf0379037b80e0c0716039301c040e54244a42b22c8ac416205cc431aa18d9109e0c5b461b0130811becdb60b6a8a470292028ec7c1687f1596a227b809f00b9a07bda1ed57b502dfe080285b65f022296814b6076203e2b5749eff01fc00ee20fa603a90f7d1ef5413e07bec3df91efc2f7d43d94f7d475bcf7b9639239da0f6884b4131d0ce7433a2333c0cd20d17068f3d9a9ef4234790cd206741cfdb7cd822c080f82daaf5ec16febda67b5d08fa4487354a8c3f214999684100511f685b64637a2a7c0b940c1b0307019100c8a064603a803b7c0b840c7e03ff217a418ce87284394a1ca91cac8d9703660366c0d9c0dbf06ff01c781c4e072203810bcc817de05b445b3a30390b540561024822a5915348b3e340d08fb4713b4f383b883e980ea40780425613a88292027b809f037cd473d239dd097c846a798a16d6159e964e112e8ce7433a219d5199e0669066b0345c1a3c06897b3507526957098f04cd217c563cc13e0186c2bab031b21ca10e548d9706cd836fc1c4e2f326d3305b645c783d6909b8c11a09b83d80427c012d075bc31bd0c6a8636432d357f82db2ca70653ab2af42e0328882f8812d84cdce00428a43ff81ffe0fe607f3a1fd40e920768078f81f280fb207e87ad93aa918df0fff1e61a1ad10d6c8d6e5af7a333c19ac0cdb05670339c0cf00d0f036201b0819b43ccc079f226e80800840147ff82a7c1eae8bfe0263225e87a72908e4717238bd0e3286cc06cd8367c1bbe0e0e038203678153c39310413a1050101e897b041f8babd112e8445043b82a9de92431bd73fe8a3f0330833180c92872c472d2365c0d98072006ef8303d09ac84d844cf81100088a08975e77810f0823c1001080288fb4637a3ffc153e097a02108f3bd211c85e9038b238b91c5e871943fb2263912f60d9703660366c1b3e096703df21b401b8e06ec06db037bc1c1c0732037081c101cb60d9e050f81241153c082742848269d0c0a05f50324aec050a4804f6027a81df10f6c88e64f338115424d416d918de8fff054f8e7fd148c0661066301925131c897b0396239691cb6872e44b381ef91b2e06cc06cd81b380dd80e0e038881c701c5e070504d3a2a780be805cc42a002b1d178e8c5616b5087b044ba1001098c898e441f812d4823c2dfd3768ae06080285b64637a3ffc153e0f57426e0eb21159c0acf05ff0f249147e06610663019250e588e5a472da1cb91b2e06cc06cd81b380e400ddf070701c441b340e2f06eb81c14211c0a9e0607ae4c4104e84141e4a03cf90be805cc5915a1500088a0ac742bc8b5a9dc6aeb6518fc2a7c667630b9199f875bc77103be21e150f1a578f6060943902365c098cbad906e7838180e0c06895ac722a7819ac05d978db0a9f0847217941c5c8e2f426321b301b3606894374038380e080cd6054f019d472623b8d4f40bbe782002100511f488fb4637231bd1ffe0a9f079f2ea9d0bd2108e43fb21c591c5c8e2f42632365c0d980d9b0687a1a210d148720070701cc80e080e5b0667819a40cd80608454f0333819be067c0360033bc19ec0d7e02fa8e4c472843a2556f001925104eb947051f0e010194c0414024821df118f6880f5da4212440c240c260487a22ec119cae4a080288fb42daa31b918de8fff054f825e8767a8cce43352333c19ac0ce706838343c1af406c204c72259c77ce0f3e5d53a17a4211c87f6438b238b91c5e871856f00365c0d980d9b036701b400de8072006db037bc1c1c073203820396c1bce0608454f017d4726239421d12a1925104eb947051f0329808280490463da10f8092a3b941d8082dfd137e096f027487b68265021ec09900897422009ae851d81480080288fa447da14510b6a8c6e4637a3ffc7720897a1d9ea135909b08cce4334219a909908440022281110199e0669066b0132873fe84904413a339c1a0e0d0f06bd01b101a0c0cfb0361017a4211c8491021f01050112e898e4487a1fd90e2c8e2e4717a1550154e096716f00365c0d980d9b037601cc81cb609a742fa81925194c0c7b5dca02dfd0c22096f062fa32690f6c8c3f028a813d4197687be42d10276c49f416d516dc05dc122704ba9dc48ee343b3cedfe0994087b0264098bc44bc64c033ac1ba91bac8dd746cb8366c0d9c0720071781cb94b64100108028c6e4637a3ffc153e0f3e5d53a17a4211c87f6438b238b91c5e871842632365c0d980d9b03670343d0d1486f40390038380e640704072d8379c199e066c030422a7819be06c006bf017d472622de00324a209d194c0414063da203d769086100309030980fc487b64463825d809ea09bf13af08fb462fa3199187e0cbb42d60124109220af602bd0c1d421241001080288fb42daa31bd1ffe0a9f04bd0eb3816febad9079f2ea9d0bd2108e43fb21c591c5c8e2f46cb81b301b3606d00390036d81bde0e0e039901c101cb60608454f02f7c0bea39310324a209d194c0a260c182105009b0899f02670203d088004450210825ec092087be42488ebd10aa43b01427a81ed925729225030a364c847da31bd216eb804024a8ebdd0cb40ac742a482a3841dc13d119768b5711bf0c6e47ff8225d19ce8674433aa4b00199e0669066b01ed90d4c06c0067781aa40cf40689027a8153818f6b7ca085ba156170080b3703be222ec473421ec096c05f104c72343d0d108ccf03348345c1a3c098f09990401425f025f85d5e904742222e3387ff8eaf46d2e07f652c9817a5d53c16d50bb805a40cb1065842be0abf9d553ab482c62de8828a21888143604ee462fa147109c226ee11f484c64687a81e96c802f2a4667811f85cd4843c60eb097a754b06610663064987ff8e7fc79f410010b6a85b64637a3ffc4b260f3e5d3d21978147e06610663019250e588e5a472da365c0d980d9b03900377c0e380e2f08470156874588bfe02b5020fc12fc0c0f42272bca816fe85f4033aa2639173e05cc466b01500178e86be7441040047ff82a7c73fe908e438b238b91c5e8d9703660366c0e400ddf070701b840e080e5b054f0e8d0749eb56b5b200e8c819ce86754960026390f7c8ccf066b01ed9199c067a027a8e8957008077c5d290411d082aae020800842102c531858200216d51ffe3a2c44bd820fc12fc07be42272bca866ec0b7f4673a19d5131c87b6466783358173e04f5036001af8744aade01c02031990b141df214760a3e744b356b5b200339d131c8ccf06673a01973522ff8087804d84823a11005e4a333a17fc056a1ca1018210bead86e187e317e0a288fff0253012a06094877c433e233ed199e0cd60687819a80d6ce8466fec319a1ffe04c644c724ae40f6c8a0e04f78e8040f7c8fff07aba287c0a508df646cb81c5884741001241c16d672e68a3b029039fa833512b98567b56b87ff815a81eae840147ff82a7c6b54b1b406cd836680dd207010717838d86ffa87204390a365c0d980dde070301c180e200dda054f0e7490d6c8cd6067d8c12817fc39310413ae5ec611889ee027b01fd90ef8858a6cd1040047ff8e68d159e36401cdd0d5ad19ce86744667819a4199c39b24354813190880337604c721ed909ea07be44bd812f83614203e0a288fff04a7812a05e22077c44f784ae43db416d50b6c8fff06670131912f404d845fd0173117340b7f425f04ae40f7c84f50f6d0401428a216d50b6c8fff05ff0e4c4104eb97b1915815990acab08c42e6216880a7009ee027b013d4173405f404bb829b8729287f643be21ed916fe85d8443b8b73825800c460254016280c2008975052a11d9115cc17a080288fb42db211140920843e1ca48e53c2e64100511f685b647ff82a7c1eaeb92f45670d6a963680d9b05ff0aa406172333b0717818250e40872146cb81b301c0c0706038801cb01bb40a9e1c988209d728439470248210f8729205cc5915a1500727484d4026829468107415320be80977134f08fb4289011140a50893f0acd08fb4637a14240a1404904324a11140b58159a18deb22b42a006d81088a250c4563a19680b022d6a0a8204440acb051447ff8d7bc723284a60254028dc6094877c433e233f9199e0cdb06bd0361c723c056a6bcf0fff02c281640571cade80fc508fa447da16d9153e38c4443b810f010f4056a1ad52c6d066760d9b07178dff50e40872146cb81b301bbc0e06038303768153c38e545cd0173117f438e617950113919ce8ccf0667019f0208e890f449b012410a1204c647ff825ec0f7c8a1f02942e0100a80077c528621615bf6c1101915c16d50b6c8b7f42ec817310be80bfe1c6ca25e8097c231f1b4faeaf9c6ba767583acbca8089c89874673a19d112ce0ccf03348269d0cf806c0034001a100a000522051d014240a14382409750400447d216d5113c8ce7433a219d50cec8ccf0334833580cd80cce033e01a080d0a0d57036001a000d520d76035e01a240d7c0d3b17372e211110c04420487a203d5bbc0b7f42ec81319080088fa42daa31b91ffc0fff02ee0263925720967020a820b80f6cb82a063da2f98194c055942ce0249c0fc48c2e1c4401fd95bc0317e18de8b1f15d58aeec324c16d5709e8b6e1be501319080088fa428a231b970dc863802f8015651674064c064b0243d0a38849e050d06261108c25fe080088fa428a231b918f6b8620487a16940a1c093e4210811b04bfc2639080088fa428a216d518dc85ce025c01565208e892704230e1480a388cae06578abf86372329c0ca82afe080088fa428a216d518dc8ffe05bfae0dc18f68be602fc8e0e4157e85a5065781950121e851c44938156539c2882e131d05b545dd04c68200223e90b6a8c6e431c07385098c898e420a82ee8685cb82a05a3890f828a22ce80a0a12526ad036f41826ae6e847d223ed18dc8c6f47ff82a7c0c12872043912365c1b360dbf0372838180e0c072c024822a780c92893602d603298121e8566463da2ce85baa330a025001f890ef8859021b108fb4254825582484b78028e418505bfcd6a954e605b64304a18290be80bfa0b9904ac65eb05916b1505b5463721888188e0c7b43088b7f87ff8d5543f94162823ac100119ce8675466783358199c067a1795880f823aa94ec57dc11a0110c314b5bef044e82342f9e8673a333c341419b8417c21e808ec89260aad0b7f4298ab26994685cc851f0148812ae04ac65bf0ad6608d35905abd0c67999f8f5f95ae866c051f6d2920b6a85d0131d0400428a216d51ffc0fff07fb81ff01d340e9b03b603b681e4e0f9b03e701f701f7407ec07ed03fb81fde0fe747fd2de2909f204f804f701df91ede87c04254026d86bde3795421e0c221101e88cf050d0c1686ad00cce43342335d199e066903360343c0d0c0d2e06930dacdb79c1001113c8ce7433aa333c19ac0cce033d0203d08b008d65725377d426c8de0c1ffc0f5b5b56826ddb57c14511ffc0f5b44db81e856c78dabe1ffc0f5b4200223e90a288ffe04db0d7bc60b437594253012b05e64877e46dfa1b851b8c8d9706cd8367c0e500e2f072f0db546dc6843c18442203d199c8ccf0673819e0089c8937023aada89b79c10010a288ffe1b8f22538129e0a370517014606094b6ad5844081e80cf88cfa433f233f95e220ccf0334819b019b6080f467381a380d5006ba06c78346c1b0e361f44c78dcd00f4284b5132f072c039536ca82daa31b91ffc04c644c724ae448229b0a47b7a2adc0ab804be02ee028380cb007c0463da287c5e48864a12222a9cdb0dcd5a06d5eb6b746cd838bc0e5436f24396239791b2e0d9f06fb03718080088fa447da16d51ffc36f35b7a0b9a9087830884407abaa0126c0cce43342335d089c84904667819a40cd80937049d014241a1e06860697034986dca14a26a3ad5ae0ab4dbaa1ffc36d51222018d90c6ab6e803f22dba40ad2ab5e0b0cda7618de8618196f3621850f8dacc3e041001113c8ce7433a219d5199e0669066b033380d4c06a906bb01a244d94203e0800b56b4673a19d1199e06690667019b8101e843c1222016d918de8ffe031b218d56d7e06494627817316c420c366d790ffe030c018640fc88f6f45338117012dc20be0dc20e27072d815a5b4cc1319131c84be17550b7f87ff0964c3d0c1451129c304a5844019f119f48ccf03348339c19cc08876c3f0ffe0256016243bf411002274c77c3f24d4940a8c84005b3a05b5847dada4c637c3ff81ffe2b911b470fe782da22d9d69ea85120513104987ff819980cc81fda0d448d464667819a4200c86a9021e014c82ab410010b6a854642a2a14c86b46880f45db833390cd48ccf066b035e80d842de00c650531029902dfd101e8a770c450cce823aa10910cf08ccf19bf337a5abe8545835a21ad91adc8ccf066b0336c0cf00cfb066d011d508ec8400447d211a008d4090f422b080f8200215196926d47a11f48514448703bb90950d52a08601de2199e067c609505d14344219a435c425ec12dc203e10f604b404cba5d804c741005084a042811ef207a44432f2a828a2964d129ed8de080288f6423e21098238c21ec6bfc88861345aeec82db22a7c6aaa8bfe056b081d43ba0236d0304266c05bba05d202e622a78177c159615ae1ad446cdb57282db238bd90c414511134851a0899045e104f06fc6a4f0b165bd105fe051309af83090c7b820021451129e05181825219f119f6867e4667833580cd80ce7034701a880cd40d1b1af60263c1134b04f44cbad799105c053a0a8935f55825219f119f68ccf066b0339c0cd42b7c1135089b52c9a339d30feadf219b60cda6bd92e79421e021e9774c100110b6085f101f087b079bb0889ad89ad482daa19f119f6867e4667833580cd8068e035b0346c6b7e2dfe169c0bfe056b07741aaec124108bc11f211f68c6f43708389c1cb605b24324a2cfc23808512092105144282017c84cd41451140ec54a11f4b5c002ab21670487c17c437601332110c4286131e05f1025c84cc856bb5098237016a0583c339d0cea8ccf066b01ad00d8006be5fab05921d4f0d9b6b550400421e0c221101e84686653187f1af50c6f43910396c0c12860a42ff2e3486bfade8828a216d518dcb52505bfa14c40a8c86a243522d5a1199e066c051b01b001afc0c664319218440c4231ee17fc0ad60c1305b547ff81fc80fe82dfe18de8bfe056b0ca700b6886094391285511b36064e57070a1a121f064e0c930e8666390a766a4b0fff198e87f68e76872a87ff83ebc0fd087f1456bb20887430cc703f04389dab84d538407c2d9d0b68909a428934f58ec1890f9997222790878bc0e0d448d474667833580cf80675199702279089c9d8f043d307585ff02b58563c3ffc6aaa1fda0cd219ba0cb031ee0b988ad656d30ad605ff0ad74304c3ffc1e3e8ad630fd0b3b0aab06690cd10c6e45572325c2ab423e918dc8ffe07ff813e813ec09f7027e027e81cfc075e03c303c3c1f0c0f8707c781f251f2c0f9707cda3e781f3e08fe0240818e818ee06661a7703bb909580ad76a21043c029901131217215120a508512216f0400435a235b9199e0cdb0351033698a4c14c8407c19d10ceaaea84334833580a6406a9034481511131c853a36150508030c86529a872291cc7bc1648ea6cd3e869f6b49a1a50337a847da31bd35a892dd084724e8d1b3605b445b3a12880dc20e5b0c4da32e8824cd1d1080098c0041f815153120131a23808b56313705b445b3a426909480b56238104721a3802b58694685681a55a161461068b1b03e32d16c305c34c64235011d50cf2867a467b219a419ac066c034a019d40d14336603d8a1e990800b33f199d8bcc8098c883f04bd8225d0f74887b027a8287c62a01e6a69788678433d2333c19ac06720803219d408780887112f0400423b21164101e900643342333c0cd20ce7067301e99110e348e044ba21ec3cd41241087c209e56d22b6c15ae8d2910a4c2f32505fa96c882b2e389a39b489833c2d27833d41a891a8e8ccf066b040190cea6332080086b446b72333c19b60ce7066d18cd8200219e81a8e047542110545999f8bcc866760b1b19a407c6828a226d80f4c8bfe1a410ada456ba75a60b0a347e1a3a210f17354100108d40475433d233d919ac066c033a81a2858fe113a384a100209b209ba12c9879a85678d1790a2889b668d50712599c871482c5014511ffc0fff182c2333c666686764336034ec0d9406600a39336803e32d16909b81e9a080085145a1581f49628a32f51a1d2100808783449427c01ec5136c096e022c022792bf0139615ae05e919ba011d908b033b803d8a1e69186e0a0e1a1a818d916ce85b442cf32fc9a182145166b48ccf04db3058838a2cb2c234686ce072332dd828a2cdcc23ac16d5157e8bb631313374023aa11d967e2b4211a0e2cfa8670086a24667b36c8200214510878041504db2c478200216d51ffe33f359bb21108677010064407a333c0cd08cd7466d2349c0d3c06a8035801ae80cd2066c066d82cec1abe0d5b06b7015b067f033fc02aaa2ad8156e338d311105b5429a21740173c139a0b6a8ffe05f322e6c0b9c139a0f62b359677733ac427002c6c15ae33e457992ccfc3d34339d0cea8ccf066b01ad01a8ecdea67ac051459ed822ed19de8669033a0113909b4cf660800840267ab079a45070cf343d3411080f4cb3b803cd228399e6c3ffc0d5206b1059d85568637accec0a5085120513083140b688712438a2365c0d9c0716039603918211c064942fa860a86170c66845da4019199e33ba08008514426d021ec113c8ce7433a2333c0cd21006468f010544cbc10010b6a8fff03d8a116066b48ccf069381a780d4406a8035801ae81676338019bb21108101e8668466ba33690cd2066c066d8357c1ab60d6e02b60ce3416fe8a7b6717061404b784e682daa3ff816dc0534062302be9156e055642aaa21ec5f34813c8d1c100166f48d6e466d8336808d4203e0b6a854542a3214e8b8ac1451136c74120a288678433d2333c19ac067504db333384df04f2880321451088409b6089d051444db3364822d018544e742b5c66ae8ce7433aa333c19ac067a023aa11d908b2046a200d04f5023487ba844f211390878087b0221040190f349a5503d32333c0cf0333b199f8bcc8668ec1626106add0023aa1ec511ac0a0e03dd2287c09ea14a20dc2b1b446cd838bc847437d91bf48d97036701c580e580e46084731ab844f2113908780442200d0468121f317b11f5089e4227221e8110c401a60ee333a080285b642948296814b6074103b103eb81f5e331c42c282b598aa431bd5e3205e9054b21c010e028d9706cd81cb01c4e0722084d22d9d0b68860a45ab1d538567017a55ed421e8115c04944340219a40ce8067902262239908800466094b0ad615ae860a85ff07a88637a1ca10e548d9706cd81cb00df84a0a080285b6451f014880a480957196fa296c0a5c0e8603b101f141f5e2f32437021b301c1c32e2178cb1d585af82d7865161ea215aeca2a189e19260b6c8c6f4304a182917ee05e002fa818d56440192618de8a9f032005b2d759cbcc91b7e8d97039001ca18e7c16d91c4e871446cd81b380e540e46651f32ba054f822385d6a85f40390a1b300da80dda043f09a6975aa17d012ee07214d9004d1821a839995b4cb9a90878087a1774aed982db231bd153e329d439021c850e44b21e06cb81b301b3607160396038780e5405cc431b230bd5254c8c4637c16d90e248e27438a2365c1b3606ce038b01ca81c8c328d02e622f380c6c85d40c1505e402fe060985ff0ac782c88c82193a416d918de8a9f039021c850e448d9703660366c0e580dfe038081ca80c6c86354627817880c928a96430c0a6f99060c8f00bd208fb4637ac91113fe0ebe032083e3964ccb21e42fe0150128642a7c0c12860a42fe0c9551b2e0da7037301bb00e000e3b0394018d90c340c3705f7a947d036410050b6c8d96038481c580b988535030d018d90e528e56436601b381c2e0702054dab26854b41005111c31d54205020681d8eaa901537b2328200a23ed111c048e0204810300e88aa901537817a40868c8560c14b2295335a326c0e2cb21f0c6d05fc02a0056582db231bd0c12860a45fd8a9e90ba80649431b21cb11b2e1ca20b6c872043912365c1b3607160395017310c3418da0b6c8a9b454d214d40a802a8e02e62a9e82dcc1c5a0adcc7da153e070e038931e082db2bacd0bd207124713a1c511b2e0d9b036701c580e540e46031b218d50c12860a42ea017802e6423ed18deb1d844ff839fc1d7c064102f483d39153e0bfe0304a75bc135e87214723294310ac406cc0367038780e2805a10b61051445678c56d145e31c14234011a98a1cc7281cec075a1799236fd1b2e07200394017a418de8609431b218d50cb2b0ca638ec6a60802b17711f705b64370ac6d11b360bce02f2215c847d214510a2c0a2f023aa19e10cf28ccf0334819f00d04068018a5b06c86dfa1b851b8c8d9706cd8367c0e400e2f072f0182562b2182a080288fb58d28c5dd799410050b6c888e0205020680bd20bfe15378aa400c128434039021c850e448a9b46cb81b301b36071606ff01ca8504a8bae0c6d0dbf4370a37191b2e0d9b06cf81c801c5e0e5e62d508fa428a226d808ea8678433d2333c19ac067c033a82279089c887a0443090f821c810e817fc1d6f135f0dbf4370a37191b2e0d9b06cf81c801c5e0e5e52d905b64637abad40b9885e90304a182917eeb8d2080088fa428a211a008d431434503b0b098390c1cd830416d918de85fe05fd0999c324c1451136cc4be0b3808b609290a0e0a5105aa0222856682c887e082c887fe844302d1c49f4203d0a64151a0b220b1b1f9d07d242c707c68200223e9626c080f42170116408ec8678433ca333c0cd2067c0340306c847d233390cd48ccf066b033fc19f6c1b20a28ab8e42540c1696106059103f883e980ee2075203ff01dc01e5c07fa03f003fec16360fce42180100111f485b5584122b3c617230c0023aa3d7d0cf08679433d233d917fc0ccf0334833580cd81d6f06670337c0cf80682034901a580d68066e0357019d40d1430d9421e021e810f60552055381120101e890f47a3ac37c0f848a1f187082dfd61c607b94507013d40a508df646fd2365c0d9c07160396039194b6411680c2c2b9e0a7c097e08490514450d025ec127c84f0457b84248200a23e9112e844018610243d60ea893a020a0299c08b208274417ac3100f8485b544b7012e013760b7f462709de850f8130026c4100158fec2a211f4846802350c220617430a8121f30af08010d9646cd236791b2e0d9b06cf81c801cb6071952d9090f433e233ed199e0cd6033c019a85fb211da0800851442daa3ff80b3808af18422b67808ec8ccf033ca33380d4c06690407ac1200cdc0680035481ab81aec0a671808a20bd0ab08ae7428282e7c5f3416d90aca84d845e31fa58200223e90878087a2027067808ed05910fa50591079702c6c1f9cb07218398bf98089cb04f182f0c1d5199e067808eb040052a488fa98358400821e01164113c8675466b019e823b4c044487c21e8115e089e4673a19d5199e0cd60667019e8101e846a11cf304f17f3044e8200223e908d0083e3b0d0ffe02c88ffa87ff03ffc1a6e06c803301baf833c0339808ea8468110f04005788aefb821e021e85dd2bbea11f4ae700a2905b556c40c6e82db231bd0b9005c902f502f6817b605ee05ef03238191e0e9603a601da81dae079007cb81f680fd407f902e08171018fe06420891a468c0e4087214391239191b2e06cc06cd81b381b2c06da06df8373c1bbc06fa038301b501b9c0dda037c838781b760dfa17990be710b0a2fbe17ceb005843d01670115e1252199c866a466d2333c19ac0cdb06bd01b081adcbf560a28982e17ec228e85f420592077da12a016360fc757fc0bfcc0b223fda11f68a9f0244012900b422d9a11f6849042488bf98112e844002b2a15990a7005a212e403dfd143e3d6a080088fa4673a19d5199e0cd60667019f00cf4090f423aa11d9119c0459101f052857e98164877dcb7816f4481f033e423ed0a2884a8058d83f1d5f8a04904507814241edc87a0422d021ec5f2211da11f68a9f0244016845ec42d9a0a8a8a7731770514451d814805f3a2fa104db0beb81df68b26027b027bc163c0ff647bfa3db940b83f1e0a2884a817d183dfd09ea09ee07b723fd95b9c2dd0058d8fc797c88235823ac21dc10f609a60f4117c308eb05925e8b05b445b3abd181efeaf8c451d83d69080284d644d7a10a44c3419e919ac0675044ba11017b0c1001080288fa447da14515e942f60077da12a05ec804904c51a124409300499059f0289d134c0fc743d02136810f608d60587811d50cf0867a466783358199c067c033a8243d112e84400220826b90aca880f442b2e33847da1290128e09af1eb508fb454f8bd49091004a40251016850a5088f6423101184142eab74025e04d28200a23ed0920892f023e223d9084c0b4e08e308fb442b810c02e283bee5e883d6a08603bee11f68514450f826bd5e628947027a827b809ec049047b723fd91df689b6059f010c01f8eadce5ba12f1a11f708fb4c51a251c5b3c3b99095861fa5e0c16d6119c11d60a288689503d23358129c97465886113a11f68a0e178ba1ca10e548d9706cd836fc0df8052842552eb687ff82b5c3ecc31bd0c6a86364314018a45756ae6e11f485144667219a9199e0cd60673833ec121e894e0443044e85bfa12e812fc13160800867c467da333c19ac0ce70335011390884203e080088fa428a216d55db2aea8177601139129c207a0487a13190cf8ae7e20db08fa42210221883dc100111f48514435a21ad91adc8ccf066b0336c19ce0cfb066d0243d101e894e0220844e8200223e90a2885b55743225385d50044e449d01104127609370407a33390cd08cd74667819a40cd80d0f035101a181a5c0d5f06930356c098c898e575502dfd177405dc02a2214c00ad8160212ae12420be80bce0c1508fb4637a16600b3216c21ffe0f5743df22ff8143e13620b6a8b6e5d3704004673a19d5463e8ccf066b014c4199c068906a381511101e8846098d097f4298825bc0a88854644dd815e84ef416d55bc02e8d45b702ed80bb81ce6097505b545bfa14c4173e054442a3215e862fc100111f485b5503d0243d098c867c4e60a333c108c097e035118b082980546847d214510d6886b646678335819ce0cfb044f22538129e243e0a28ae6a44a70253d730c227919ce86744667819a40d4c06b403548153972bc100111f4a07a0487a13190cf89cc14667820fc19ce226a0b6a889e52c98339d0ce886754667819a419ac0cce035301a101aec068904c724ae43768a41105b704ba8880247996e62b86570a418250c148bfb02fe02f7c5648b25611ae10920bc80bce0b992e2b4523842384cd685d20bea19260828209e11f6a66b0304a5b1017f60490560590d796e1216d918de908e17072afd9587cae1904dd0193816ce85a90324a1cb11b2e0e3b16ff0addd06ec31bd57ecac3e44dd019396fe431bd0b688b675656019380b5483fa0b6c8c6f48470b1e157ec864e04dd0b7f016ceacac02d4819250e588d970723830ed0ba80bae43310c6f4389238991b2e06cc039601c7857441926161cb7a211f687124713a365c1b360dbf06dd8124111ee85aa02501f9c82daa31b918cc863246138184816fe862018f7051455b80c6e825c098e8637a38190e0a8d97036701c480e5c816e177c17320a28887a028101670116e12520a2884a8508706784fed0cf6961f218d90e52872a43660366c1c4e0b6742d4816a96d1416d931ec108e0821a215c597c2d0502da22d9d166c05a202d482d380b542d6f42fe02ff80ac0056102e622a5959820a5f02ea829b80c14852116bc018d85b0e0f5f56cd87a4847da843c637c37bc1c9c624e0a288a070457abbf83ba21451095007a942c624fc8200223e90b6a8c6e44cda1a390d228ccf066d81a981aac0558452b82cbc17ae153a11f68c6f56bfa2cfc125e064942762af6c396423ed09208dbf46cb836bc0de8046409d907284394a365c0d980dbf038301cb00e34073059a70401447da16d918de8c0e4304a2f7c193e04d9028f0148409b809ba0324a83f90e588e5a472da1244125e0d9703660366c0de80e3b0394036d80dd00def06f30addd0c6c05c016608175409d80a9644df014e0109e0827446f81308082804f2169e81dc00ea20f47569307b9828a2b4295a6e8e87439a2b48c39e414514972ad2f42540146008942b7f47532d2296952b4991d4c8ec65693875c95bfa3ce90f32858c4b910514443d8140569141631683410010a2885b5425a0266d0d1c8d1e4667819a4199c067903440261d12bc2d0b0407a401921488f7747d3a253808d8045a5725097b0f4b051443d821dd50b1404a84b910401447da16d918de8a9f044701c491c4cabf106cb81b300dac0dbf06e781bc81bdc0e06038301c980e580731037a81c680e600a9e14b6214780a4204dc16698303959108425022321280104e85aa020d010644b3484ec053f81500137c05cc4261013c817ce0c5a065d86498200a23ed0b6c8c6f45fd817f0180e064942e62b1f9167e049042d50b3040bb08a8f0537093d42b2410050b6c841a534d0c6f565621c491c4c8d97036601cb00e60296c42908137013742cad45fd8301c0c92abe90ca52ca9181d05b445b3a16a55f4c10050b6c8a9f038923899590c8d970366016780e120e17038f02fbd48f285d50427829fc104e8adb020c8aef847da16d918dea66b02e621925409e0e5e42da2367c0954095706e3049082b2a150109f4b20d0b542c814b3510435340229fc151eaf8e107e131a18de8c0e432929688200219a8be6c5f3118fc10050b6c8c6f44470b10857ec8526028f01484148e04dc04dd016d10e248e264713a365c0d980d9b036d01bc80e4c072c037201c781b4c2ba20324a326c181c85fc02e6230e8175c09be0c7b0410d152c8541021a22b1814fe0418020c8315c0934251302382bd386a38546844f219d519ac0689131d0ccf19cf2c3f45fd8ade4304cb0e8637c31bd58442c1556152b0c830fc85b4452381c490c148d97064da8e8847da31bd0a4c04aa04ab8182909208c9b418108fb56092389d1b36072a031b2291c49b6182617f605a90304a16c1148e09ba07132389d0d980d9b038f01ca8574418da11f6ac011605816d10a4804aa04ab818d90920910a0e510c6f43892389d1b2e0d9b039601ca80c9286364523a66b82db231bd57ec852602da21c491b2e072c0324a326c185e836e0b6c86094305299ac0ba8a9ea0e248e2746cb8366c0e58072a14b62291c31b4167818dea0c54324a12a80b54851e0e248e2646cb81b300e120e172c6504ea46f72365c37a410050b6c8a5a052d83a181f5e2b6c152d08fb42db2ad7456d205cc55e4a14980954296c505f8490847da16d10e24a04f46cb814781b7e06e50248216a8252c11d9092886794334868082db218640a100636439421ca51b2e06cc038b01bd40e6005cc427622f9c08aa2b88092905b643962396d1b2e0d9b0394038bc0c6c8c360b9905b64637a2a7c0c7c0bfb0607217505f7c1864324c1ca11cac8d970367036580e2c0702082ca44a821808e687ff019980cca3fea1ffe2b8a03be22c9c3fb416480b221e021ffe0b3602ce019490c301f8a0e5418da096c2dfe0be2266e0b1411da1e6c075809d40ee782002217810b4203e0a4c0a4730fd0c6f454f8327c5f7c23ed153e088e024c087e865f20a6828a21568136cad5a11f6870055ad28fb95b108fb82db231bd0c02060054ed05f502fa2a7a8717a66c11b3604aa04aba07d847da1c8140ea8d9702550255c1b7e124211f68c6f47ff0acfd0b30059903c703ebc1fae0fda47ef816c10e24871446cb81b380e2c0e4608470ad000c128bfe1ead04dc1ead08fb4637a3ff855ae89fb027f027f813fe073e075d83af81e1c078803e201f140f980f9a03e721f400fa2091703208321c564a84dc1e9d05f1155d2b0b56470b36155f2b2145ff0f4e8200a14510c12a50c439021c850e44854106cb81b301b360d96038b037680e02082752252947c10ae1059079b29a90777c1005153e108e42f482f3c0bca07164717238bd0e3291a306cb81b301b360d9f037601c001c76072006d7036d80dd00ddf06f7838381c9c070406cf02a781e9c8bfe04d7a182108880bef4413a946855c60a9751c7a51b853f8158818ae088e05b3a15990a4804ac02232237c09aca5d0130d0401447da31bd1ffc0a9f14b3a1298147c0522029201498095404ac04ab8a89508220412044f8229c08a80e6603ab01d780ec20766076b03b5c1db48ede076f8102810340ea755378aa4054e4908e42f4817940e2c8e2e4717a1dc508600d9703660366c4b26072006f7838381c9c073203820396c0eb0875a454f02ff80c1085f50324a16a419768ac7453f831690b1404f25308825e826341c0154da1c060b6c8c6f42a0017312346071646cb81c800c12860a42b08327c2d8416d954f4060943902365c0e2c247942a005cc82db231bd17f605fc0324a17311cb68d9b1c5f088e021a010c153441b491b4c8d9706cd81c580e58072252d905b64637a2a6d1534854015238a9640b9887164717a365c1b360720072d8a5a0304c16d918de8a9f02ea814d40c1487204390a39191b2e06cc036701cb01c3c07140324a16840b5216c20b6c8a9f04470a8c50baa053505d702ebc0c148ec74390a2c3c0d9806d406ed01cc010fc09a7032921d61166c087b504105b6454f8468c0b98871646cb81bf80e400a6f4304a16780ac216c2080288fb42db22a7c111c049046dfa1b810dc286e246e32365c0d980d9b03670367c0da40da7037601bd00e000e16038701c480e40072806ef838381b34070a071781c141cbc29f414f622568096004b2073701d540f14079103ca820581dcc887e026801e090860964e080285b644470296814b608170207010d054bc10050b6c8c6f47ff02a7c53160ff703fe03a680ed80f2607cd81f700fd80fee07f781df9153c043014e0291104b260ffa47adaa7150c94064942d481804531a0ac742b3217310a82044005cd0209d089c8414463f27ad421e021e84eca2777089d05b647ff091294b2607a154d1a19284dba8f5b443b810f010f426ea46678339c089c844014d5817310a8006000acb040142db217d8134e897705d78209d0a822a5a080285b64637a2a7c0c9285a902d821685531a05cc429a82a5914fe0541110622b6c104e8877020c8106815de85d4134f054005ff8ac782db231bd2246296c460b0306c0c1c0c1f074f01db80f280f9f07dd81fb80ff00eff431a01ff90b140430130881319131c897a04b383d79217404d84275011003a081ee218de908e0304a99ac17f619260b6c8c6f47ff0a445171e05c802e4817a817b40bde074b01da81dae079003ed03fbd0ff205c102e2031fc529a870146cd81c88224684dc1eb5292a14a4a10c0408c3bee080288fb428a23d6909b8112348d181c810e4285b445b3a365c0d980b4e02d5036580db40dbf06ed037f809208499024c02cf8134c20f643d0210204b26a0ad02540efb847da145110ae0f5a426e0448d234607204390a16d116ce8d970366016a81b2c0dbf06ed0416409208efb424c81260095009a612c987a08200a16d91ffc28e642948296814b6052e05cb81d040ec0076203c483ed81f7487de07df0205c081c2075147d8a3e854bc9a290adc145118de888e042b81ea109b80bfe103c0182151ce84720254010d14b2606d243ce2365c0bea072c0c93203b0ef3051442daa31b918de8ffe1333231f80c942873442b8a23c1fee0e9a03b603b681e4c0f2707cd81f700fd80fee0cd8041584d14244a522203fe90860085a042f01df921568cce4334219a919b48ccf03348335819b60d0f06bd034b80d840d6e063da32f8515484f604f781f011ede8a1b03110317d0c280b7f425f01311138c13ba08028ffe144a02d9d1c4e8d9b06dd811f1513285410413a188408c00461062fa3dbd0c2a1f920b6c8a9752cd22e980bbc17321ffc05aa107a0188423821f925100287e14430a2284d14410e080288fb44530229d43ac36ed0dbc8d9b0367040b00e042a6a50fa108e421824ba8200a23ed0e2c99b046cb82298114e06dc023d010c0753c10010a2885b547ff099cc5082852a052b81d840f1407dc4cd80415840ea268a0847099ad4894852104dd041641e6e8778443d812a0113c8674433aa19a419ac06a9033d02ab90aac8bdf059b083750b688e26436601cc00ca4861c0617830e81f4e8fbf47b32163008b411da0a288ffe136089b20505e8755075701e441e4e8795125d281d40950259303c123c1d0bea0bfe0c110401447da3ff84fb68766076b03b690814081a0244a81882db22a7c14de05cc42a00a9682002227919ce867550902333c19ac0a674b3b051442db231bd153e088e13f3858c44fd88d97038b099ad0e428722472321b301b3606ce036a037681bfc0da606dd81c040e28087e02da22cd8193e059e13f82297c14de8baf04d381d6110f62120044f212a040623a9e111c0a9b50a2a76e821a431bd0e24072002da2327c305431bd211c8bcf02f281c5923460d9702da21c80193e060845ff075a8200a23ed0b6c8ffe0cd80415840ea268a13a52423848880ff703b603e6c0fd80fee07fd23d6d4f6a259313d6a1e8510ee279a4285015040a80082742e6225dc0bec09a74376237691b2e06cc06df83899341c100111f4851444a70253c47c8890f42011cc1847d2964c113c8ce7433a219d54eee8ccf03348335808fc06a6035a01aa40d12207b426322639097c6ed20b6c8ffe021e021e810f623e413bb811390880276503bf24164152e8ba602e621778177e22484fcd828ec143e20f403e021f910c480b0e0fef08a09199e0d070687835e8131c8631461384ba828a231b919ce8674433b24b00199e06690336019f00d800699069d8403d18f68506065f0143828e48a0c080088fa428a231b919dc06780687834dc098c898e441f842ad20da066a4807a3358126e093a0361011d511cc8c7b42c6032f8117689c70a39051447ff091294cd6105907fb81db01f3607ec07f701df909500401447d216d918dc8ffe12c981e850a140f5b536ea21dc0878087a13752333c19ce0678035401ae8089c8440137e82a5914be08360413a1078109c10ab4334219a919ae8669066b019b019cc06a006af835380d840d5b0443a153818f68937049d811d511cca70702e622e680a6a0be603f222b782aac3ff80bb20600053f08921143e07c0431301601161e15b2080285b64637a15040a800a8f0413a1731083405f604d3a37691bb686cc06cd838981c6c05b4432705d8828a231b9199c067c034101b002156900f463da23380882050e02d2093e8200a8830113c8a964673a19d10cea88360667819a419ac0827466701a980d520d760344810782156854e1208898e87ff025680eac0f264cd8081d4211c99ae1ffc0a470c3f09aed1e4c84dc1e0d0ffe135ba3b6909b81d6a080088fa428a266c020ac268a134c8912920b226a3426e026e843a49aa62f86227a0f58051443d701e610ee884a84b27051447ff03fdc0ed80fee03bf212a04b2607a144db8f5b828a23ff8211c0ff703b603e6c0fd80fee07ada26dc0f42a59344a708f9140f45f3211f687004380a365c1b360dbf0713816d116ce8b3f49ed0401454f81c491c4e8d9706cd838180e0c0701054f015954894842542330ffe0733039b81d3499b0103a842384cba05b64304a18290bf80be70b990ffe132e239b81d348e9e10aa085f0211c2174426e073a828a216d918de8ffe127a22e58182c0c1b030703078183e076e076f81e501f3e0fbb03f701fe00b8405c503fe296210bd207fe528683d7917fc1f9b12c50962d08e404a812c983d194c5c25e5451d028383146189403dc218212580099e0227211004d7c16d51476260c02c5096b91b2e07120390016d10c108b3605ef89844098c898e44bd089210880044e4b8ea339d0ce8843c0667819a4463e86a6035481740fd741a2940f4866c0234033d823ac10010a7005410547015240b1425f942d1097200f82a07b427a811a00f7084754960019e1089c9d8f39f10401447da2d9d3f3887124713211001b2e06cc0227236581b7e06d109600209d092087b8421f0231812ec20ee4b888538053f815040b1425cf46cb81b681bdc08df12e801f0511ac25c8423aa16880cf49f9c466b011000cea113a143e279e1bec0712029422d9d143e05a203e0a189011ac0aff529d847582c5096b91b2e0df6029421430143e07c143120235808ea8678467b2333c0cd80cce034901a580d68068a095c826ec4ef4100108028a9f06cb038180e0c0a9e02b2a11000888044e4413a339d0cea8414066783358199c067a114d880f854f82d9d0e248d97070301c18153c2b1e10f6089e433aa33580d12098e425b012d518fc80ec77fc10c03f243bfe4a208538053f815044b02843010230eff82002100511f488fb428a294344a2e8d9706cb01b681b7e06e506e781ba8104e8414129d01825201687214391239190d980d9b036701bd40e540714063382d9d0ffc85a202d5015880920a0ad024885b40167c092f077fa1f990950058a07af2951514761fa5427a81ee108b412c0023b211390cf08ccf0667019f0101e8441121f18a344eb0287c0f7087c1422d0189011ac0476457fa5ca033c423ed153e0bfe02b082b1809920b6747132389d0e2886cc06cd81b381bb4071e0380839180c148bef528fa1480147416d0086b0944c09208470094b0401528d02a6d1074083709a10401420d0106026841c480e400b6742b0860986e7837b80984279a2174250c0304a13707af41005153e072043912365c1b360d96070301c180e020a9e02b2a2a69152c8425041b0827830a8116808ec8ae7433ca19a4357416a824841094413c10050a2885b647ff0855042b6217c125ca2568096004b203aa81e281e3607910793a1e5430fc8a470290092e909500430126d0931917fc3c1e19ce8674433aa4b00199e0669066b01e11199c06a60354835d80d1204f502a702639098c87855208825ec853c31bd089c889e4220021dc10f61f9c43c1216a409a0864950be86ec90230ee682db2910d10ae24ae484702a6d1534854010a5817310baa303a0b6a85b647ff02a7c1fee076c076d03c981f3607dc03f603fb820ac244a522203fe90860085a042f01df921568cce4334219a919b48ccf03348335819b60ce706b7835e819cc0cfb0361035b848ce0a97452f82e980b9885d902ef02dfd48e4247946cb81b700e1c07121083011f12db416d218de8a9f070301c180e580a9e09c58ac7828a231b91ffc09ef027b03dbd0f80896f030a017450be07c320802851442daa16d918dc8c6f47ff015040a800a8e0413a173117340ba705bfa3118489a2337518e027bc0c928f6f4653031ed197e0c2618bf0514449b07dc8807c10050b6c8a9b454d215040a8040e6486a16da1ffc21e107fb81db01db40f2607cd81f700fd80fee082b08bf946d623e3486705e602f405cc82daa3ff848148ce7433a219d5199e0669066b033380d4c06b40354835d80d1212b902a702639098c8f6f5208842ad463e897b025b017400b9c0f5b43e021e850aaa89b7050f82838cf2c100118dc8ffe021e020b8097004b537fb1d8f07ff08f90113c844e443b821ec088007a147ada23ed0b6c8c6f454f88db4136e06494396239690e5c8e5e46cb81b300d9c0d9f0389038380e0a0dc605b3a2a780b5405654248218000a1205cc45d3a37e91eb85148523828ec0a400401428a23ff81eb6a3a90ec788f40104ea39644a70253c40f4207b4807a131912f641b611f685b64637a1078088810ab51b6833390c928ccf0396239690e5c8e5e46878365c0d9806ce06cf82639098c86ec03890377c1bae0dc604b3825e80b688b67426aa89210b5404c84300012410b98849802e909a787ff0339d0ce8867551c62333c0cd20cd6066701ad00d520689095c82639098c8f6f4d85213d4097c1f021ffc041411c60227910ee238f11bf0f5b8200a20e808342a5e1ffc0ce7433aa333c19ac0cce035a01a24215692b9026323dbd12f604f50f8105b64637a3ff8153e089e4227221ec088007a151b6819250e588d970376038ec134e85d217dd05a903009f9c8200a23ed0a2885b64637a3ff814fe054102a001524151c082742e621050173405d205d388c7c4674231c0324a16a416ce871247132389d1b2e06cc06cd81b681b7e0dda024828cf5148e052011a001df90950089e443b821ec134e1e8608bc04f6023892e087ff08cb0466e1dfa1ffc0f5b513f1f9b8637a8c7041e80649507f216a408bc0b67423e2389d1b3636ee0a288c6f47ff012a0113c887b03d0a3d6d136e227e0fcd88c40463819260b6a8ce74e70a2bd847da1cb11cbc8d9706cf81b400e240dc602da21241125e0498107708fb47ff016a4144c0b674fce21c490e2a844006cb8367c089c8dbf06fd84b000920852845078f6f8200a23ed0a2885b647ff088a910ee043c043d021ec0f42a27c42a081500104e85cc453702e6815369059020c81df909500f5b44db889f83f3622bb116b216a4144c0b67438921c551b2e0d9f06df837ec092085090a5108fb42daa31bd1ffc06494396239791b2e0d9f06fb01c481b8c05b44248283140a1207e4429422c3c143e07c0446b011d539fe067845bfa333c35a428ec0a4008fb4637a3ff844fc1f9b114d21c491c4c8d970366036fc0e5806e402482192509348b3e02d481f913f388b0f02200113919ce8675466783358199c067a0855a11a823ac31bd1ffc05b445b3a16a40ac406495062839690fc886cc058781ba01bbe04d844c3213d41ede92c0022d0113908ec86784667833380cf810ab4220900f8637a18050a4c100511f4851442db231bd1ffc0a9a454b24164106c077e4413a12a0083c084e0212842ad199c866843352335d199e0669066b019b019ce067803500357c19f60d5b02272403d126c093b049b83d6d08ea89b71121228ec0a4022484300018040b98864942ea82ebc0e5889a746cb86ec854f8740d09b08a9e46efa1b30703c16d9153e10b746cd837fc1c74072a11188173114de85d90300015b814fc0bc742b6030fc2c0416d91ffc053505d701f910c6c058c1ff505144637231bd1ffc220c054d22a5920b20a5f03bf212a0113c8ce7433a28481199e0669059b01a980d8006a902da21538155c8712464b8365c18f6872c065306498200a23e90a2885b542db23ff80a70054102a00209d0b988414053702e681536905903bf212a0113c8ce7433a219d5199e0669066b0333819be067c035a034f80cf410ab45bfa11a812fc0475447321091161e0441029a0403d124c8482211c2174426e026e80a420a4710cb01d68080088fa428a2415831ec104350e52114008a20ea64757a12a010f6089e4be188e68200210050a288f0603d301eb00f308774443d812a0113c8ce7433a2333c0cd20cce068b819b81a3c098f10d502a5914be083610b6a209d0a6a041e03d4a203d096a0459105f040142db215040a80102c50a58209d0b988d9b060721068083206f605ef8175009d804cc425a07a4854b2852c607410010a2885b54637a14a814ae0761079ba63d810f607784254022790ce88669035482ab90aac8bdf059b030390b688bfb0389219251b2e1cb218de87164717a365c1b360712072da14d866786788637a18250bf80bfb0324a81691b36396e080285b6454f866c020ac082742e628375084a05fc0304a84b913740a9e45f7a38191b2e38ee1c5e173218de87004380a365c1b36072c0713a14d8637a1c811c8c8d97036701cb00e28064942d48b678637a2fec0ac2064945b3a44003964100511f6888e04530229c081408f6086905b64637a1c490e288d97036701c180e2c072c072301599211c05cc42d48303917ce192618de85654383238391b2e06cc038901c801c5c0e5a02da22d9d211c05a920490ce7433a2333c0cd206a60354a051825a0987847da31bd42148d970389016d116ce85a91086a1b300dc00e5a2093088e06d703839083c22380dac070602230565847da11f111ee892f087fa16d11c4c86cc1bfd08fb454f812411b7e8d97038701c480b4216d208028a9f3e0308fb5074811f10db88dbb46cb8366c1b7e0e27024822cf82da4100511f68461045f8209d0920854106dfa2a5d1b2e0574038905b482db242380b9885fc181d05b6429a82a3c0b9885fc0acb0c6f454f8182521348bfb06cd819251bfe07010396229bc152c8d9702b081c485b3c23ed18de8b3e02cf012410c928dc646cf8e5e847da31bd125e049046dfa37191b2e0d9f06d78397808ca859e0c930b4e053f856485ef860a820e08278390a1c890d980d9b070f0447d09ec7eb6197e31ee2e5418c611f68a9f0248216a816ce8e264713a1c510d980d9b036701b501b9c0dda070b838780e3c0701072301685410aa08a02b222a5d0940057425c1040145470150415de8461104f0a9f030522a6d21b88bef429b0148013de81b20dc21242199e35ea328a73621a1e98913aa505a905fd87740563c23ed18de872047232365c0d9c0dbf039601c50826c2a7c111c087e025e04d082db236680e020e2f082c8423815348a9b4304a18290bc205d50b9906243fbd1d530b6905b64380838bc211c05cc43052813c0baa166816cf054e0aad0cd60d6d0c6f438921c511b2e06ce0396039180c928be70c150401447da8084406e2031101da1040091c091e03a601d40f43c14514068852907d72022828a21e281e36808a4062202e50141cec828a21d840ecc808a0a28a0251014075350fb407ea4045051447dd81fb9011414510f8807c804db2017826e026e8148e075a073b03d381ebc0f5a078381ea09d4423ed0b6c8c6f4f6f21728172c0c16060d83078183e06440322819181d3c075003b703b7c0f280f9f03fc017080b8a0c7e07af242e83f241f9b0feaa366c0dc20e270391012410b688609424c824bc167c05e903f321ff9161c1fe603dc27f790c4807c1427b0287cc4dc27bc13ac86f4437aa365c0d980d9606dd138a830a818c51af48d7e4667819b0199c06b4034512b98200236681b6e06e903808447d20b204f6051d827bc0f8287b849600763c3a1884400fce22d383f4a8d97038701c480e4005b4430422cd817be1fad420f01504101e8a974667219a914be0ccf066b01aa01a9c054e0aab0401447da2a7c104e84710970224bc08c2168608028a9f06ef038180e0c04d8454f0159510ac261a153e7e62153e05aa022282d9d0e248d97070301c18153c159a080088fa428a2215c10b4085e0407a33390cd0866a466d2333c0cd20cd6066d8339c0d500d7a0673034181a5c0cfb06a701b081adc054e0fac07dbd1b36111f449b0243d110e094f043d089b847d223ed0dc20e270391016d116ce8608459b016880b540bdf02482626d155e849102860287c0892088f0487a24f908d81f0611f488fb428a213d809f209ef03e0a1ff90f709f3c46cd81b841c4e072202da22d9d0c108b3602d1016a817be04904557a12440892088f0487a2868c574100511f68a9f06cd036dc1bfe0701038607c7d0e408e4646cb81b381b7e0e06038301c50153c05b445b3a7c240b540b4e09702124108e28b3e0204015049ae4145118dc8a9f030422f7c3dec8b3602da21c491b2e0dbf070301c18153c1f09057701f99166e0615063da1888197c317e080288fb454f87bf90b540490445f8117814de082742a08a978200a23ed158e856642a081114104e845e09210401447d214510b6a8aaf42aaa21e814be090f454ba24d814340a7f02a0811c4104e92e04312011b008c204f043f3212f814cc2dfe0800840142db279083d64895a0258812c81cdc0755078781e200f22079203ca83c1d30fc9e4045ff013e4147609ef0797a13590f08885a042f037791bbe880f46cb81b30199c866a438901c801cb40ccf066b016d10c1086c4036102cd8f33c10050b6c8c6f4f4ea2f6c17bc074c076b8171022468f5a4f0ea1c8109ec0a3b06cb875111b9e0dde02040261826b4100511f69e91420902298114e0e6603ad2790117fc08570ee0047a8f46a10d40e7c07413a9b08fb4f202215c3d001e6a42470100511f69d4d421c810e810ec78da143e261a080285b64637a296814b6052e03e281ea1152e8bfe038021c053ba00d9706cd82b1d0e580e270391016a40b689d530c1112dd02da279705b3c145118dc8c6f45ef8327c0c928ca6063da32fc184c0a06193508fb4637a77350b5404f6051d827bc3a9a89ff048b03d3917fc1d6f04d7a135908881e4346cd81c880c1285e50847226191c5c86cc0dd1131926830ece03c71cec8200a23ed3c4a881f0208010e408740876024701d3008180e7645ff075bc3ba009af44d721595143e054004c321ba10dd286cc06cd838b8211c40b23b74187e0ee4878743b9a876003c483e1cf0bc16d918de85c80647831fc2776448e080288fa428a216d918de9dcd452d0296c0a5c07c507db01f78102e0b8603d422ff83ba005654563a1100088a05a20ea5a10f010f4087b03ce27795129c090f433e233e919f68cfe4667819a419ac0cdb06878363c0cd406b606c384a011b360e270391042dd0b688c9f0c110400447d2113919ce8675466783358199c067c034101ad00d800d8e03448203d121e9280446b8366c127c850c31370c6f438327570707463d9219086fc46cd9ad48200a23ed082408a6045383b5c0eb488f645ff01b711b768d9706cd81c580e4475a6080284f6051d827bc3b04841102090227c0eac075e076b03b5c1dbc075a475ba3ae917fc1d6f09600763c3a188440026c225e83b361d9c4220842b9199c8ccf305f1c11098d08fa428a22538129e090f433e233ed199e0cd60687819a80d6c4ae6080088fa428a210080878089a444f22538129e08874487a33990cd233ea11f68c6f4eb4213e813fe0ebb078701e200f8a07cc07cd01f401e9c8f7643d922ff83ade09af42201d0c86ef2377d1b2e06cc0390038b8211c1826080285b64637a7541096204b203c903c1d17fc04d646ef2377d1b2e06cc038901c801cb405b445b3a18210b520c9f0c9308fa4ca585148e9b21d800ed410560cd81cf5847d2145126c4889a44a70253c3124339e080285b64637a172017b60bde0891a3d690e408d9706cb03778104e8444135f05b64637a74910bd40bdb05ef01e401f2e07f90891a3dfd1eb48f6e4e8621c8108800d9706ef09af8200a16d920ac19b00e7aa296c0a5c078907c383ed80fbc040e02e301ef10f508f6745ff07431088005654e81a383d130c8d9b0dd308fa428a27411129c094f0487a19f1199e62b62580113a09b085654378a367c38441001097c1ce10e0ea1319089c8d0f42208333c199c203e25ba1059084702d9d208685aa0380a366c84d4366c391423ed18de8598074783ebc25ba16d20a288c6e428e21960140c31ee08008ce7433aa333c19ac0cce03448203d12fc131a11f4851442daa655837f485b905b70726839561cb10e5c02639098c897e0e608243d129e087a0e0ea2279096a06744e291c0a833e233e920da8ccf0334810f019ce0ce60443889a828a2343d38228ccf02530253c0cf86f121ffc0fff03e4a3e6d1ddc84ac31e90ffe07ff816501d1c0766078d81f201f5c0fcf43f501fb10fdc0f7a477b2199815ae04ac32af0400447d2145118dc8ffe0254071450b2a0b2f047f818e438ea098e4687a1a210d12868a4667819a419ac066c069f01aa41aec0675067b01139113c843c043d8401917cc083e02aaa11d511cc8adf0a69040047ff07160384e04c64687a1a210d12868a4667819a419ac066c080321a101a7c06a906bb019d419ec044e444f220f810f608e6425d22f9808b405340aab0400421e020b8113c8556433a219a4354c71190878089e433a219d50cd20cd6035481a24131c84b538150400447d231b91ffc0fff0e0ea23f80c740c770e13813191a1e868943452333c19ac066c035c835dc200c8675069d01b2419ec044e4dd7a20f80cc08bf6023aa31785ddc100112fc080f4803219a1199e0669067383398110e113a080088fa4e088131912fc080f483683339121e8ccf043d0339c44f423e91a1e86894667833580cf80675310d0400463723ff80878082e044f2339d0ce88ccf033481a981aec054e055721559192e2f9a080085144db9a339d0ce88675433b2333c0cd20cd60336033380cf806a6035a033bc0d080d1e0354819e80d120d3b036502639098c9b0a0d898203d107e04210dce86f0437b084a83759051447ff03ffc3788894f043d06ed11d2e0ed603c883ed81fdc87f2477d23df934aa0666056b813d80b2446f211f4900f4c7a090f847d23ffc094c1bac0ddb86ed110f4090f43e4a12b077743ffc0fe484ac1df505b545bfa15380b9c05d0155d08fa428a26e90637423e90a288c6e4473211d537201ba20487a27d813ee147211f4887a0493022b8370212ea11f485b54637221ec096c0b7f45eb02f5c0bd80c7a0557a2669124e243e11f4851442daa31b90a321b7e0487a21e8124c08ae0dc082dfd09748bd602f6099a82daa2dbc0b9c5c7611f48c6e47ff03ffc1f2c08fe031d031dc257208bb42c606608200266a5199e0d0f0354035e8131c84c644b3825e836b6089e4227210f0107e080f4334219a419cc221e0bf8054005e3a18252e4c38de0800851442530253c09500a370cf1a657131e80cfb433f233580cd8066a035b0353c3614106d441f8226910ee087b0d2a86c4c36828666367b0fff07f301fd40f946c060b6c8c6f4d8f86ca90c1c0c1f03fc01f051ebc8eff47a324894143e04f603dc22799141c0dee4aa2852882db231bd3602856a05ed02f78224687a0426921c850d98376a11f68c6f44fd827fc1dde8f3647bb2134109ec0dda486421b306fbc23e90b6a8c6e42ca82cbc0fd20b7f42e7017402aac10010b6a8c6e421e012e0105c0b7f45eb02f5c55741001083c083f044d221dc10f61a5507ff86bb035a6056a03de01dd90f7c8785075d03dec1cf41a0542c9066c0847416d518de8fff0333014940cc20cc6033201fc80e920768078f81f640fd0077c4324a1fd916fe856a072da2e7c1b360c6642c284da486c416d93536056a0d66a1e38170e694e0b6a8fff0d6001fc80fd00f5745bfa2ff8173406094d2121c811b2e1c5a0b6a85b64d5a86aa9170c0b9a05bfa3a5c1dac0efa427b19fc847da31bd0b300599074783b381f5e0ef745b3213d80b24435a34849a8c438b238bd0b220d9706cd81bb00e240e5b0d2fa287c0a20075a073b109a85e7817a40bca056a0d4aa1e38d29c23ed18de8fff0d46216600b320faf03f42468c5b343ffc348487164717238bd1b2e06cc06cd81bb01bec071203900377c1bac0e5b0d3981df11eae8f3e427b02ff8143e04d6430422678294431bd34d00b674d2fa16a414740a1f0324a1e611cec04c92cfb05b542c28164816360780477d01de918cc8c2716ff0c6f42da22d9d0b52064948e02327c0ca204f604d38ee7826e026e83cc410050b6c8fff0413012c812cc0738075703c7d0f22081605c703b990f0a8ad602c9013d8b88c68f53478908e43de2287c3d4467e4340a85b547ff815a8345687d947db01de50f50859205bfa153817fc100b42e701740166c15560b6c8c6f47ff817310bf805400304a1c810e42872246cb81b301b360e370396037681bfc070105e3a30fc0c52062a0324a68401e7c850a02fa89a78d06216140b2406320f010401454f8402d15348a9642cf020d8537c3ffc0f78188e43bb21ef91d740e7a04f782b580b241037482b10598cfb81ef0847416d51ffe056a084721f651f6c077943ce2489416fe854e027b016481ece85ce02e8028380aaa8528459b172082daa3ff81ffe07fc03e701fb01fb40fee07f783f9d0efc900f43e0213d80b240cfb433f215a419ac066c033501ad81a9e122505bfa15381ede8b9a025b017380ba007a142aaa2ab9141c0b36043b83d6d143e09b70b90a31bd153e06620663819250e588d970376038ec17dc269e18de8e2f4845a366c0cc40cc7072d8649828a219f00d6819a2044f2253c32b8403e11f485b54637a3ffc153e087a043d8403d32b8044e422006624121e84fa073f03c3c1f0e0f8f03e4a3e581f2e0f9f03dd21e6932f21e9a0b6a8c6f47ff82a7c0b280e8e078d81f201f5c0fcf43f481fa80fdc0f7a479da1ea90ccc0b7f456b026e817fc0a1f05cd065851b2e07200304218250bea108e4717238bd0d980d9b070701c101cb60a9e0324a16a42b3416d91bbc0716026c213042e6423e90a288fff0253012a0c82413d8c7bc100111f4851442daa12b80f0c078c040301014131c906d0344a243d19ac094f043d019d444f410010b6a98de0c8e06494327484ae02028263914fc991d1a1f04004c97a333c199c067c069f8643114fc8675442303358b93c100119ce0d0f02632211814fc86a04334819a019f46432080088fa421b021b80808089a453f2339d199e34fe080088fa42daa2ddc177404c64687a1a25199e0cd60667019f00cea190c421b021b844d423e90a288fff0c7021298129e04a80807a63d0121e8594074701d981e3607c807d703f3d0fd407ee07bd263a077b4164820ac108b31c50fff027d039f80ebc0f0f07c383e3c0f928f9707cf83bb90f74866602c902b5c20ac108b027b04164211c40de080098c0319b0400447d214510b6a848004a70630031968b7705dd013191a1e8689466783358199c06750407a10f044f4100114fc8d3f4350a333c19b60d0f068702639098c895b12ff0400442301080098c9538089d040042daa15150a8c853c0299014c4101e8b7f466d2336c6b742dfd0a62151208d824fa11f4851446738343c089c889a42632253c0878097b20f708fb4390239191b2e06ce06df837e80e2860ee11f686e10c42049087ff0355c1aee05fa157f184211f70c5709e9090f4667867c8352a336c68b41cf01efc12b90f610ccf1aaf0ccf03510545857d231185bfc227910f4243e11f686fc0713814a1093216d2199e333a0802851442db23ff81ffe082604ad012c0096204b204b3039b80e700755075703c3c0f100f1b03c703c7d0f2207920793a1e540f2c0816040d82e1c171c17110773212a02fe8043030b70d9b1c4f18250a07060e111f68c6f4c24019250e588e5e46cb8367c1bec071206e3014a10b6884990248260b4783c23ed18de8b56065b83c1d09ac8dde46efa365c0d980df6038901b800a5085b4424c84908637a2d9d0e248d9706ef01cb00c928f0742ff04d6868784c684db0514847da31bd16ac09470324a13551cb486cc1bbf05144286028e80a3c16e404db023ed18de8a9f0bfda32e80c92872c472d239791b2e06cc06cf81bb00de80712071d81c801bbe0dc602da21241167c092f024c012441e2e84e9026801e110f048bef022d021ec0c1497be466797c28637a2d9d0e248d97039601925144c3c1e11f48514454f822380c94140e0baf21430147404300bcf25ead0e248e2646cb81b301bbc0e06038301b500dc80dda054f059f40f04887f026d021ec2eec8491059f8126908aa17be4667819f0121e97c20be58f078407a12d44c74287c17fc078542b32233c088008e6444ba503433d416881e0e8a1f0bd98785847d2339c0cf00d0f044ba2399131c84c6449b8211c096a422611f4867c03410243d119e093e422002ff84d7423ed0a288b6742da216a8167e17764248213681b7e878246cb81bb0a57423ed2ef205144637231bd0dec072a04db05dd9167e05b4471321c510d9806ce06ed039182cfa060a43c122f7c1936087b031b013a81e5e87844280812d01336868e468f2333c0cd206c0034e0599063dc366c1c4e1658213508fb428a231bd2eca0b6742da216a80c9c049046dfa365c0dd806f40b3e813a80f0494640f0908fb43892365c1b7e15f90921068843348d1e847da1451153e088e0b92a1b380daa06ee0b96021f8277a0782426d021ec2e5e8d9706df81241126c05aa05b3a1c551b3e0dfb0294214000a1007844218023e90968098e4687a1a210d128ccf0334833580cf80680068f019d4121e899b444f222b8154c125218de8df603891722850b02cfcb90c2bfd1af48ccf1abd0689098d0d970e410c6f46fd01c502c3614a20a5085b446fda367c38ac226919ce86744667819a40d4c06a902a70aaf82988b7f847ba11f1094440522c5816ba0b700503811f68c6f4b6205b902134849046cd836dc1b7606f806ff81c042de88712438a21c551b2e06ce06cf81cb01c8c0dfb0324a18250cb814a211f68c6f454f82d9d0b688b3e0497829bc11ec8a964a2c819250e58856106cb81c80304c23ed0910154c0aaf8b67847da14842d8816d0024825b6486bc15d02d0c31bd0e24871446cb81b380e580e460324a4f90304c23ed153e04990284816d11c4c8714436601b380e3c0e4605f7860a8637a36fd1b8c8d9706cf81c480e400e5e05b3a423c304c31bd0c7c16670b5aa1484b18c1451153e088e0b3c22cfc0b68871247132389d0e288d9703660366c0d9c0dee039301b500dc80dda06ff01c040e540e460b3e81e0910fe04da043d8126908aa08be045f859f00f088f17453781404152c84b40b43818292bd6851e031aa13c814fe316e18de8bdf064d8266d0c6c0d1f4797a33580c2a0695139f09ba295d0a9f0477022fc14de2a6e11f68c6f454f812411b7e8d97037f01c000e24072005b3a16d10b3c0c9f0537830390ac22a5a11f684880a071663865f051c847da31bd2c621657464f818291c8c86ce06fd01c500a5084a416cf08fb4637a2a7c0b68871247132389d0e28871546cb81b301b3606ce06cf838180e0c0709036c01bd41c2e0dbb0723037ec153c060a42942326c094204a404a3013a811ec88f74232a1591151e0a7f056d85758637a19440ca005b44804060a847da145118de85e90797a26d82a4415b3431f019282bd884880a07058691b2e07120afb219442da431bd1bdc0709070d01c982bfc8a3a032881420193c04f202da218b01c4c8e2743660366c0db00e1706dd823d911ee846542a5015240aea8adb42d40584886ba1c551b3e0dfb029421448783c19d10cd21a5218de8daf036e01bd00e2408f642da219380b3c04ea08cb140e2bcf05b44a72a38990d981c9211f685144ae32168816ce871247132389d1b2e06cc06cd836fc1bb40dbb0248223d911ee8a16022a822f8117e08570a5701e111e2e8782430a812d00a0209cf44c721a510cd21a2211f695b746cb836fc09208b3f02da238991c4e86cc06cd81b600dea072406dd94d386d781b700de80e4729a708fb4637a54dd2b1c8521051d024b82b3a049046dfa1b811b8c8d9703660367c0e240ddf072f02d9d0c928cb7026b0f07847da31bd2b2006494396239691b2e06cc03890377c16ce8947026a8f0785ab02fecaa2423ed18de957302da21c491c4c8714438aa365c0d9806ce06cf836fc0e580dda038f039181bf606494abb2122016ac155f43021544847da1241092c503e11f68c6f454f82238125e140e0aaf82d9d2a98049046dfa37191b2e0d9f06d381bb01bec0e3b039003978aa7431bd153e088e0389238990e28871546cb81b300d9c0d9f039601b501bb4071e0723037ec0c92887e281908fb4637a2d5809480649429421cb11b2e37da153e0b6743892389d1b2e0d9b070301c181b760a9e047ba1524563c5034344c23ed18de88f6436e236e91b768d9703660366c1b7e072c06ed01c780df80e2703910192516ce85b445ab05044248423ed18de951846cd81b841c4e0e5b05b3a16d109444e3611f68514454f822380db20db706dd81bd80df0070a03860386c0e4a0e4f0a03051f50c94140e0a69a168816ce871247132365c0d980dbf036a01b901bb40490459f82858295c0782443f8539510f6049a45ef81154117c08bf03c223c5d09680501030a8266d139e8d1f466b0695847da2a7c111c05b44389238991b2e06cc06df81b500dc807300248221fc0ca4849a445f022fc61f423ed0a288a9f0447052b40b68871247132365c0d980dbf036a01b901bb40730024822858295c0782443f821ec09348455045f022fc0f088f17461f012d00a02061503292273d17be069544cda335868fc17d4268c23ed0a288c6e4637a2a7c111c0b3f0327016780ca20c9f0248213a81e2e8dbf423281e110c2a0d97023e2369c0dd80df603900215c10fc13bd0294218210f04850c02fc012d00a02098e4687a1a21199e0669034901b001b1c0694063da1399197c04de43110658847da145118de94544a2c819250e588e5e46cb8367c0dd8071206e3016d10920892f024c8126008f884e9042b81e11281c04d003c1221ec0968050104c72343d0d108ccf03348345c1a3c098f132f0c6f465d02d3c0cb409e608e308fb4637a2a7c111c0b674389238990e28871546cb81b300d9c0d9f036b036fc1c0c0706039601b500dc80dda038f039181bf60490454f0192528241431424b024b8281884dc0302011182b3431bd153e047c42a50152428408521051d0283c0a12061e05f7815e00c108ada032c82798a09c31bd153e088e0274812690c3c087f42bc026e815b405284288832d8160c11c611f68499024c0503109b83c1e19ac19d618de8a9f0294213400cb80bef0c1108fb4637a2a7c111c048802510236c094204a0023702d9d18b40785456d81c491c4c871543120365c0d980d9f070301c180e580731036a037681bf60a9e043f04f4127c60649465da17f8783c31bd0c9c13bd02cf0194409d40782478ba11940f088b0e023e21854096808570318a26391afc866c0d1513cd023e215242b2431bd2792064945fd8cbb89e0a159118de8a8e02baa1599193c06040a5104654284014a10c08159a137405f509a5072249dc0366c86c423ed0e40872247232365c1b3606ce06cb036ec0e020714082c811f116ce85b4425110fa89cc24e7421b08d9b071390d7838b21c651b2e0d9f036e03678864c23ed26d284a206cd8389c5b3c23ed18de938949b4a366c0dc20e27072d82d9d0b688599024822cfc0b52192620b211f211f685b64637a2a7c21b08d9b03708389c1c7c0722072d82d9d0b6885990248224bc167e08f64324a1b710dbc8cb706cb81b381b2c0716038104164211c0a9b4607217545f7c10051b340dbb0380838bc20b2108e21cd12b7427b027bc147605200964935b85378a97828a226d8112e8ce7433aa333c19ac0cce035a01a242630133a09a4230581d3c076e07dd81fe025721ee211f68c6f496e82d9d0b68859902d513348200a36680db20701071784b8120b24c9a0e7c0ebb03e201f300fa012b90f650401447da4c8825d4892f023c812411b7e86e146cb8366c1b5e070007178423815368574020e0465847da23bc08f0131946cd81b8409208b3f024c13128986840182f503a580ed407da03fc84ae47b74100525d4847809832366c1b6e07010717842381534842a02c104718200a31bd153e0dd606ed81bc01c7c0722072d842690c928bcf084722d3c196e098e4263238b90c10896704bd01b3017de8db60268211c50992842809b112e046cd84269211c8716438ca365c1b3e06dc06cf12de86cd036ec20b211ea0b6c87124713a1c511b2e0d9b0367036580e2c07010723041642246108e0304a182915368a9a42f0817548d1c14510a52074103b003ed80fbc0f6744db0225d19ce8675466783358199c06b4034482639244a131a080288fb428a216d918de91bc42948296814b60a5e03a081d801f0e07c507d703ebc1f6c0fb703ef03ef8102e0b8604db0225d19ce8674433aa19d9199e0669066b019b0199c067c035a01b001b1c0680034481af81a76121a09402366c0dc206fc07138396c09208b6742da22cfc09320649465d0528847da14510b6a8c6e4637a2a7c111c0dbb06f301bd80e020725054ba2a590bd207e044c72131912ce122507b3a492c11ec88be0231012411b7e8d9706d381bb01bec070e038901c8010fc0b6742da216880b42864a03288327c18f6852843042269c197c050c02fc01e710cb084b603100b7f847da31bd153e08ee091802d9d0b6892340248236fd1b8c8d9706cf837d81c760720072f0489d141c050805f781925196e1822243c0b3f059f030ec276423ed0e24871546cb8367c1b7e0dfb0248248780a50921f09d3040042daa25b812de080f44bf0b7f827889bf82848283c0f3884b41ecf0400447d223ed0b6a893602440243d241488db03de22639098c84be04bd82dfd0970203e0a288c6e454f8223823b6871247132389d0e2a8d9703660366c1b3e06ea036a037681c2e0dbb0380837ec10fc08f6454b211540bd207e044c72259c23c40494459b01670167407d4463da15d5197c0610028e2195862fc14510a000a07029421e710a2404c909a108fb428a231b916ce85b4425202d58166c11c046cd836ec0e0208f6454b211540bd2049443f0214080a0a051907b3a31ed08c4062103ea22c38319431bd0df80e5b08d20528847da31bd21dc85e505e784579122e048c049b01220233611a305b3a16d1094404a405ab043611b3606fc03910396c0a5091230328864982db21c490e288d97036701c581c8c11230b9904004200a23e90a288c6f460b03a780edc0f9f07dd81fb80ff00c7e04db0225d19ce8674433aa333c0cd20cd60667019f00d680cef034001a24121e898e4263245cd1b360d9a086c2236c11b407c14413a25ec0828203e080088fb42daa2a7c0df80e1f071382d9d0b6884a4059b016850a50856e028001251082a080f445d225f812de2dfe080088fa447da14510b6c8c6f488fa366c0dc206fc071381c881cb610c805b3a16d10b3205a2024821244167e092f024c814a10a180cba08918192518360c1f074f01db81f3e0fbb03f7026d8112e8ce7433aa333c19ac0cce033e01a080d12090f449f22639098c846602108259c11ec880f46dd225b80d9807b8437a89d782db231bd17b40bdb0c1108fb42db231bd1b340dbb06ff81c041c5e10d8482c811f121fe110902e622f6817b60c8e0647818210920872046cb8dbf847da31bd0c8a0646063f043e8092085b446dfa365c38941005153e08bf022f029bc877c100511f68a9f0497812411b7e8d970387016850ae8046108710a978200a43851b360d9a06dd81c0421b09059054da2a6908f8841c02150827847da31bd1c4e0b6742cc90c68713a43591b3608da06cd10ca82d50b678200a1c491c4e8d9706cd836581b760701082c8209d08f8841c15370dbb082c88f7847da42f0637c23ed0b6c8c6f437e01c880c128bdb02d5042e8213489fb027f052885ff0f5e833aa33586a3c23ed18de86e1037e0396c09208649428482898294410010eac0761101f040047ff03c980fb8203e0800895a03c5080f820021dc80ef0203e18dc8acf02ab22ab915768c9702d28c7b847da31bd0dc20e2703910396c09208b6742da21825167e0cb70c9305b642f282f3c2e6423ed20b631be11f485e505e7841f82102107a478781e2883dc23e91cfc074220f708fa43af01d8420da243e11f488fb42db231bd20dc090f4836a14a40f8807d603ed03eec82e43e1c831c10010cf88cfb4667833581a1e066a04c72131912b6203e11f685b64637a13e81f1e0f9707cf817310e2c90521c5f040144330219c413c23ed18de8d9646cd2365c1b36071203708396c16ce85b442d4816a80c928b3f0921040047ff83c780fb0203e080285b6454d22a6d0a80054108162366c1b340e2f0413a29b82e64100520440a9a454da150420588d9b06cd036ec104e841c08f90c6f471381c881cb60b6742da216a40ac20649464f8c0e847da1c010e02870246cb8366c0d9c0dbf071381b7816ce85b4423e216a8125e1242121e880f467da3358335423e91ffc0f9b03f6090f8333018250b688e46436707148200223e9199c067c0407a3e180faa243e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18115 22210 == neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18115 22210 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 4 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b28 : f 28 = false) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 56, 77, 87, 104, 168, 193, 201, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| pos 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 ||| neg 96 ||| neg 100 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b28 b38 b43 b52 b84 b96 b100 b103
