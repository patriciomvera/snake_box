import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 43433863536647)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015049) (leaf 114908697059465)))) (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136283269))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 30238650327047) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))))) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 127005875364007) (leaf 127005338427527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 61026049777679)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702322573461)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 136617030286625992909299906)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 127008023044231) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 48933703852103) (leaf 48933703852101)))) (.fork (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 59928551710789) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))) (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 61029271330887)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 122609573945487)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 123709085573325) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327672078421) (.fork (leaf 64327403610181) (leaf 64327135043605)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 134705007206611) (leaf 134705007206597)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 123710025212121) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 6778806339) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4309255) (leaf 4227337)) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4276501)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4292893) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227361) (leaf 4325665))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4292925))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292959) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4473239)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4456879)))) (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff9505509940ea6076f03cdc0f4c87a807abd2e6824d23ffca81688d7049f83a780edc0781478383c3a973412690cc28fff29d1a295c0a580a5a052d814b80eb20eb6077703ce80f980f9a03e903e9d0faa07d603ec01f64093c0cc7033314e941f3c8cb70345028187b6a53bc29f0214880a4c0a47029283c690f8487b9426401738814885507f3504c929d72155067329cec42e00cd2d0d548d5646aba345c0d1a0d1e0359035d80dc406b0036f016a4a77a85c103e830d41a3f086f0038b01c700e5c0e6703a2903240f8485a50e6ca1364e51ca6dc78d421e810f6043c021c83c69099205ce052b016a46fa099234378013647f721f0a622685c02052214a814ac052803dca3c6988841f0a0af248f99ab7536242e014e7d0ea54c7a1ffe5397475d81d951d9e0ed605cd149bc75fc3ffca71c877a03c121e101e1e0b9a03be218719ccd49b41ffe538843f121f940fd14b9a1ffe536929c1a18f8a5cc3fea1ffe537d07fb81f84a4de05c91fad52f9297394a140b9c536c69bb03c9e937d49bd0bd88661461f818800c4407fe02f702f7c140d4572140c51f745cd0fdb87ff830f81f8e0ffe03fe349bc17341fb217b4866247ff94bb4a6428bf702fe030f8188e06240337033780ed0078507e383ff80ff8d2db03ca21320080084016015949bc0fd88b57044382818a224c6290617856f50daa86d646d721b6114ac068a068b81a341a3c06921efb12a9d755606ea06b301a881b9e06910637818e00cc0864410ea8e1e4a64486f02303222b808b804fe420a2136945e41c0a55554c7d0f4b49b6a6388f3e03d6526b8200a3ffca620882603bd01e090f080f0f296d83b69a4de4b9c0ef90fff298203fdc1ff407e103f114b6c1e4cd26f07ff92b2d110e3f5a0802d2fa420903aec1dac4c45697da187097383afea5ca1d42a5f08fcea5cd0bda697322fe80c7c07fe0503144490c380fdb65ce14b943cb43ffc088a074e03a901d911d9c076a050351f787ff94b6d1d76077a079f03ef80fc28fc707e70281a8c2c1005126cd26a429101558a4d652b044130253c0f080785024d300ac140c5112430e018642b7a877c436aa1b591b5c86d8651f214a00a540d170346834780d24043603ba23b991a7406aa035f035dc0d440dcf03488f868237014718da70936694fa12a41d9e07682622a281880560cb70294014a80eb08eae430e056f588b011b892dd0fff293694a641fee0a0626ad5112a944a30f8140c5112430e056f5186e06d8692401a480a50052a034881f291efea57488ad5285294321fa293754a1293b43eda93742f690cc48579251f2bc111bb48ddb0743949b90c82064203ff0eb64140d444aa4e40fd707ed8281a896d49bd0ffc0a06a40d0a06a2610a06a3db0fef0503520b850352518503017b10cc28fff292894970a4ba8c3e061f818800c440ecf03c25250a92dd11287f7d20b87ff94961a4aa1e0a1ffe525443fe21a2a923c3ffca48e868aa49507a98ba90fae03f201ff80bdc0bdf28ae0ff787fd81f8a90ad00ae91042f690cc48fff291e230f8188e062403fe3444999cc061c0fd90bda6905948b117f40ed703c401ff840e8d1124743a376c1bb4522d42bc8bc1251f418707edc1005126c8fff290d22098129c078243c214449185e061c290f077c88dc2a38035142d5c09921cd820a4337587ff948441fee07e22889218701ffe0fd642934b028200b47dd08244c45430e0149a8fd43ffc1d8e078003fa23fda8fbc17b10cc28fff061f818800c440ecf03c203eb80bdc0bdf28ad8ff7876792c0875fcbbda4dcd47b50ec40efe07a383ef80fc00fee03fd144490c393dea080085ec68e7a2658132e099a03a883b6c0f38079e07a783d589a6c0f3f68e901e258056052626a93354c1734052a03cd328f90f30843616e989c685cd928f90d1544460bd8866168c6a17c818fc0c7f032001da40f0c07da07e7946381fb4868a28d901e55099005ce052b016a40c3837d043780fee41f2c8a471a29210f008726ba27b38087b029314690989285c002e081fc9099205a9219e30d410aa006f07139402b0294014a81f2c87c05ec7813997b008d16434621a391a2e068d068f034e81ade0d77035110e102370389a450bc34682bccbaa820034615101e075a075d01d98a224861ca12905ec4330b45110be20c3f0310018881e0c0fae03f2017b817be515c0793a1320a2ba8cb703450173814ac42f842d28187018ee8dba436f216a41a2e0d1e1be8234580daa0d570378073d07f7207c945238a6b00a08fff29a9e3f5e9ab88cb70345013240b4a061c043d8149818eeb4bb46dd236ed0dbc85c0068b81a341a3c0d1603580355c09ca84e65c470e78617c544f50eec0f9b03e7144490c384d541f3f512f42bc944c8a260840042f621568156c0ab702ae01872894c10010812061ca225512d43bccbaba895a156a5da52ea81f6f311e1f6e8cb70345100ac0992511a03c72149810f64e8d4a38a1b991a2e0d8602d28aff852b144549d1a8a9b2015d113a01582a5c0b4abe26a21b442214ac433126a92291c3cd41005126c8410025483a9a64ac1005126c8fff2015942151a0e068602a602a6c28e286e646e7a1ba11a2e0d1e0348034e80d5406c90368036e80d1c0dae036414381104c08d704a781d381dbc078243c281e20a1c685c005cd0d2ee6605164c0ef8c5fc946b402b2854a15e47ff234bb42e0142b1099250d24331219b819bc0ece0783c623a70a81989a19650c8466d0336c1e1d188e0ef207ce03f046128200212698056459342360236811b60776077f142b9091c0a5602d2901780b524d6e1e1a286786fa09dd11d5581bc00e2c071c03970399dee6c1db12b5a124a1ffe076403c0c59387ff9426c0ff80ffb03b201e040f4c07e203fa03f5999a6d09c42e04cd6a1b9cb02971d142490eb40eba03b103b380ed4126726ad8ebe85ed3423517ee0f07259b07eca8441422917353302965c87e89983077603bc83bfa5d6410011ffe506542040235c0eec0779077f01e051e0e0f0e0264941d01dee8b5725ce0834e762c15e4196e34bb6746a17000d140522215ca15400a4c0a47029281db11dcebf9a0ee50401449b23ffca04a8826046f0237c08e0094e04a781d381dbc078243c281e200992503b59cca17000d14504c2223a1c090de00738775305c1077da14980b520bda64dca1bc00e620e67039e01d147b2ac02b0294014a80ee8cf911dcd0400424d300ac0ef88b5725ce03b699a7e8b9a021b140a10a440528029501dd11dccb05d1bde1012660fc1a285dd2b06e1ced0bda433123ffc9f768bf70337033781d9c07a802fa817e00ff884c927ec01fb116ae4ec5429102a380a920b9a0200b00ac0d1405260523814940f2887ca47bfa221c403cce92080daf7d8154c050405eba2f590de007b642ea81c180e180c5617eb21c010e028e0642f20376c1bbc06f223032f1300e300e4e04570167808b80b07420a22afc082a0847028aa19109fba89a612e0278c1807036da80564d4a674ba345c66e849520af2339942e001a289fa485229fa14fcf4293016a6762c1e510b524ec5431b0291c0a4a07ca47bfb3ef11bb60dda03820a6d45facbaab070321bc81cfc061e85090cb685590936433123ffc9ef28ba605d3817500ec40f4703f001fd11fec04c927bd2ce650b80068a02f4a39b91cde8738439ca376c1bbc06f00379037680e640e76039801c081bf64f9902d4cf8da0158148814ac0528029501e491f1e8f7b443d8c1746f7811b88b09402b27c101e490b4a29b5024c2126595be1d675db0014107b3c2f690b820fde5489af4a80bfc8c9e06070b6fa66387ea87ff93c049d8a852227b721e780f4ccd36079fb2e700a4c1e269e1e84c927b2a3ae89ecc0ebe65ce0149874fd00ad96cd3c4499808cb7268f217009ebc85a597970936433133d3914be053007db01a280a4c0a47029283c6d1f0c87ba5fce0a6d4196c86520d144f495dbfa81d19dcc3a1e126c8bda608d21498148e052502a802a98140e05042792a11909e4cb49155158bf7022d206f0078ba1e310e2c071c03970399c0e8a449405ad0d1e966a60cb6131aa245c515205f412c684aa96994f23a791083ec0b4b3b826922afdc037801c080e2c071c03970399c0e8a302c05ed23c5d0f18c10c531aa32d80c28e77e0af205269a650fff07fd81d900fa807e221b7215e4149c0fff278222e799d652b2d086c4d389a8f402b05a30ee9c9d8e852227651353109920b5705ab13b35196e4d1e42e012f2c9de08fb69b93068a05ed219899dc484662188a19080bec05f921562376c0a4c0dda14da8796a76f814980f2d372617b4866260158adf495d8bcf742a80281c0c840c8702fb017e485588a4706ed83e5d1c3c0e367c21402b20078adf65dd43ffc0f4ccd369d8d0cb79d1b0b571e7f4ec0275e23b6c0f3807a89d710400420301d681d9d3ae29d6e877903e701f94196f39ca9b6e4eb44783cdb685ed219891ffe0cb72746b349d188c0c4703120189419bc07fc426481a288c0ecea2421b100addc9d3a750b8207f160159339274c500ac0f288a56100f214109cea1eda80560c764a8ba36ed0a689f961cdc873846ed81bc00e08a1d29ada4db62744213280ea535421ffe402b273921d680f380f9b03e701f511f6c4d274264936e10d1405c0273a2295865cc850407af21695db043c6d10f718921ffe4e6407fd81d900f4c07e103f110db99a4e85792669a1700947c84369a6f040145ed300ac09924e4d42ad02ae815760abe075d01e780fd04d2766dc21a280b8005a51db001ec10a0842f8452b10b6c78f42f690cc4ce17432081908190c076a07ab83f380bec05f92693a1a280b803b7f421b138a81fb6ce37452b0a6d5203f0ab20f2c85c107f3210053c9eabbb4737a2bb81bbc3261439801078107e16e68056057925ce0bc110f2c8dda46ed8397c1d0e2074432f214a00a54058207cba1f0560ba37bc08dc4b6aa70a336948056caf6080085ec66e722ad8156e055c034502e3c9c144d5b1f6f057902d2900ac9be8057e46c321b15416e8d17034801a801a7c4df82188a29580f1c887b08dc2ed2a015814101ebe86317ba3379f569881bc00df00e6703a28a7a88056078e42e0821ec1f749ccc59c68ce397f660d864737239bd1a2e0ddb06ef01a800e080e1f072b01d000e120e260395039fc23704dd266c4c361a0158be259ae005544161402b26e31008c9b7085a59b8f402b15becc09a015ba318200217b18056057926dc22658132e04cc04cd0765017344d5264d2210d96edd33050b81349e0800849a47ff810200812093e03b701dd80ef2078147871349d0992068a02e01369160c485799ab74d885a48abf70545625ce03780c5201cce0ef76008335b9536a05c1077d2176417ae8e6e4737a376c1bbc0704070f839580e800e260395039fc86cd029680562b7d200792ee90af24010421b135b9091c05c1077d30a806fa086f0037c01c580e38072e073381cf00e8a4d701498b0324b89c15500aa51b3253c61db21ffe0b461dd3935a10b521e069acc84ca9aa10fff26b1a16a43ea416a41ffe0ffb03d301f840fc405a886dd4baa1faf0b8e9a0d0fff2015814a80a5007be5f1b87c887cdcb868294015e417352c0a1e7d175217364a3e65d3a5e1a0078adf6596410011a2c4d3408150fff03c101f501e4cccd3452b02e7886b6fea20802893647ff82098129e078245cd4a35829310de6581500ac0af2ffe60d6406d5988d0bda434502e689a508bfa103a21e59947c8e87480fa5e1a5d9cb8687ff934510af24d162690ace643c143ffc9a3cb3990f030fff22ea0ce640ff80ffb03ea01f880fe90dba1ffe33990ec90fff2682a1d380ea4075a075d01d880ec88ece03b503af9774e8b9a05a30f43e51f41005126c8fff2668117509980ccf3441302538129e078243c282e68947cccf44264931f9900c221c76d43ffc99dc87e243f281fa25d9c2f690cc48fff2671a311c0c4807fc43450132416aec88a0a092b020cc48fff266b233681ff6868a05cd128f999720796452b09785886681d2998e4b86265c83ffc998a8a561e4d0fff046b81dd81dfc0781478383c381dee8b9a7a150fff25c307f487ff92c0996080b9a1e4d467090ff0fff07eb21f700fd807ea03be03f6e623d00ac62fc0fff2657a1f380fa88fb626272d2ec17352b121ffe4caa47fda1324697731661ffe4ca226280d2ec0fc4436e664b900ae63643ffc099207e221b72d2ec673a870643780377c5e084acb42e6132507efc1da2622c3ffc990a0ffb03c101f500fc4436e663f2d2ec673a870643780377c5e0805c9959734bb0264931f91dde07ce256222e687cfc2f690cc48fff1a5d931d1188e062403fe21fb116aec88e1ffe402b263483fec0f0407e207eb21724947c843619d5442e8200b00ac98b2882603be22e68947c843618a2a57ec871404760473811d4092ab09d6f390bda43313314117f40642064303f6d17343180947d381445cd0ce640fd80f9f03f503af809920b8f70290b8f90c915c10bd90401449b23ffc08220412022281128112c0e9e075b01d951d9e0ed6076b82e3c140c4c1b45a3016940800849a601583afd94508436260e110bd14ac0528029501d410eb08eae60248dfa088b0305d0a38846e08d18abc77cab0526883f402b20078adf497488cb703450132497d2402b0e7a130390a98459328e3402b15b60fb3450f08adb802909364331300ac97dc84a5033601a2809921cf425c503c6d786207d142b0016a490168ddb072d81cc816b440cc42a60291c56d80f86457fa2b6e008d00ac8c46068a1f6692fa123512e2a0bd8866160158132479ee1cf425e9a14880a5435ae478badfa07b00a8f80355231ed18f48d170627818a40daa82761ffe3a3402d48df410de0072e073382d6a075c100517b48aba055d82af80ebc0ef603e701f800fd00bee02fd01a28099242db078f2295a16752ec90ebc0779077b01f940fd007dc45cd4670a5d22235c1d3c0776077f03c1c1e1c0ef745cd128f916aef43e1bbe86f003a4c62b849b32d449734894f03c281df1971a0eda45cd8221e51f419890d144b92433701da00fd88b9a2577cb66849b32e2509520ebf65ac22e68947c8436029340cca5c2a3fd80fd48b9a90ff0bda4331300ac171e4ac4237532b350c820642064303f6d086c4b5b48dc0bc111bb4852606ed8397c1d0e2074432f214a00a54058207cba1f058d188471023b016e47f342f690cc4cac425ada311c0c48079442640221c169e4a4a955746ea651f2221c3cb424d909520768076b81d4117360887946b402b02a6051c50dcc8dcf43742345c1a3c0690035501b241b740dae0364024d980564b3944a781e140ef88b9a251f210d85d481396966c0ebf05c7cb2e849b22e68965c84a903b403b5c947cae7c885f4ac42563462987ff900ac0ff80ffb03b281e040f040f4e03ea01f880fe80cb72580a153028e286e646e7a345c1a3c06aa06d712c25961485792586a10d862fcb7e81c428170053430e1e80564acb42e0317e87ffcb0587ff83c9914ac4b0422c98fd682bc82e78885f28fa1ffe436e42bc92bec1e4c8b9e95e1402b08dc12bc5086c052621bc910b90b80340d1ab8c12c82e4cad68443cad6a015814984ae8e8be126c8662656ca2e98174e0ff6243fa1a280bd287384378073d08198852602928291c0f248f7b480d8f8f82d492b3d0d14aece1ffe07fc07fd81f500fe8436e42bccacb9dbf81a2a19e521fd947c3f6e1ffe07fc07fd81fd0946a3f5a1fde0ff690ff0fff03ea23ebc1f6d252a126ccabc4e872251c976410053dc68df7437e2376c1bbc0704072b0389860cc855105538752c09ea841444530c090906d2a9c3ca41265093087267873402b222f8b971155e05041d5581ed918ac4a8d4617830d82b7a8660436aa19101a2e0dba0375018f124a88534033aa17540bac0bd7577087f1a0158e1e870d495a71e20036e91b7686de468b81a341a3c0d5b0359036381b2e06e6035801b281bac0d572533a1494148e0f7f43e52406d0de0073805eba2f590baa0b2e02c308754523cc606455f816789b9500ac8198c7892527923dc1efeca5c42c32e8a40f94c792203704004330b00ac163c8b1f420c0102909b4042604e3ab96d3c54867270f3040045478152813cc84e26dc705221024b00ac88be25742520014a00a5407ca63990f7fa015830ddd17c19891ffe4a35466d83b5c0f100ffb45ab81325dbfc3ffc0b504a2e452b83ad81ddc3d011f4f0fff251423b581e1e07da1e808ffa87ff928891d9e078407d70f4047fbc3ffc805649bb468381a100d0a068602a402a580a980a9a054d851c50dcc8dce46e7a345c0d1a0d1e069d01aa81ade06d00370035dc0d1c0dae250121d681d6e0eef24a507d4a4e0b274493ba49fd47533d098264927782b7a49e602002126993c8846c046d0236c1d3c433c5801814a00a54076c4773a1dc94a7e8492428c29f904b38325e088a0b0f70fd0401449b317c108922e7c245408d6875db889846b81d381dbc077a0264856f493a4852802950295871103b6a69ed23fa155c055424e19272511ae074e03bd10a4647f41005126caff64224811289150233e1d4c0ede71070fff03b201d940f02078203d3490fa4a08281a4dac19890e7007491acb10df8200a24d91ffe49aa42248112809500765423421324645677be1ffe494724d201e040f0407a692210401449b3252d11ae08de046f811c0129c0ede03bd01030161e04c924ae01a2893248522029348fe824d219858056496a4294014a814ac0774477323b6988b011b824b7056f4851c496f077da11d88d18a574468b21a391a2e0d1e035f01ba81b9e35b10335229ec0a9c853204a3224188b08249e16b6c8060db0c456434901a452ba4bfe139b048a8037801ce00e920bd642352bbb1671c059e1f060c59d63782c1e92ae900643a4237781cccc812149c0c372015925381df6bde3076d224b90bc241620ae21e4f48602bce9e80a1dd80f380f9b90ff0fff03a701d680ec88b0f0264b87187ff81404155c0aaf02aa124dd088a074e03ad0e1943b241005126c8fff248ca235c094c094e076f01de80f04840c0252123f90a4c2ff86454073600de00df6039c02f590a08077145878315808ac481c4467a30bc0b3c16121ffe49022489a3a980f3838890f4d0fff248701d940fa807e191ed0401449b324110892044a044b0233d1bee8ddb072b3dd3a43fa3e6dc32c3ffc1d3c07761c358781849b23ffc129c07824e723d9987ff82d5c7d3c1495c28c3ffc805648dc24662341c28e286e646e7a345c1a3c06aa0347036b82b7a48e3452b014a00a5438881e4d0fff17fc21bc00e0c339d20128d3d879343ffc0a4405260523814941e4c87c843df32224131e3fa5080dabf940de0070623743e6387ff82c3c915e0f2647ff900ac91808528029501f210f7cbe3786e348892454122ec7cec3e827d110fff0557814105ff087b44378031580e92481c4617815c47c101612131e0a562444922a091528aaf804b488d91470df746fd2376c0de00e8f86df0401446b211a991328e4e5ef501bc808288e06021004999d59295dd1cec873c46ed81bc00e0007220383012650930ba984aad31a21fb48bf94804e75a61bb48ddf46f32376c0de00de7039203a1c0e920e7a7ce3486443f5321a4169e4628473721ce10e728ddb037801bc81bb40e760393037ec0992068a17fc295dc0aa808d65d59046a85ab918a11cdc8ddb06ed2f04849b219898dd48a5e052f814c0094a066c07cfb1fe5168c0b0f05a381324902a0f1b64272bc111bb48ddb073701a298365211916b6068a241f215505ff086f0039c1e4f83451202d1bb60dda1c4021bc00e6c07389013040164080235908d48897022e01498869e48136015810540ad21d1d07af2315890388c2f0adea30d80b0a86d546d721c991a2e0d1e037801b000d920d8f039c015940b0c0bd742ea8590a0158d3f418ec86311a90895d084c51922110e0a569011041446ed2376d885437dd1bf48ddb037803769c1841cd01cdc05de17af47fa4557814105ff086f006fb037e80e6c073805eba177975460499447d31cd834532e687ff900ac8f968d070343015200a980a9b0a38a1b991b9c8dcf43742345c0d1a0d1e0348034e80d5406c90368036e81acc068e06d7035780d9015bd026482d5c5cf0442f17fc21bc0161e2ebd471f81cd80e70055945eba14100bbc8f5e45ad8c0b82e2d00ac8eb08c370527104741e3684c8222f9003c16ae088723d32293c1f0c840060158e8bd70d484d9029e036e91b7686de468b81a341a3c0d5b0359036380daa06e603650355c69ea478c44e3a1059730500ac8efc850407af2315873ec95a71c35236e91b7686de468b81a341a3c0d5b0359036380d940d5723c4c78c837801ce017ac8bd745df01755c2bd00ac165c05868ebb0400424d300ac082c089e02052251948fa084f029f0b96c4e3c100180563a2f5c35236e91b7686de468b81a341a3c0d5b0359036380daa06e603650355c69ea0b2e02c311d75112e0416046b210291bf4884f021301bc0138ec759172da14f07c342c7d163c85d5055fbdee83812185834511cb10a4c04c905ab9117c4ae8473722178bfe10de00e3f02aca14101ebc8c561cfb30e282b7a8c36036aa36b91a2e0d1e06a38357c0d7c06c00364836e80dd406a206e7c62ca015814a00a540f8643dd31160237044560ade904b12232e2161e3684c8052b100b480560b5704438cb995ff08504037802c3c88be0f5e439b01ce018ac0bd645eba2ef80baa05de45ad8f0240f7485250298813448de447004adea30d80daa8dae468b834781abe06c003648363c13cc858602270159548f410018056386a6066236ed0dbc868d068f01b280d2c0d571a80810f9109e271e0800c02b03190a3a48198af2c09532d415ee7518a40b531b8e5dea87004703a19600cb510ca8d02c68d0293100ac0992469c421b11b39185e0c370adea1a281b5c8d1e0351046e234741249120c090704a328d31f0ece0518d411af20802893659c7300c11cdc8e6f4231022ec08b80ddb06ef0c9850e080709020f0a3a8255410010934c02b065b81a2885f28528029501f150f78c45820248d64d60ba11b8035531a311a2e08e6048f811d01aec09464205229e8136e054e42850518828201ec587140c568c9141436015830bc186e15bd4345036b90db08d1e034901a880d2211b812ba111721c4cf43de80c10010934c02b20248d64d60ba0d56435621a340d2006b87c0504c905878f4101e3e8cb703450295885f2850416990a20c755646714617911898931122669bb004208028bda47ff82ae8157607ce03f001f89081c07dc6314919781e3c84c814709004d110e0aaf27570526147081324196e068a2015918e085f2850403d8231588c9e91b861c52f95c351500ac8c9634fd1a9cc648861782c195d7e1c9a0cc2c02b1a7e8f7e028de334b463b21aa91aac8631068b81a340cd486d50358014d1fc0500ac0aa80528029504eb50f888f77421b10e2888ac15bd22c23779a015c465880302d3d7e741a1a311c24d90cc48ba605d3bdf082d2c126a0158341c0a98147143732373d0dd08d17068f01a400d5406c90368036e80d1c0dae036402f690cc4c5f04623818902b7a460145a30572539e804c9191107ec849b237e80e0c08cf502904aaa2c981fb109920b5722fda10d8ae4cd3d880560794452b080790a0807b6575203158138e985318ef0bda62ed22fe8099245ea21488796852b081d11d0e8e8e46ed8379c1bb4070407038a6d476feafd605ab81f051fb695bd49ef15bd1a7b0ea801ffe04c902e238148200a2f691ffe082704cd81338133e0ea7076f83cec0f4a0f4e43d503d68081a081e05f782fd88b7685c022de82e6867321e820c380b9a0f41049a6015916512b7a8619036aa1b591b5c86d8468b81a341a3c0692069d01aa81ade0d77035101a448552457b4291029580a50052a03c523cd90f32a57408dc0f868092489060483825194698053204e3228b8286416a62c9473d1ed2d00ac8af6852202aa8e05114ac0528029501e291e6c8799622c046e07cb4053c026c8f7e0203a384042a721aa90a620d1782bb068a065b915d90a0204c98623454803d0218708ad6852603c52132026fc37d1038c81c720f6418d880563399426490a9d0a080f2f62a622bd815ee057c19a5a51bc5d7c86aa46ab251c40de00d17034681cf80e8a06d5036e01b680c3c0660465fa19100ca425c07f07402b08578569c39e8c0a2161e402d026490a9d0aa00aa6028203cbd18ac44ad227381e297556376022929117c80562ebe437801c081c8e0498424ca12048a160cbe433021948185e40cc5b3d042f589de8c7b426cbd9ba0158baf90de00702038c81c701c8e0498424ca120408e2450b065f21981144e0652061781e650a6245084a38a373928de868d2277a35dd82fd14240ae2d75e16dc2b6a0cc2c02b03302289c185e07995b3d0134418ecb6960318842116d700f36613a113d80cd4c4ef28df066243380192419bea26259c682b1c3d141b991b9e8d17068f01aa81ade068e035b3668a015814988976c34f175f21bc00e32071c039301d1489ac854a026010e2951e404910adeb65aa015913140cc08a27061781e657bf034fd0298831d92440054e5a90814f04ae80f36613a4283a01588939185e0cbb1a7e828f818ec8f3643188f99212e500ac605c95bb061790e288958874443a2a1d191bbc06f003790391886a0f116118cbbce8056302e4617856f5197e86d5436b236b91b5e8652068b81a341a3c0690035501af81aee0dcf06b7051c611541bc00e7007490cc110df82ec82f5d1cdc8e6f46ed837780e080e5603a001c241cfecce60802893643312377c0e0429b5024ca126188d444750467a12e4086204145d4c211e80e08942746ed833b8f3e424d90cc486fc46fda37780de40735039c82f5d19dc04b00bbd04015029010807528b81108ad063c60ae214d092a419817a1c29b57557402b0348a73955bec14a00a5407c5622b07bc83512a38146341b550dac8dae436c2345c0d1a0d1e0349034e81a8e06aa0368035dc0d44069188830401449b2237811be335a1db505c180d30400424d23ffc805630015f0d01249120c090704a321029170c8bae0299358f93fd0dda86ed8379c1d1d0d52086c0401449b23ffc875e844902250225809500ea6075d81d95102e068a05a791078110e1d420cc28662601590fcd185e2577473b21cf11bb606f006fb839b81d0e07490264811a50a080bd645eba1d55177c146f21c50f7e06696b4fd0a3881aa91aac8d17034681b540dd806b01fc0215180a68066a433d018c40cfc8cdf4329223b833130f4487a8c3de473b21cf11bb606f0039101c900e520e6e074381d24197e8caf066fa33b8193443d721163df09ee9a15c40bc20e5761d1237780e90a4760cc48cee033b05959be9a1bc00e58f74e0cc4c3c0473b239dd0e788ddb06ef01bc01d0e0e5703a4832fd0cc0afee064d8337d19fc168609921cd821dd0df4d0de0306821bf0bda464d832780bfcaeec43780850152328c2e1242216d4583419891ffe43a4434501a201a1c07d4066fa1d250de00ddf5e09438745a7c39d865fa3a1d1bb60e5b0399156885ed2bc1109920dda46f3285291bb60de70392039b81d0e0e7a05eb295dc0cc0865905bb017f9182c2c1a1537098a526295706fa10fff03ea10e0d782424191d5437691bbe8de646ed81bc01bce0e8703a4839e85fcaf40a1ffe402b029401f21518c11b886d5052802953888a015849a9f5b4bf957fc43ffc80560fd6465bbfa787ff900ac0a543e4d0f7d0550055301550140e050466e731441f3e21540154c05540282333592f0b0cc51bbe8551055382abc0de0feb217b48662473b03a3d7f54c13935cd00ac0c72147143732373d1a2e0d1e035501a3a054412698056050e4473011d0128c90994350a1a341aeee2460bd88661465b90c450be40be6063f031fc0c80076903c343258331297854f008dda46efa85291bb606f0032c03a1c0e9222a219bf2e4f07ed300ac0c3834895a412149810f605c103f9216a43ba237cb437801c580e38072e073381d147afed306080085ec617f10be50ab40ab6055b815700eb80778079f01f301f8c04022015828185c9e0fb742d2bda9a015813281e6e079e202e402385030100517b4c0a4215ca2ae81576055e055f03ae80ef207e402070207c17dc05fa217022d186f9686f006ff8399c0b4a07dc6009b20da15f8e05185a6848e216b216a45d7c86f003988399e005c1f71169e32106f970f1e616781f71169ed75e0af2402b15be873d085848cb603e22291c6fd014711f668adb0745afb5a85588ddb039932de8617816a46f9686f0039302c19dd44100517b4c1e344cd81338133e075203b701ea4081a0bef05fb016a6153c18d81cf60e874475061c05ab87a09be5a1bc00e040719038e01d14853907fe1d1ebd2746ed82ed8f3e500ac0a4c42904a38a1b991b9e8d17068f01aa80d1c0dae0adeb4f6a11410a26120434e91a7c8d1703480345985b509701e6cc2742141a30bc196c32fe0cc2866260158d3f484ea426f066fb09c90ce0295a46278347818ec8dcf2349306e1d1f065802a10a3e82f6300ac73a02f9e0cc486d5596c2345c0d54334b027323cbd134e079945370579566be289e8056054a08dc2130051e415bd2bab402b026c8647484a8854a08dc213008296a31a8056424b0272adfa0809234fd03552345c1ab6e4d2185e15bd465fa1b551b5e8652068b81a400d5406be06b741fda01590499185e15bd465fa1b550dac8dae46d7a19481a2e068d068f01a400d5406be06bb81a881adc11b884550b76056d0b06a0fe832d879b410d84ae88d16434621a390d229e94068b81a341a3c069206dd035980d5c0dcf036c056f4126c86614331300ac161e34f5063b2316c0c62066a5a90819c01e5e8cdf45e382f591cdc873946ed81bc80e0829e646fd822ece83c1e2983f107ce09b2053c028ca27197062153a110e0498424ca7c606e4500860f40c02b030e04df80b4a41ec09b041e4849b2291c0a4a0f3643ccadfac095488f66fd3402b8261411a20a122d186f9686f006ef81be00e040716038e01cb81cce073c03a290728839841cd078faa6d4093084994f8c4022824741c993581072572bcb93c75f5071d4aef052a80560ef707eb814988370843612ba21a390d228d1e03490373c0db014710adec02ca015906b0834691b8435021a891a2e0d1e035501a381b5c15bd2b93402b031c851c50dcc8dcf468b834780d54068e772341a00f4a104ba01641269126c8bda4330a198980560b0f1498ac1b10bc20c2f0737239bd0e728ddb06ef01bc80e080e1f0727839581d1e0e2603a6037ec161c416f05ad0cd7866a63d2a03e2a337d421885fe60248dfa0518c06701e968a4742148066a43de279e414f604aa42a7212d0edd41005126cc02b05ad900c1673040c9021701188117604e803e2a10510954bdf81d01820f8663a1ec6805679920800849a42f6219858056054e429f029f870f28946433522ffc113c0baf0808a12b970f6164651e456f66f969cd8037801cf00e8a37d36029a1409d12b814972783af81dee0fd7209c216a46f9686f006ef8a6d600bc3c7d0a4c4124421b104c977563a3e8056412f1d1740cc975f81cf00e8b049e80560c7a463da313c0c52a642185ea4a680563a2e7ef3411d46178a2300b5237cb437801cf1495500ac56fa25748199057902d29039081d03c2f208823be981ca076c42e0c0a6a087210d906bd03948217029a16acf13a0c3805a91be5a1bc00e5c0e6705ad100ac81f085c102930e8b880560b2e19af01f196fd0147115b63f48a0158adf4805640ed05970cd780f18becd15b60a1e1148efb568056054c819540cc45238cd783c641d981e0c40e2430e3481a02f1035906bc3c9d0c38087b02d4877446f9686f0038b01c700e5c0e6703a2bd909ed5016a46f9686f006ef81be00e62073c03a29030e053500ac745ebda528e30bda465b098d568f4891720323b8c99c68ce397ffa8e6e4737a1ce51bb60dde037901c101c9e0e5603a001c240e540e7f06fd9029c161c339818908178480608b3e445d815d8667cd15a1b5cd3da65cecc720c38e0520bb301120934866142960296814b6075903ba83ce81f3407d50663901701f3cc088421b1024915f4057c70294090602f15ab83e8302281e3485c108d4256c1c0a5017515f6d0a2810007d0602ea17041e3485a90ee88f6d5e7b42d6c0b4a405e078d219897b6a38144293016a46f9686f003a28a44d80d007c2603481ee50ca03d2d1dc8232bc19bea8d77a4f3d6d08010bda54d2a32d846c68614064d819403b7a92b642a128d782473ffe9edab81485a78df2d39b006f0039e01d146fa6a14052bb82f69525286590747a17f91bb60c16073702c1916ec2f5a0d7c8d7e468b834781a2cd6e6080289365ab50178409d04036020a220ec107c40354234acc74806c19d51a3c375e7a20100608028bda420f020fc65e248b60802bfb4588b3b94a015c0299d48381483bf03d19e93416987b68f9ca0e00bea477dd232912bbbc349ffc8f3f92b1a56e85ab885054272a0a5499c21bc0121e1f18037f0dc482404f0d10b520c2f670905a9640f07dc5470b5d782451f2b9d48377786a32e1e90d2406e928e3066242e083eed5782400205eba2dbd1cdc8c9b28b9066242ed02ed87a4e337e172ef0c60b80a4a60bd887b507b70be78200217b11ffe04ca04cb0265c0998099a03a883a981db60ede03ce01e781e8e07a647a781ea01eac0f57034501870140c3fdc42a6051c50dcc8d1703552e3a82648ff547fa29d9442a4816943b5c73ca0a440a5616eda21ec3c4c16947f8e2e3a43552355d1a2e0d1e036f031ed0c5276c60a4c0a47029281e250f34879842e701228196c3f9a5fc801508536a255051690716038e01cb81cce07457a5104694331237dd1bf68ddb037903a3c0e72d65e0e0c0e3f03a48f10d9d5c291c3e44d2ed0b80fd7e1d1e8749474b2376c0de00de703800377c1c1efd0a196c048a7f210bda465b012287f2029b5024c2f0d10e00a178430a279085ed237690ddca17146ed837780be807000743838dc7b4e892f4288a39388420e2b1678c18460cc2854e453f019a90c540c764de590848855846e00cc2b50b1efc031ed18f49048062f8fdb120940ce71c5612838330a19a96fc491ea1d1e8749474b2376c0de00de703800377c1c1e29b555b905a515b60adf470f43ecd1f9f8fce50ab02fe54747a1d251d2c8ddb03780379c0e000ddf07078fd0866980fff0793246a1d17cf57d7daa28de4e662158474f0e2b21ffe33ac54dabe6387ff8148814ac2dfd0793246e1f63c3ffc7e6a898f1f648f2687ff8fc150a083eb956fe81ed10a4c28785c3523158170e857a06dd236ed1a2e068d06c701b881a4c06ca036d037587e300586148522c790b5c044e12e02c6082a48149808008fff05c3a15805bfa0a47143c2b3790adc0ade06278b4500cac040a512ea13541136f74a093489364330a3ffc165c3ec9079322e1d0ac02dfd1d17a291c0a4a07c843df232d870d48dba46dda345c0d1a0d5b0359036380daa06e603650161869ea2ef8148522c790cd485d505d70225c0cf409465454812d00954a4994537823d8536a89674aed8dda943c2a3640bd88c7b463d2313c0c1a109f5c56161682f6219850da0b0470da311a802933a2f87ff814a80a5007be43e42a3e06b26a8de463da1aa90c520c4f068b81b554c843ffc0a083b600f690b0f02b88fab51bb48de646ed8379c0e480e7a4b653e891c358ea7c7d5085547d473e821f36a16111beea0fd4aef0661433123ffc155e050417fc21ed10de00c56038301ca00e58074919a602c381e4cb4fd063b2316c0c620b3e5a90817984ae80cdf4a37b39a82aabe768235223597cf8bab24383255c12bbc1c910e4c8ddb037801c101bf40401449b211a911ac88bb022e133282ac0bfe10de00706673b05a670250bda52bb8bf944af8852a0802846a446b222ec08b81336420a2376c08444b026a4295d20802893647ff8f10c5fac0498424ca1ef9148cf84628e28dcf5bf4234780d1c95d208e808e6020522519136e0a7a0e76a14282a7410011ffe305d1ac9acea91aac8d57435621a341a3c0690035c035f81a7c06d205c3211d8092489070483010297bf841962b7a8619036aa1b591b5c86d8468b81a341a3c0692069d01aa80d7c0d7703510373c0d2211b80a38895d07c3404924483824184698106544e3214c8145e153a0800849a423a023980814894644db87339142c271a430e1f2208028a3f451f2219c270c30ec45448584515607468392239391bb606f2073b01d19494c34f809248907048301029128c89a70299015390a2c14320d7cb4fb1afd0dda506f812610932baad4557bace82f4215605e7c17840ae205e857fb8b078393239390de006f206fd0381866b812620b8437b51968810014ae8357118a1810296f5a84c004bf046e1613a06a048f98345c8d1417858b4423b841d419851b0c934b0d89044e08150662477d22d680b82335303b62337d7a5029b503380f4b41dcea35b1d4221a100a900a960a38a94fd1b9c86440346832f91aeef6460c383e7a2b7a86d546d721b611a2e0d1e034901a640d44069170e53c2f1d7d2f89454dafbc833028d8ded041b991b9e8d17068f01aa9dc8c2f690c6c05fe4f16061e830e0fda82a408eb8a38c1005126c88de024c8eda9489aef000bfc8659786b06520a350fae7a9b04004355235590d588d17034681a401a2c06a006bb01ae01a7c11b81c4d2e24546d4d038200410050cc4a999465b0d1e909180a9e02a1032f908288c9b032804ad919bebbe245db0229811fcceba60ba35934355235591a2e068d06bb01ae00dc23bf2423a0247c081489b70a310400427321395516e35af5c62026dc513006d5436b210291a2e068d020e036180d840aff58b4857082f6217c41fae8f275df82e0510a4c05c106dd21b790fe08d17068f0a44d1a2c0d570273213957a6e07c95e990a6b03dac100568f4848c020a210548bec10010f92b89604db879947bf42f690c9c053871270bda432ca2808245347a97e10936824d219851ffe0b9f02e8017480ec20ec6077f81e901f4c07de07df83f9d0fea07f603fc01fe412760cc61e800f42c3f4c10b9dcd41325a604377d330286f0609d0b8e7a0b04c9702904c90ee88df415e08d2fe09920b571a60386b92bba9298264b86b82bc8f3d40f2284c802e70f3dd200c87495537aadd852b2f2d94dab3848247013240b4a0a06065b81a28792a087b0200210050c38339942e0017040fdcbcc74291015500a54052807bd23e396b26b05d03552355908148d17034681094136e0907069381b540d943cba456f8216d0b522d310f27a835d115c0414439ca20ecedb4149865b03ca91e5c2345c0d5404e55e5d2305c09b80f8e575f21bc131ac17b1206e2f9e08008d1606bb010295d7c86f0081b817b117ce8c17131a884311f1c86520483b05f820021b250d948d96468b81a341a3c0d16069d835581a6e040a527b8139909ca89ba023c8e38110ae0a9b09250415043b81870673285c002e081fb978de85220295014a01ef48f8e423a0269c60ba3593547c01aa91aac8d5a468b81a340d2406d5035c01b280dc206c602f621588206e0aff464b82f9d143e860d054b0c7a9e3421b551a2e06aa03648149852be139a0a4c05ec5e2902f9d182e2ebf0200a377c0e8a210c420a232bc0b52045c0f27ad159622ca8d707372245862388ddb776f12d646ab21a340d9440de6f84304e60390936447b011f00954ba9402f20150504a4393815b41616126c8986026284aa835f235fd1a2e0690036a81b981b7cc0460802858542c22211907d4309c5bf486784652219152530b5b1e1721871dd3c24d90cc4bbf5452b8297814be053003bb01e701f4c0fae07d781f680d140a561e07a10d80c3829b546ed2376c1c5e071e02aca14101ebc95a71814214940f7488fb6265061c1e0481ee90a4a2b7d0e7a3c07847d8194111c417b1745e947143732373d6fd00d17068f03e190d540dae02732139549ee38c403dd22f9d17fc9e3a777a3be51c143be793f20325d2a3c17b1603a19860e008e0746ed8379c1cec0e8f07472920852b016a5441cef69200caa6f0e9305ec4330a31f80bd88661432001f0153603dba779a066254daa37691bbe9dd146ed81bc008ca0708038301d247744337e0bc429b543772377d3ba28dde03780231c1c2e109b049b21c180e70ee8e17b48c9e124285b9861f01ea00fac07f607ff032ddddb41540906c18701ffe2d1545c3a1b410da28d17068f01b980dbc147170d50ddb0737016a5836418703ee412690944076603b4ab5e896685e9849b2198919ac05da178422f1809548a76669b040145ed219890c6c085e0218310e841d844482d28e8b9d17c36b8ae4cee31197c8bc610868745849b232f91d0e874546ed81bc00e080e8f039c012a960d68bd745db07f185ed219890c7c0641032103218190e076a078703d5c0fb20fce03fc81ff80bec05f9066b8ed781fb6868a106ba14040aa8050407b7a187076c207964293016958174eaad03a442bc39e8e8ce75aa3b005daca1c911bb6ec06126cbb171d9ea251c76923aea42a801550140e3b4d46ed83a1d03a437f81c3c0e361930048d8200a205875f43b3e081527c600de00ddf072381cc475b4eb9e0aa881d2126cbb30425c825d817ac8738439ca1bc00de4074506fd811a90aa832fa08028936425521c110e0c8ddb037801be41bee073407370377c17ac8bd75d8d220580868043119ae22c1d119e850475fd0401420a22dddd6c424d9155e3b0146ed837dc0e440e5f0737011a911ac84b91d84812a960461c16126c84b202280229c12bc05e85d6d02b68e8d41cc980f4ebad155eebf6164c115a0bc20bd6486005be8200a3a1d0e88874546ed837780de00dda072301ce008288bd7457302ed80bb8887a0d14102a43780399d80f410050828bae002352235910cc08a7443d0dfb437901ce417ae85dc056d127285db208f8617865e896482c1d159e177a14ac3aae45578eae1758404995d62a24d91bb48ddf46ed81bc01bee070602352e04c46b4759d1bee8ddb4a050936438021c091bb606f006fd011a911acb35c025c9336824c21c010e048ddb0378037699bd410050b0a8584421130259d558cbe86ed242d1810c24d90e8a8e8e503921bc01bce07380703a05383802376c1bb4ea7e39e857260e008e0646ed81bc81cec0e4e12bbb77b8200a24d908f4042022810401449b237680e089dae0800849a5d36a11b011b6093f025003c180f0c0ef743450c1887504ba2a2b5b2ebe43780e9e50b820efa506ba15504fb2270e52793a2a0ed905ec4307013950d548d57468b834780daa06e6036f0ad2463dc12690cc2ba251d27a14b014b407d503ec024e8093c0f9e5d2b022fc74ae8d17068b01b5474b486902b950fff06a7835fc97943ffdd28c3ffc39e8887a068b2345c1a9c06be25e53a4d5d1b079582f6219857458ba38461f818840bdc0bdf096dae2b01b748dbb436f2345c0d1a0d1e068b01b2839e804e642d2b8ed9d1aa1e450d14b5720b4ae8c616b62e1e09d2295553bf10af0e7a0d42dc354e2c42f64d42c8e2c3c7d55ba38b24ab70632063d236e970b81b7a714839fe52ba221ec1a2c868c434721a450fd20fd707cf0345c0d1a0d1e0349036e81acc06ae06e781b600d1415bb45a3019850cc4b4f5063b218c40cd4b521033801ec50a081e9455c1053c026c8153914ce053138ed0cb703450e7d10faa0f9e42d28e7d839d8835e18ac350218f705ec4330ae4a5168c39e0461f818880bdc0bdf096dae2b01b748dbb436f2345c0d1a0d1e106ba1ac00a08e23e0b4ae7520802b47a448b8123008288452197aa1540154c1dbd42841ce882f621fa4739c8bdb04db0e134272c17b1733238ac05f3a139909ca86d5436b236b91a2e068d068f034e80d7c06c906dd01a601acc06a203570363c23700400596c2425409b233c6020d020d8134e041c14d081ec5139c049243de229b873408c6e02d3012690a0813a802aca29dc168ec1c60cc292f3463b218c813ec05861c21854e82f622ff872ea04e64272a4b580c040c0704d30cb602baa11b80330ae10969fa295a468b831d91a3c0d2e035f01b240c62063204fb827d80d5c0d6706c78373c0cd485861933815390ce805a624ed04004330a1aa91aac8d5743562345c0d1a0d1e0348034581a5e06a006ad81ac80daa06e6035801b681bac0d7e036f034f8237005a61c9a01f150a50394d426d0102909aa0c4f063b218c413ec066a42a72159019cc181272948c4e03141e638330a31d918b606310319019a90ce02eec4abb81bc021b886441c3c8d3b00f6289ce0e782141039f6045a4f4a012d0f144198509b2053c02a72e4ac0cd49db143188470c63b440740a6872ea71f807e907eb8e42c606e391c5c9021aa92318355e080084e5496b01368205417b10cc2b8ac05f3a13950daa8dae468b834780d7c0dba0351031ed18f491b8092a227d9bbfc17b117b638c542f62183809ca86aa46aba345c1a3c06a0036a81b7823701d5c532105ec4330ae3a5187e062102f702f7c25b6b8ac06dda1b7909cc868d068f01b280800917d420e0106858f412690cc2b8bb02732139571bc85d002e9026d8606e38cb6f9b05ec5c620c0dc718ab8cb05f3a1b550dac8d170346836180d8438d01c670aff82002107196c4100110b406320ae1040042f621808180e04d50afbaf169a7e8c7a8200217b10c1c061004dd082f4416e0aff420e040a83552355d1a2e0d1e036a81b980dbc10a054ac20d782aa20d7868b282f539388d170307123e82f621aa91aae8d17068f01b540dbc12db17cf0fda443d81a285d7ca0d74378015400aa8074514ccb4c1824921439120c053220b50bda4328029b821b88c0f517f09b70483a0e499e987b58200214a80a500f7e572887c985a7b883945d895d00f7084e65c2f04e59bcfabf380de00726039e358e90a0a1bc01bbee0aa106c4b5e700619860934866142a3014f814fc0946577c866a8e75b7b6944608505200c06f017e701c99ad6cac31c33431ed20900c4f0314a47a85a78e0813ba226b9437801c980e780b0f6ff1040052c185ec868b834780d6406d506abb82f8200257250c6434f51a828d404205413440a6209c758011da783552355d1a2e0d1e06ad81ac80daa06e6036f0d3d4e7ac19d02c8434580daad3da3bba84e552ba212401a2c868c468fa345c0d1a0690035f035dc1adc054e52bb21424282c1c99c174c0f9ad7c10050ae22ef34964922a839307a51ad6c1558200c8e8f43a4a3a591bb606f006f3ad178ee882f690bc20bd6473721ce11bb606f0072d81cc81cec07266ff9068a6eef095e3f1937e070210ddb0df32b7d1c0322a6c28e286e64374a345c0d24069906a32ec88330adf7d25e286a046a32a2781a2e069206dd01ba502f42d68603cb0394613210685ed2ce34671c8e6e46ed8393c1cac0b0e181ca15c40bc2210643090b3e84870150428f429bca8641b991b9e8d17068f01aa80d1cdede1b9e8d1e52b52b7d39d7066155be8df551a2e069906dd0bb2118f68d46544f1d5e835001b99bbf41cf00e8a9aea0de00706039c01d25835c17b152d62f9e1c7e0738086fa2f59126c86625771a44310d04760e0de007450330232fd193e064e2aef06a043512345c1a3c06aa06d735af8978aec8869d234fd3c060d17034901b9419749dfb3bc9049a42f621259092a88e70241025190d408d1703720495c0cb88be7430611b5849b21c180e70a4d6080085ec48bea10291a3c0d1643462347d66368d7b06bf0345c0d1a0690185a8239c1a6c06a8035501b380d380d9b02732a6e90b5804d6429b23018180e4a1e19ce153a0cc2aec855a3158e82c2ad6642c24a31860bace8608028bda445f8d2ec6be6882704cd81338133c099f03b703ce80f4807a903d601034103c07a045ab8dd410a4437600293078a82470221c148e0525079b21e65431420721baa21540154c36866cbb256f0f4a04ce126bc8296140c365a03c52221c6e00256f10a0a7a500de006fe038c81d1413dc0a56099c282953e3004811b91012010a10372f5b91a1b591b5e868d0348035dc1adc0505024503cd90a784b32126c86624797a7af80ab2a05d0ea38289d09e884aa433b04ad8e8ccdc45b8f424d93c6e9dcd025c846a83ccadc6c26bc3cda0a7804d90c4f2345c0d540dba0eeea269821084a360a706af2080085480a38a1b991b9c8dcf4374251bd5cde0d170346834780d2006aa06b301a381abcdb92080085500553015500a080f2f5b3d0db890a9014714373237391b9e86e84a37a345c0d1a0d1e034801aa81ade0d66034701ad81b5c0d5e1b34213643bba84d25cc1040042f62da2509a205311b4b0a5296d700f365b430db391a2e069503550357c3bba84e6426d026d86d7a10fa080085ec468b01ad03c1036bc435c21ae50d1a0d1e06ab01ac43bba84e6426d026d80814b3b317cf050c4238812652c3c74720bd8853c026c877750d548d5646aba345c0d1a0d1e069781ac80db806e6037601ac00db40d7e02a72da6d0c640c76509ea27e90c5012ad459782f9d194e19fa67808c561a76231d90c9242120daa8daf436c2345c0d2006920355035bc1adc06910eeea139909b2d9a20f329ce84aa1b6858487365c995d8179017ac8e6f439ca37780de406fa06fd8233d161e115a1b748dbb436f2345c0d1a0d1e068b01ad00daa06b806ab857256cd0853c026c8777509a404d134a10400479b278206cb8890e1b2ea13440a621ddd4286213692ae458183ccc126125dc147a091c317e1a068d8b50aa00aa602aa014101e5eb63d421b095d110ec086f068b21a391a2e0d1e06af81af80d440dcf08dc096590968053e02a7214c439d01e666be832d80afd8c5152baa047108dc0c2d4092a87a2598d8af1c4d728799437801c645134d8203d28066143312d81d4ae8868c434721a450d1a0d1e034902c3c1acc06ae06e781b6069ea0c76462d818c46a42066a4797a19c019be8bc705eb239b90e728ddb03790a7991bf608bb046b22298a13c10d86be8117d596c034780ae205e1183621ab81ace0dcf07372376c1c9e0e5605878d3d4161c0c76462d8b3e98b3325f824d2d795127e04a003bc83c180f0c0ef745ab8d79c0ed8888755b70526050332ef8200a2f69699c35bf455d02aec0abc0abe02070207c51c207dc5aeb8c84175f424d9110e0b0749d5a1c910e4a87264727215500a080ddb06ef01bc00de40704074781be81bf40738086fa381817ac8499425814a29abda14880aa8358745ab8d3f9adbc1b541aaed6be42829e9403780377c0e4c359c6b5b0629053321d6945c85ec8294078c8200a24d90cc4afa0505fa1790178e0cdf45dd012a90e088ddb037c837dc11ac846a4f71b0418200acbd569c4c3960802b59417b50bd745eb217689ca415c92cf4139509cc89b7026e234c844d84ae8200a2f6962cea57702b902b984cae16161f3c0fd703f48835d086c0a06052b014a00a540f1f43e2ace943de4d374140c357643f4a49b57614d539086c354f07cf03f5dab4c1b551b5c8d17068f034e80d5406a2609f32e766b309ee05878d351091c126a175f2178460d886f0073721be00e780ddb1498a393c1cac0740189082c38167c85760577098d4088887c5420ab26885aba58c9aa32d52d6a183e7a6a8e350c18bf0956c78fcd4307ebc198541ae855002820d4f50cd20fd7496dad035a6d4d455168c3516179a3536863b295d10c62d4860cc2866243d8a956c1e3eb4fd062b031d918b606311a90895d028de066a5836217840ce00e6e46ed83a3c5dd077521a2c868e4c12a345c1a3c0546029f013e41abe06a206e79b06979a0f9e9a8823e790f5cb4da5a7e936692ad8d4300f62b02e1e3f0b575e690dba436f2345c1a3c06d506ab95c982002109808502cda52aaa6a208008418020b05919698af0486dd21b791a2e0d1e068b01b541aae25742b9305ec4330a31580c520c4f04e7019a917ce89b63abf0661462b031d90c621084433529701134c053402c509e682ee02c9808a4116e18130b0782930291c0a4ad35e16ae2ee212c634cf82d48d34d4b182d321e3f34cf577101f1569141ef25e683c7e1f9e0fda45ab8bb090a44055405030d309086c103143780377da5f414a068a43e5a3ba2bc120de00726039e095dd81cc17b10cc28fff02bc8d09d0c7c0c7e063f81900199c0ccf03b483b580f0c0f0f03d601f681f9e07fa07ff03fe909923489428082abc0aa8050407b72d238171e34901a290a6c01f2c87c0575f21bc00e5c0e6703a28d15d0ca057be16acc0720a4c2f2d0f2b0436043d81e550b9c956e5d7e406e690085221a42214980b9c1e560d14052603caab4c9a14428180d14342c05c78835d68a2d1c217b48cb6131aa32f9197e8c2711c9a2df9141c865016b505a91775a1bc00e5c0e67039e01d1468a40f965a2bace34671c8e6e46ed81d0068b2293142f0832d8685e3121065f2326ceea415040a84d15a16b4cd7a126cb38d19c72a35c88bc14f1a16c2a7c14ac0528029501e551f2c87c054d803db90b5234401a22014f1a18c2a3c2370851a4d6e86a18200a24d90902090604838c1b11cdc873946ed81bc8241a8dfb04a38229866ac7306092aaddc0a350cb619aaa635826c99f3821b021ec0f2a8a5602d4b38482f6219851ffe33cd461f030fc0c4006210311019a00cd20766076783c180f0807a907d701f901fdc07fe02f702f7c1fee84c90503340899d904e686dd21b791a2e0d1e068b319499fe215200a9805a5063ba36e90dbc8d17068f05cfd1aae06c442fd12db46dd236ed0dbc8d170346834781a2c06a0035801b280d3c0d570362073d00934b3d303daa14100d1433de0793a46e00a4c0495424b24a7d12b4095702d28b1f82470173814ac33d502c0acf59151c05622e7f217e22fb0b461699202a99e8045f5151c5cfe09a4307442a484e687ff8ce640ec8078107d383f9c140ccec60bd889b6026d02f9d658212640dab0400424d217b10cc29db14f15219a9096c045a427d0215818ecad122b7d041620172e5109cb31134e7a216955bec259d2bb63a3e0a4c3c9a5fca15661ffe0528029501f210f7ca8c6182e846e0600228bb435621a401a7caf26126c84c604c384aa8338066a99bbb2da8200a24d908bc1e7b0234aa35c107604aa420a210c1979c796c331424d91d1e8e9646ed8379c1cdc0e0f05eb2c18c5ebc24d90b9c25501052a4ce12062a56e4378012e81bbe9586126c8dfa03831e0a83b0816956c441ce183641ba833acc0715fb8305318070c4450de00e6e4737a1ce51c8e074506ed837780de40740074783a680e120e7f06fdb35883271307865b0a32931ac10050862448214ac24be6570c44666723327668f042e08d30cbe44df299185ed21788195e0b7a465fa309d086423dc4b3ca6d50afc139509cc909504db32c1833121190118c333d17ef22edc4f5e0cdf48cb032bd0864100517b4883f1243056c82ec8c4c5666a8452664b207419938c4c508a40401449b2233d1176045c0255210510bb8096744232fe28852045c886e4100540e83131441f810785fbc927148521172829c89e782ecb30b824d234590d188d170346834d80d54069c0272a1399212a04d904db012154698093708f30401449b22f690c6c3104422902b58083c2fde4234a165124e2abc30304022ec16740b3b148c8775118b484aa454f2265846b24afd872c22ec0bc82cfe0b2c860822e50400424d211b011b408db023703c1c1e1c9d6608bcc9c2579ab2e2438f2407d4dacaf350e3c8e3f55eb87208200a2f6915760abe2acd326242d2ab5e820021b550db08d17034901aa80d2245ea659a05ec4348a47f0ad9417b11a2c8691468b81a481b7406e4036c0197119749dd9030011da8200217b109a409a620772b5e42d28ebe8463022ec08b873a2126c845e19380caad1bb60704072b03a3c1d34326b02f5217902398c2260802893646fb81ca41d2e046942290229c08a8326142180217c652a874843a523a591bbc06f206f38389c0e220e0f61b3093645ed2198964f605ea45e38179019be84aa4382a1c191c1c8dde037801bc81c4e073c03888273c13fe89fe42ce0319c153c05fe48c1b0d1833122f38176e0592066fa2cfd150e0634072d214011bce1c520e72b0d64379011481bf611a6126c866245e7307a826c968d8330a153914ce053504e71d3582d2ad158962840182708a3e8200a2f69646a3228441381338133e0edf079d81ea81eb4081e05fb02e680d140662431b0c5180f44a6b94378037fc1cce2ef3445d811780bc205710f27a39b91bb60e4f072b01d00161c0b3e431aa32bc0d020b7f4246a14a0ab2c1005126c844902250225809500768076b8c8ac0ae2c81e155e100655e8046985ed21989643e8c47031201a280bc2306c42b8abbc8200a2f69640a8abb02af02af81dec07ce03f40207c0d140b9a18a303eed4d7286f006ff8399c0bc2301e45bdac81d196c08bb091b05e1103bb06c9901320082f0815c45bdcc5180ae2aeaa08008fff18dd22abc0aa8050418bf0c7891edeb19b062b0113809a404e64e6581aa91aac91b8068b81a34252eb07006c701ac00d940da70239020dc0b0c101125750b9a18ecabc114b188dda46ed8c5181cdc1e4f0fa3093657fc21bc01bec0dfa038301ce00e920bd745eb2c72d094a045618d688cf8200a24d917b49cd80e3e89ae42944841442590233d10cc0b0742c22c59d181c0e764a9a8ada834502e680cc4b19118d9a336c62b4b97a0802b17558a301f456344046a4200a117008288dda46f32376c1bce07240737039e860bcc59e1bee8dfa46ed81bc01bb40e760393273685a38adf451c88dba436f2345c1a3c06a0034f0355d827cbc111bb48ddf46ed81bc00e3c0e6e074381c186302293755e6a14a80a5007ba58ab0f8698ad207497822c08c37742a6c28e286e646e7a345c1a3c0d3a035501a3973f440c53d2806f006ef8391c0e4c041445ed2c19c15cc13ab5240858485a3a8e482b88b3f85cd25b285ed2198962a4864106430c56840e8874446ef01cc05fce31461fcd052a029401f051f2e847404d38a31823704a5e5fb825ce18a42c534628c1e8a628a8471023a04a090ca01e665e08257760370475189c314085039db2823a8492c6270c4fa2bf615d5247f05ec465d232380c8c0be74f3c1241836aa36b91a2e0d1e069d01a8891fc194028a41005126ca95c420a211706242312602d121790178e28d709550401421a010c0241a88a7119f0bda4331218d80c243112421905d905cb0be812086b1045884b0d682f08793d15dcbbc20b4ab7de19fc18d6126c8bd74ecdb00f85bfa168919fc06150c6b0e6e3c9f0401422e022ec082892c7618b0401449b22f690c6c05d905cb0bf704b9c0bd74ecd8c03808288e6e439ca117010bc043006ed81bc80e800dfb0234a229c0954920d42f202a7c0a8805a25493a184831ac24d917ae923d473721ce51bb606f20382037ec08d488d6445b11cc84e7812a9150c27fa08028e6e58682376c10bc424618ae2c9e126c8e6e439ca376c0de4070406fd811a5114e04aa4543120d849b237691bbe8ddb0378037dc0e520e6e0383012a9114e05dc09d6211a5167417aa0d58a2ee0800849a584b01259092a88e7184e8962508149099468b81a4512de06aa035f036e80d24054e427321b6013bc053404d30a64063b4100109348857024101395128c95870d55040042f6234e91a7c8d170348034580daa06ac02052139909ca89a64b01093643312117808d28df746fda376c0de40704072b03a3c1d34073902f0817a90bb80bb702552337d150c1180241b0400427921068278447f44fdc11d409a44a5e1bb60e6e05c79060849b21989171e779e0bb4bbb260c2198a126cafa0505fa2ed8830c169477bcbe813cb282fe0a78bc960b3c2f5a0bd88d164348a345c0d2406aa036c0139909ca84d441070e0f4ecda379c1d2c401a2370b9fa126c8662438301ce020ba8ba605d38bcf868b834780daa06e6036f0ad8863d4167808ac8422160f0400426c8271d427a882f207b0401532d8bda82f6234590d228d17034901aa81b7406d80e4784e68add8569d8144100509309169424492be8a37851c54ab411a910cc1052513410061bbc0e66603d093645eb225d8e99c178523f430fce3f41d258094bfd15fb810064747a1d251bb606f0039201cf17eac40197e3431ed6010198620be2f5a1cac8e5746ed837781cdc07483b2b12a942f6231e918f6862e2b7d0a565dc509ef0a9d06d546d721b611a2e0d1e0349034e80d440691579307264ba913a90e7109364e6c265482d5097385f8cafdc037801c997eac19890cc08cbf464d9350866fabf94454417fa0bb2056616df066243440343866fc16595fbc87294957100685eba42e82cb4377d24fa86f0038301d244f5e437e0a52a27e08028bda42c2a1611159c0acf138f05fe849b2377d24fa86f002f201c185dd8a18909550706039c01d2453ce437e1d1e8e9646ed8379c1cdc0e0f257308bf17d0a10d85f602f2f48dc21a811a2e0d86172783edd5e342bfa0a080f5f462b0bcdc18f68dba436f2345c1a3c06a00362046e015fe078e44438fb7979baf9f82d4a0d197c88bcbd237084c003502345c1a5c06c906dd031ed18ac05a9044f87951576c14101ebe8c56063da36e91a2e06a008dc2f43824d23ffc5e60af3317b2a1a1428e286e6468b836180d920da6028203d7d18ac291e458f2175412b605d842d482f5d5db60e6e47dba376c5e36861c0382017045ed220dd0f1d0436057f83edd08ccbb6e0934850407afa31585e6e0c7b5138a36e91b7686de46df2225c113c0d170346834780d2006a0036501b101afe0946548f214f80baa05a9086fa1bc01bbe2f44421b0bc1015fe3ede5e84255b0f1d0526178b0153924fc0534027602f5d3cc28739445701bc944cc18701f6e8b575d851cd85d8105c0178d82e387dbcbc900f1c85ce1699255b8330a365d0d988d170346836e81b9cbbee09b228de5e0a0fb7578e251c50dcc8d1706c3021ece664bc680c38b9260b820fba5789a18a410f6061c09301ccc8330a82c1086c061c0e66236190d888d17068f01b980dbcb7920cc4873803a49d4e85abaf0392c50401978007950171c418208028442043f81051171cbb9e18f4a0f818f70baf0ceb062902eb058d8378291390a50856144fc15c40bc20bd647372376c1c9e0e56406d152a0cc50738095baee392bba93186578cdf86efa49f50de00bc71464110c8e3ea6b0873721ce11bb606f0038201c095e8c736054b6a58c0282097511ebe86f0148f2175486fc12690a540528052b03dd91f0e878e424b2125511cc483e0800849a4230211850898089a39b51cd812c6097510de00706579f0400574c8bae05d6c87765d4f0400474f2ea78200212695d5088d702360236811b6046e03b701de41e0e0f0e0f4322e6d3c4410015d481ddd573084e58200217b15d3404e64427810290830041604db0b9cd5ecc1388ae4424d90cc48ba605d383b1c1dfc078003d281f801fde0ff6173f02e680f2484c8052b017a51cdc873846ed81bc01bb40e76039301d144bc20b4f4aff2574173a04e58294029580eb0a8bb0ea10528052b03e1951763c6e5c9c139a0bd889b60319040d05f3c2d5c4ade2141499c2a9013d2820a5426c81bc03e300f36437f01d143c8a7a92105e040a42132e5b903a284583a2c2d5d00f413f909f8908444d309ce878f01e500f2c078a076d013257284269d2cbc2d5d52dc2d5d52041001092a8496442b820d8205410010bd8857916fba10d85c70854c054d051c50dcc8d170355036185c741e9e5b110400543f05ec8200224d90bd8ae0b16c421328132c0997026603a981dbc079c03cf03d1c0f500f570503021ec0f1284c91709214880a920a470292876b80f3487984797273c80d1405ce080da29b84aa006f00383038fd435c271d1aae8d1e036f031ed18ac1cf2414f040042f621985156c0ab702bf228181b0c86c4468b834780dcc06de16f28c7b87ff81e040f4c07e10e7a228195bec10010bd8ade3455b02adc0f9807de02c0a36190d888d17068f01b980dbc1471050301985259686290824066a8200217b15b84899604cb83cdc1e8cb74622e634ea14ac052a029401e250f30879a4503013910d549dc81aad2dce454d042e4a38c1985140c04e443552355d1a2e0d1e037301b7818f68629146f866a87ff8b6200f020fa707f38b6d50ac2058146c32345c0dcc14710503278196d6028185b38ab6c068b816055b520dba1131ad96834201a141534b0560bd8858142c02ae0c5b32858802c32345c1b1e8dba068f018e91b5c564e0dcc147115b6016050b00856258c1040045030b5c956fa054c02928adb00b02858042b10b18108148d17042d2b9e824d219855a2a8b9f02e8017440ba40ec603bf03bfc0f480fa607df81fd80ff2093b16aba341c0a980a9a16ad8b584080085ec54a382f9d583a8d8646c3a1b191a2e068d0349034580d940d5a0272a13991374a582086c04c9043d81e450b9c0a564ab70561092fa40d941a01b2609920a0616a72313c0ac2125f463da73d123e836ea5a7a8436043d0a54c39e88d16468b834b80d9206ce06dd031ed18ac290d03f72a230201482c25a462d2243c8a1488148e0f8e4345017385a568504143faa6d51bb48ddf46ed81bc01cdc0706526f0f6651cd23158089c0c7b4965a36e91a2eb1820a4c05ec45030a51c17ceac1d436221b191a3c0692036f0356934641c001c1eaf46140cb4460bac06480ceb0ca74aaf0400424d2b36911ae046c046d0236c08dc093f074f01db80eec0779077f03c1c1e1c080713ea2123809902cdb421b0b3dd1a0e054c052b2b9882f629e0456d8058142c0215801df48b97166f0b37d1b748d17084fa35d8182e0610060f0a83941c80522029283b9d0ee4868a4ff315960bd905ec42b707a71472429595ed41001093485ec4330ab29959762cba45ed8313c0ac2057e4214073d110f4043c15b9234590d18852c02970345c0d1a0d2e06af81b241b7406c2063ba6f28572285980ae120d01b0d049a42f621985594e8a5a02970127839e8887a021c81a310d22868d034901a601acc06d805f3a26d892d4adf4e7a410010bd88661561c09e0457bc2c7815be8adb00b02858042b00158858c0840a468b82b7c08580856069b0351c1b740be7463da31e90dac8dae431481630162e068d068f0b0550d4a06a2067d033ec570c849a454b81524097009464257214980a4a11e20800849a4330a29680a5c093a06638b1700b02858042b10b1811a2e0dba063da31e9414086d6436c21a340d240d66034884890205410010bd88d16036aabbe8200217b11ffe0d8646c3a1b110d8c8d170346834780d240d8e06cd01b540d5206ca06cf0369c0dc206de06ad0161817ce8c7b463d231580c1c04e54272229380a4a064c026b21588106c2be052bf040042f62341c0d08068502a602a6c57d22c1554a382f9d583a8d864362a1b191a2e06900349034581a7c0d5a0272a13991374040a441b01259604410010bd8858142c02158815be06100e61840a8200217b10cc2866a55be81b991b9e8d17068f036181b5c058155df858082f62295c1d6c0eee079d03e680fa407d603ec83c69528e04c902e702f9d57ea9cec462b0a5d4210831de57dc058142b0083ad0fa0a9b542d492d486c321b191a2e0692068b2be182b0816051b0c86c6468b81a481a2c06d506ad15c982d602d982ec417b157068d864f4686c482e427e282c30ad105f3c376c0de006f206ed01c081bf675a6172eab72255c37de0e70a4de0bc22dee126c8662452f0297c2acc1255092c8400424d2239808e8478e0bb40c9b0b750caf02f10b7a82b102f9d15be102a57562cfa17b486624321032181fcc85e105c784304f27c24d90cc48a5e052f815650bc20b8f02d49db3885a0e568200a24d911be0470077da13240b520b9602f081a283c9e90c016f706a80355036e809c88c7b462b04d682002126908d808da046d811b857181db209348c4f081b242f912b6227e0b9c27bf13c40a80d419c062953372b724e7a015855bdc10010bd8858142c0215840ac4ad82418c862956f105ec55070a51c5f3c19850d1ca3ab505ea34780c5c834a0bd8858142bf273d14756860d417b05ec4330a36190d88a0b7468b834780daa06e6036f031ed189ead1e15bc056e20770400424d23ffc101c080f022281118111c088f0224012840e9c075203ad03ae80ec40764476701da8100c0a06568705ec4330aa8f05f3c18a4511019aa189e2c7a551e8436156f0132455b02b0d468381520152c054c0a38a1b991b9c8dcf468b81a341a3c06aa06af835bc1acc0dae02d48aca139e289df427104fc8818a1bc01bbe0702039301cf0562c8a560295014a01d3e87564757a21ec1d7ca73603b0211d92d8424d954800ebe443d8ac2d1d3e8df74f54895412ad4ac21155eab2a10f60e9f4ff4933882d48abc055ee887b074faabc8415c103152a801d810de00ddf038107aa40ac01f9e152e2271875f273604ba886f010a0a73c555c6a8ea0bd885541575a71585eba17542c74305c14ac0e9f443d83af9206286f00393286c829a096c50c54760619be8bc7417f0bfe55b505564345288b09330a564cef04c9156a22e680b9c0ebe443d8e9f86278ab0055900c7b46dda1a340d602ac90e788aae55118401a134c13c61a0e0a960a38aaae50dcc9cf1468b8357c2794499d217c85610364a89c51a2e06e628e30bda4818a1bc01bbe0726039e017f9552e8a9602a6051c50dcc8dcf468b834781ade06c906d70aa90217c2a401d7d052a0294029580eac8eaf474fa135010f61da5475f29c8c0ec084764b390c7b46dda1a340d9410be075f274e1157e2c7a54d4852202a602a380a920a47029303abd1d3e868a02640173854eaaa770e788313c18f68dbb434681b2854f290be24cf2a5b085f0ebe831402698ed3c16a454da9cf14ad384941210876a60de00ddf536b1dd102450a6d5052c17b154b0947143732373d1a2e0d1e035501b241b5c04e542732a968136c2f9e18ac1d521734a9020bd8860254592a27075f2132424ce2a3602f6219855476068a1522a1aa91aae8d17068f01b540dcc06de05f3aa8f463dc139517342a40429401364757c963039b025d520550c7a4317129894ce1cf18f30a345c1b74125418f505ec4627831ed1b7686de4346834780d940d5702732301c58f437ed22dc86f202ee116a82f62a7e117b62a1243008180809cc86aa46aba35691a2e0d1e034901b040daa06e6036f01b1818f48aff50448570863da36ed0d1a06ca217d05ec5505218340c1c43ce0bd88c7a505b81b790b008d1e0308116f82f6231ed25968dba436f2345c1a3c06d506ab82f9d0c2013964f94a9f514f10c7a82f6219850c1c062e0272a1aa91aae8d17068f01b980dbc817a0bc20a5614daa0de93d78bd6872783958161c16863ba2a6d61b748d17036aa93c94c0010010934a9be42230112009420769024e0a7050bd88fff06dd236ed0dbc8d170346834780daa0da706ab81b1017ce84e5430802bfd44fa85601484a14d02ec431ed18f4862a24a9299f14d90139909a4a6d2320899100f0284858ee8883ed3b0e100618ac12a818f70d57468f13648268814c409cca5520a1b04004272a1399136e567a0bd88dba54ba917882e081f414c6a86f04d730528029507b8824d224fc0f0c15a75279104e433d286a85ed217040fe4a6355489a32d846c6861403281dbd824d217b10cc28be743170183809ca86aa46aba345c1a3c06e606bf019a90a580a5a0a9d049a42f6219850ba005d203b081df80ff0296b05f3a4d9908008dba436f2345c1a3c0d1606ab8139509cc89ba2b3d0400436aa1b611a2e0692035501b240d2204e542732136808148400420e010682c742d384b9ca49e1aae12d622fb050407b32a4f10c5009a622371cf4468b21a450a080d17034903d991b7406d8063da31e90c504212080086d5436c2345c0d2406aa06c301a4409ca858050bf15f782f62421017ce8c7a44db255f849b216a417ac8bc702f20a3202554178417ac8e6e439c2376c0de00e8f03a2832fd523a19822086a6b9473721bc01bb607450747832fd5232198218ac163617b486624657819652b8c2f690cc48c9e064d817f9195c337e17b4873c03a2832fd0cc0865920a3040042b0041042c7415802c6c10010934880f02230223c0ecc076903aa2315809e48d5f43582345c0d1a06d506dd8564863dc36e90dbc8d17068f01b541aae93de093486d546d72345c1a3c06be0351046e094542ed84b3c56f50daa8d1706dd018c831e431ed18f48629449f0b570fb911972b7b0a0651430a06043d831e9417aa36608e8102a0dbca8c75131066245db02f5d1cdc8e6f46ed837781d1e074c066fa29d81936239521b905e102bb0b7a8ec28662896aa8b7835021a891a2e0d1e035501a381b5ca2ee0e2c071905078a27820a840a82f6295d009caa08342002139525ac965e126c86625454812a943fa86f003a48957919be867805dba23f833121c111c1e8ddb06f383a1c1d2c24af197d10484926287c9446849983502a1cd1a2e0dba208d043140eb0dfb119f05ec46dd21b791a2e0d1e068b01b541aae1cf405f3a1370272c868449b416a4f0a424d940de08f70955069a4e41a1a480c5c0dbf18f526b9437801c080e8a9b1e0b52786e132c0997138f040042f62265c099876c61ffe0aff42c0215805c3c1c090d2417b10d4086a2468b834781b740dae41170b4f420d10200ab30400424d217b10cc2866242040102408d808da046d811b80edc07791420219480cf80cf6067b831e94ab206de50a1034781dcea16a46ab8305c183e2178108621bc00e700749066faa0fc4fc0a84410c2876c82f0817a5507c05da1df528392091043609cb05c1077ba2d3c39b0210d4ba905ec46dd21b791a2e0d1e06bb01b540d3c0d5705f3a305c0c5c28090773aa0200ed8a81713f0224d90cc48cb6108621bc00e0c073803a48337d414c0efa42e083bdd169e10df53f38bd6821b01249151e247745df032d8421886f003860a0054d348541048b8231c4bdc29ec28d43b9d5008843604db04e5824501261196c85e2126c8662438301ce00e9204aa498105e986ed8e878200a24d909140cb610bc085c44218892f4378023d808f807060386012a90828854105e3010b84bdc2f18177412aa44bc19d60bd8a7e10a190a064fc10c060a1d27d303b629f61155e100653ea0845c77bc569ce77414984eb28b4f077ba56b53df486884f7e278813c3a1494148e07724773a9f244e2a17b208028c1713b62345c1aec268610bc085c4093095e73ae50bfe4f5b076c53dd29ee10a989932124c8a9709290d3a434f234f91a2e0d1e034801b540dbc06c544e5093652e1866293d1a2d184eb28526052381db11dce85a5077ba9e0133bc9e200b522759429301494148e076c43b923b9d4f12278e133b83be91dee8ac612eb236790d1a0dbb208d0ddb071b052185ed223ec41d48499432d23ac821b278682a6016a53acc9de9148e0ee753c003bdd0ac2498e17b4a5e146f3285291bce065a38ef104642f6236ed0dbc868d068f036781aae06c4027329da4180e0c0605b30efa86dd267982552121820a417b1086c04e642680301c09a809a602c081dc90ee08ef7447d8194014dc25e14998051582f629aa41df4a6f4026489ae50de00ddf038101c980e78074513a1a51c54c988dcf452b034784d8e8dae021b09c385f3c17b14e3aa73205f3a1b551a2e0d3a052b01db1092884360ad683bdd17b4a5771391891d82c2c2f6917fc05fe4295029580ee4876c426a09c941deea723421b048c024a456b4246083de08029d3852bb815a40b088575082905ec538329ac01deea6c7421b016944e1c0be7436aa345c1b740c7b463d218a492a42ff821b88644032801dc909a80a1e52a904e682f621db14dee0494469d234f91a2e0690036a81ab017ce84e645ff0135021604372086c15ad12ea0ef7860b89b9d097c04c802aa841753d0c8706469d21bc01a2e210c46bb268685ed29abc4d7286f006ef81c080e4c073c03a2817f94d9ea6da10798ef782b4032784aee0528032f216151dce8652021b01370323a83924d84a6b0077ba9a2d1a2e06aa06dd09b14093288f7410505ec421b0169534641db14d7895ad024a234e91a2e9a2e1dee8c9e12bb8660849b219890e0c073803a48437d17ac85da05db25c192f0a6778a38a99311b9c8a560346835dd34d417b14c6804c9133529a6128e28dce46e7a29580d1a0d1e06bb836b817ce8c17049b29a20331417b14cf48436052b09a0d182e267d42d289a2d1a2e06aa06dd07274272c24d90cc48d7613430994908641948196c25511dcf05ec45f3a1b551a2e0d86133d83bdd3ba297860b4a83024cf083ee18be31ea0aa8846e126c9ce40e6c0975109328498437801c180e7010df45eb212c012ec12aa0ed8a64a421b056b41dee840145ed297484caa8554081521bc01bbe073c12bb816150b088ae702ba017f90ad41052126c866252ea21bc00e0c073803a48437d3bca2f5a1536262c28e305ec424a234e91a76869e469f2345c0d1a0d1e034801b540dcc0d9e036f01ab017ce94710272a183818ec9dfd18f50cb642190bfe026487744158e262a454d851c54b7c06e649139e8692fba10d84c480ef74ad6a295907dc2f694ba425fb130d21550428286f0039e017f94aee60424b7286ce46cf2367d1a2e068d068f035d81a760d5606dd81ac43d0ca0d502a5098083bbaa5d44378040a939dc86280278213e063b4269809c41cee028c085051dce86f04b6b0bda452b08451465291d60bd8a5de024a01db114ac25b946cf21a341aac0dbb0273213500c040772463da16941dee9ce412f081265093088f6438d040142200221820a417b11a768d3e434681a401b3c06ac09128b66829425b9837801cf00e8a95fe0e4c9cd8437801550815424d90cc48e76439e2376c0de00e6e038301d2421be8bd642ee02edc21c012aa134c06280c0914714373229581a2e06ce02d8a2d990baa064421dd073c03a2814a12bfc95dc2c2418a8279410050bd88bda46ef81c980e78074512bb895fd0b088585429501d594b381ddd426a02f9d182e05fe42b520fc82f62137009c40be7464b0a1f84db840a8330a426514ce054e453f019a9360c862a027c8c7682ee155f8200a71f410fe961208008d160205211d42bf6125a08841052134e04d40205226e85f3c2f694aee21404330216110b0a8c2e060b05fe8af48bda829e0136506b4100110de0876081505fe464d0cdf85ab93a8849b244310de00702024c29595121e0936512684aa82aca751cedbc24d9097404aa4f6b070488b806de9121a14e1105c20b8205416a507dc751c88b431e9249889ba09bc184608028bda420a210d1241c75c06ab41371072424d9128e2499454b01530153424b1129da16a524d414391ade86b8468b81a341a2c06d506ab24f7878301dc93cb09da8209d0401449b22f691ffe0ff707fd01d900f0207a607d381f841fce147143732373d1a2e0d1e0355035bc0d1c0dae126281ef949d68471023d012c012be095e127a8156549ee24ff1283012610e0087014703a8a801bb60dde06f388bd11bb4074c074708e54082885fe42128305c46c6a34c4a03250046fba376c1bb4070442b90644143f126a11ad0401473b239e91bb60de706fb81c001bcc8bf60800a4d80bd90401438f238fd0e408ddb037801bc81bb4070206fda2fd8200217b11ffe0499438021c091c0e8ddb03780379c1bb40704071d039d81bf40e3f0747093481fac9e670e7a02f9d09ca84e644dd1e6582bc8856124d409364331223593ade04b102280156545da868011528545847b029bc093287004380a1c091c0e8ddb06ef01bc01bce0715072d81cc81cec0e8f038c038fc1d1c228c0ab30b46124d24ae83270cdf9253812650e00870246ed81bc01bf489ea126c847a02580257c12bc08d646fba37ed1bb606f2073b01c8045e4156644428c06126c8662523a22a7812be0a76024ca1c011c0e8ddb06f383a3c1d340e8e066fa32bc197ea17842f31123860b0303833049200747c1611160e8c0e15b50b4f06ed9e7c82b88b7a824d24a0108b0251a0cc2866a492a1daa9129066182b405fe857385fe8200a2f690cc48fff11d083fdc1ff4076403c081e981f4e07e107f38281847a8240a119488bec489a8cd60657832fd197c860602ff286e8184e05594341091500828848941c506ee4378a84941bbc06f2073303978ab442f6945e8a40e065fa32f90c0c05fe449b22f690cc4a363465fa8db00cec064e030a0309c0c24243546ed837dc0e00049952171c628200a37681cb60732020a22d6809122dfa08028936424ca126112bc04890245010511bb486ee46efa1bc51bb60dde037801bc80e1a0712038f0389c1c760e6603880397809b0055945ad013d80a8a8b7a44e782cdc4ffc2f690cb205fe464d231a8200a24d9096004b2024ca1c010e0287024703a376c1bbc06f006f3837680e2a0e5b0399039d81d1e0e26038c038fc1d1c041442aca109417b4866247ff8122447b60cdf4677033bc4662227f0330217f90f7ca2a20607814941fac84f602d281ed118ac8ea617b48662434001a0842f08cbf46138b7f85ed2198908f40499438021c050e048e0746ed837780de00de7072d81cc81cec0e8f037a01c241c7e0e8e02aca114012cea3b346770337d0d00068210bc232fd184e0b7a42da0b5a85ed2198146c605fe460794f6851ba6b746e7483f8380472342f6429e828d4100118f6a0c6036f273d008148d1e0269127491c7a11e8093287024378038fc44e615660934866142e80174844fa3d9a193410a40cf30bda432d032fd0c281482126c86625180a8c8046dc8cd61188232b84374221d42aca23d80a840a87024ca1c010e02870246ed837780de00e1f038a81c381c4c0718073f8861109d00a0f02590177044f2669a4656a36b46910c9b45e9066251b2240bd0de00749066fa2ee8ac348d651b1443605ed410050cb20489110ea1051177415791bb50a47029287b88331223d8093287004380a376c1bbc0715074781c60141e0cdf432705148200217b109a809a7207704014331212610e00870246ed81bc01bb40dee071d03a3c1c7e0738020a2337d0ab28bba02f4a2bbc166e04354993026fc2a2c1964465a8cbe464d8b5a832c815e05bf42f690bfc8e76439e239e91bb606f006f381c000e0c0de642bf0bda42fa08c4045e88c9a05dd08bec214806794ab783a5d0e988ddb06ef01c100e02857e126c8662466b087790d000cff02aca38fd0e4286f006f381c080e740499425805e99114074cc0ab2a239445f041448ab08ce8200a3a1d1d1c8ddb06f3837681c0e40ce0802a2dd0cc50fff05a308b3045da05a51fad0bda433128b91187422d64340030b819be95620b09040145ed219890bfc8c3b116b21a0019be8e8f43a4a376c0de0070006ef90338200a8560197ea14a024c21d19082884340379039382c24100517b48fff02d283f59457a8e9743a62376c1bbc0dda03a201051454422ab0bfd040145ed28ac40bfc8c3a1155810511bb4a14a46ed830b80e481612187622a248c181d190b0a86f21c9d0575061d016111c9c86f20703103285ed285612b848c9a061d8660833123ffc0cf40542034001f2142b00a46084083f5939e804d90272a1aa91aae8d17068f01b540dcc06de21210bda4331289fd0c9c0c9f03280337d0bfc8b5a034101a00197e8c2716f505144a178a0f862b031ed44de2c7e168c89a217b48662431b013d513ce8cef3a3d05a9447320c718f70c7b458f2496c6ddc17b10cc286d5037301bb023cc2f9e11ac846a422e1336822a82eec4b3c2c5c63dc1811143e8db7434806ba83468dd6824d21985449e0c7a46dd2345c0d4006e603760251943b019aa18f4a1c9093a8dba9051866182b88584833121c111c1e8ddb06f3839b81d2c0bd645eba2f1c880419890e700749087005e98331287944416a1f846770cbe830f0cbf911b0662824ca54fc28a41c010e04905846ed81bc00d040e8f3b090936424ca12c017ae8e6e46ed81c110afc24d91c7e872143780379c0e04073a40a7093644af82598e8e42b68583c24d9442086f010c2212c0176c04994380a381d1bbc0de703a103a38f4ac1c081d0c0745024ca869465f424d9440486f00381012610974097602aca74f82f4c24d91c7e073802aca25e82f4c377c0e0404984ea9024383dc424d921d621e8437801c0840de0498425d015651c7c872146ef0379c0e6a073a02ef05e98331238fc0e9276e6126c8745474721bc01bce0e3f0703a054849b2843142f006f0024ca12c10c2429fc177e19fa0c94798a126c85e405a782f591cdc873846ed81bc01cac070202d0a12e424c431e90cfc94681b750401449b2243c091204aa438221c191bb606f003800377c2bce105208028936438f238f91c7e8ddb06ef01bc01bb4070403a101c080e8a0499424c232f942f404144243012a911ec08f70ca3049950cf849890cf10068ea9023d82554865449b43a3d0e928e9646ed81bc01bce070006ef8383d0afc8574817c1228093092ee147f0e8747472376c1bce0dda03820381d0afc29bcaa1c2ee8169e437e121c048842b3048a09310662471f81ce00e920559487605e98200210f00b02841c09cd08fa023e065185ed21c011c0e8ddb06f3839d81d1c842617b48dda46f32376c1bce0e87073d210982f62198517ce86d5436b2345c0d1a0dba06e3031e919ec19560932a15c0931090e42750401449b2122509e484e820a4381d42a68de7061d03a3865fc2f690e008e0746ed8379c1cec0e8e02ff230ec65fc2f691bb48de646ed8379c1d0e0e7a0af48cbf8653a12f85ab903183a288431187432fe0a7813fa0828890f023d04aa849b2198916ae13384f4a082953e300cdf448781788ef0417b10cc28be75094a1b5519ec76a60bd88be7432a249cc36b424d91bb48ddf46ed81bc00e000706024ca126111ee75861ffe076e077f083e43c0c2d3cf0a42d5c0de040aa08029cd80e7202c1d0930849944231d7188718bd685ed21cf00e8a05fe465fa181865f42f690ae205e10583a161117ac8c0e0737217f91bb639da15cc10520bc2837a086810520d1483ae0c604a620a440a5603b6256b424a429580a50076c4773a56b409b804e54afa849485c7a0d78328023ec197c849947472379c703c1471151c28da16fe849843992376c3804777c126c85e1097321224121e1d7f095505e1417f05240a310a8e05479e868293076c86e7866a8f2a0bd7868b83458e7a41b991b9e8d17068f036181b740dae10500c7a868b21a391a2e0d1e06dd0727863dc15802c0c16a43ca82f5a1a2c868e468b834781b740dcf41630d8643622345c1a3c06e6036f051c463d416a43ca8793e205493384378023dc1bbe07020ee69fe982d4a04c82ed15678815244b024c431780c60209b0cd505ec42c0a56502c042f9d0c5c19aa0bd886e646e7a345c1a3c0dba06d7111c8200a126112f68700445f109285ed219890c820c860b710be743170c7a82f6219850c600c5e0335241285f3c13705f3c24d940de04aa43822383d1bb60de7073703a5817aea07617ad145e1cdd1fee0cc504340b410bda50348662849b23a1d40ce445a08028ddf038101261093284862089064103210cbe849b21d151d1c86f006f381ce01c0e0bd644bb04988eae066a849b21c491c4c8ddb06ef01c100e020e3e0255274e824c440d424cc24d912bc04b2024ca2f5d21c61c0a405485561024229583ca429580f2c0f16478f01e28406e88a6046b237dd1bf68ddb037903a3c0e72066245c7853545ebc2e3d01ac2c3859fc24d9205486f006ef87b8d1bee8dfb46ed81bc80e0807393b6b0bda43312807840108641032101e590d1405ce0815232f90de01d16126c8bda45fb817f00f28868a02e7040a90de00ddf03810126109329d674f8c037dd1bf68ddb037901c100e721d3909550936433127e2c3f3a1fea478f23eed0d141faf0818a7a50267086f0047b81c080e8a1dcd024c211a9097204aa43822376c1cdc0bd745eb217680b6c0cdf467f8cbe83451fe88eb384988fd7840c50de00ddf038101c580e381fda078b21ec926708498447b87734eb3c10053f708a9e029c829b83d461ea9030e01694141c046a4e8e81e241e340f2703b603a7c0f22078e03ca822b8082885020857810c40864051e03c6214f0148e04d90e7a01395245273c23f5a88a60f8c02359267006fc43c823778176c760a172c05ce0f2109364fcf01e41172c1dcd09d40773c08d4855944bb812a90e089d1946ed878c495b41738f70424d917b48bef05fb01e890f14868a05cb840c5267086f0047b81c083b9a137e024c211a9097212aa08028b5b0f6a07df1081a078a43450173820629338437807c600dfc04804ea39abc8f9483c591e3c068a0fb32229811ac8df7437e237ed1bb60dde03790387c1d1e0e26073f81c800e7205594f81a2ee8afe41005126c9f5802aca1c790e408ddb0379037680e080dfb0255211a93a3a40320cc49f500f76811a911ac9ef9022a07bfc66fc1005126c8662431b033583e629da0025d025dc12f4046a46fba37ed1bb606f206ed037b81c3e0e4f072b01d000e7204e802f522edc19de0b0e0ea5810510b4291870c6b09364e87012a90e088ddb06fb9ee385c7832d85bf424d917b49f1645f7017e80d1405ce0818a4ea0267086f002aca1c08093084ba0f8c04df8255424d912bc78e6126c868a02e7040c5275013384378015651bbe0702024c2759d09740df746fda376c0de40704039c9d2a833127bc019be84e83a5309364331225dc0d0404aa4f178704849b23a3d1d2c8ddb06f381c781c1e055944bb84aa833127a1421de7a6e126c866246fba37ed1bb606f2038203a3c0e401db909550401423527474915424d9206293384ea381bc009549d0e038101c1109308ddb06fb9d67855382e3c20629e940ee881bc00dfc070203970399c3d7c1ec6078f02d68f5bc1005126c93384f54a257c081c07b0453704808200a10341e5e878a429c829b809004ce2080286624f5483c590a740539066fa43fc195e05e20235274740b7c843108290936499c2126112be1ea33acf135e0901066246fda43fd0de4067822d50ab6055b857e88bc0dba8ed0015652b3a8720445b81bc8f284194465f43a3d1d2c8ddb06f3837dc1cdc0e0f204f0d17068f01b540dbc0c7b463d2313ce61477ac3b643a3d0e928e9646ed81bc01bce0df706ef8383ceb7c39b85ebc2f1c0c68168614ec770a0bd886614f36819a90dcc8dcf468b834780dc80dae0ea6065c82f6219850c5c0cf605f3a78a432e473d009a8139a134e102a1ab609ce3b6305d60ceb0661435901b980cd48631053f09fb85eba2f590bb444360800849a42360236c28741ce53c9a86f2022e037ec235417840b8c2f5a1cdc873946ed81bc81bf6046a446b222ec99b424d9172e13384818a23dc0de00702024c224383c6e84aa4958100682580756c46b424d911ee04aa43822376c284e8e6e3b6912fb0cc30ddb039a039b899dc39d91bb639ee2a22198622e81b56126c8662466fa1508178e0d064eea23a6d1bb60dde06fb81bb80e0a7566080293384818a1bc0205e881602101324849b23a3d0e928e9646ed81bc01bce0df706ef8383c08d49d58201b049a4330a296c28341269096a47920bd88d3f48e121a480c1806e50cb90b1602c485b182f6219851a74869e469fa345c1a3c0692036a81b780dca1ddc0cb90dfb42f081bc80e722f5a0800849a423602368493c2f5917ae8bc630a305ec4330a1b540dcc772609548bd6485a0704850309c7867b03298239a31da0bd886614338819143a9831da0cc48e8f074d1d9c8e82a2f1893ec40a9241c76921bf690ff4379017688b54468c5f3c345c0d1a1dc1435c014c811cc1432177419e6093486a006bb073384a341c580e380a0e147d0532128d0cdf42a20559888b071e8e9d846988308bd682ed0bd78e9f0bd68ed684018330a1ac80dcc758218ac769e08d488d6445b92be83732493063d47588373431ed254813c21aae271e0802846a4e8e822dc20a42a18117405594e9e046a86830cdf83822383d1bb60de7073703a5826ca198a0cc29cf244e3a1aa91aac8d17034681ac80dcc06b00eaf819a90a6873120882087e08290749098110df84b30559838489678358240fc63dc10050cc485c80e828105108f404994e8e21c0120b08bba06ed81788aabc122020a4122420a41a3435c41005126c846a446b222dc11744cca093084994200a11a911ac843102100414868b8d6f848784aa8335218c4850c1a480dd24a620c5231ee1bf692c117af04aa4200a16a408d488d6422e0114020a410050930849942431015866fa17682f4c18305f3c747508a206fc484b04f5849b244310de00702024c225d809740bd642aca1ce91bce1c860e4086f21bf704ba0ab3097617ad0bda4583a309c2c2c19a90c6227ee126c8dda46efa376c0de00700073701c180932999417af093645ed219890c6c0cd60341017a9096405dc04f3a13d50c1418b208a2235a0932912c21bf0b77160f0662438221c151bb60dde038f039b81c76055945eb21a082a2c24d91bb48ddf46ed81bc01bee0706046b22298255424d90cc48ddf493ea1bc00bc4070603a48437d260412aa093484fc42a724af408b012100925108418ed0400421e1ad682820f2e8282075486ad81ac893bc14103b84647428c414103d74100110dc043a08150cb70b03022fce38456bcadec1c010e048e0746ed81bc01bce0e76074781ce01d1c57ba2b1e102a18ac13ca0e48872647272376c0de006f2073b03a3c0e7007462bdd0906053d0518830e0aff835021a891a2e0d1e0355036b82b7a139a0c5413c2249a345a18bc2f9e0802893646ed01c10082884aa420a9a798c8e872b51a2e06aa0272a31bc2b7a86d646d721a341a3c0d660357103e86ad81ac80d6806e204e70141413f48519462f818c432a414650ca88c5f063ba276c4fd4373ca38c183863d417b11a2c868e4348a345c1a3c06920355036e81b9e06d80273251c417ce860218f70d16434721a451a2e0d1e0349036e81b9e06d80a38911c82f621a652b1c8d170627917983100c7785ed2379933028de7061d830e81cf417fa093484e54c7f21aa9120c0d1733e309364e3081565252c071e43902376c0de4070406fd812a92b3a89364a862257846b41404344c9adc4293021d810f6086f0e27213280ea4076e079b23ce81e7c07a403d481eb00a081b221e5f040042f62707d132c09970266026680ea20edb079b83d181e9e0f5603cd214101e5c853c062b070cd1a2e0d5f0e17a37390d1a069806b3035dce18434bc0d640d760e10125a824d2198509e284f0444f014d00cd4863104fd235991ace868d068f01a840d786d86120c14620800849a4d740700037ca844604470223c094204a203b303abd2fc8050403aa214f009b204fc4359235991a2e068d062b01aa81abe0dce02792271d28e209a608e59216820021269081208da046d824fc09400f060773a14100ee0853c026c814611aec8d77462b0345c0d1a06aa06dd01b581b9c15bd0a38831d930a6271e08009bc903e483e380f840f870205214101a2c868e4348a3d6d1a2e0d1e03490357c1b740dcf036c051c42b7a0c56063b2609521088546027c82698278410010bd886614da022ad8156e055c03e601f781f8c05f007dba14100a7804d905cd03d7d3630961542ea8315837448d7646bba1af11a2e068d068f01af80d9206a106e70359c0b2091b80a38815390a6804ec251d1b6e0a3886d81371a86a04350a1a891a2e068d068f01b240d300d66035b016350a0a0c6f05a38146109fc890608b5066148dc06d210c621b7c468b834bc0d6406b406cb862792026850504830146508b48cf72f17049a435f01b240a9c85904533813b0128c89fa4483035990a30868d035a8505824d21b991b9e86e9468b834780d2406c9035b035180b208505044f0483c28c451c436a686a0468b81aa80d7c06c904e3a16350b208b47027702758bc04126923701b4843188488118ec8a6706dd225191a2e0906313d06614335214d00a9c86be468b81ad00dc45d2e0800840a468b21a310d1c8d1f4348a345c0d1a0d1e034801a480d5406c0036481b380dc0069806b3035dc0d5c0d6e036c06c7c36408b9a07eb81fa40a0807b1429e01364c07c6c64d8c412690cc28a5a02970127809b2496a0a0a6c2208028936420a237691bbe86f146ed81bc00de4070d071781c181c5c04aa450781410d12c58550baa6c02093486614335225190c54089e09e5049a42f6219850a7804d9028c22418123c04900c91a1888139c95bd0c07a271d0ba205d206630269813ae09d60326016c80aca1642080085ec42f901da40f0c0f964205214f009b2068c4cda21a346bbc100535781acd0d6a06b55358c1e560872102a35966b2608028936433121e250b9c199d0d1404148200a6b1874fc1005358c1db208029ac3478d21738333a1a7708291ac047c3a291cd5446af9148e6a960f189a78334b0401449b22f690cc4899b04cf81e290b9c1543025521c111c1e8ddb06f3838bc1cdc0e960513a2f590c9c4e52354a878e4d3c19a28200a24d934f604144cc9837691bbe86f1429e013641bb606f0037901c341c5e0e6e074381c180e920e2e02552283c350484d004e3a1aa91a2e06b406bb069410a0a043c028ca54f80ca466b2126c866245132289d0960064e088685ea820a814f0d3ac255884cc17382bce961e2c2b0504026c869411a2e0d36035501b380dc00b8f024d224d90cc2961542ea868dc095489560a6e82ed82a1c88ef060b869510c381a3a44e3a1744198c07ee47b3226980c98056016cf161e0af383c9c34983c5a08008d160c4f22138205410010bd886950355010f9109c04260d20856f417ce89a6138f06d64346835981aee0dc608098195051bc1870087205a52501070443832383d1bb606f006f381c001cdc0e87039e03a582bce15ee078fa1694ad74579d2c38585632f26886126c90df4a84012c0cd3468790a4c0a47334b0401449b2611c33c09a18079b19f9824d25cf833da19fb43b703cf80f4807a903d6014101e5e853c026c8649909a409c643552355d1a2e0d1e035001b98313c8d7e08dc051c4120c054e453389468200a24d908288ddf437801c180e9219f20955192a33690b8f33e106a0128d0662493ea528c86fc1005126c8662479d010511bbe86f0038301d2409548b8f093ea614086fc12690cc299930b89866952e7c053c026c813950d548d17069781ac80d680d760cda0673114b6052e024f1880849b263f9090219c443c521738093095432ccb0401449b210511bb48ddf4378a376c0de006f20386838bc1d0e07060717012a9141e66c20bd88661463f8190028cc14140a32865205c7824d921be8cbe42580327c0a0809af144d0401479b0667c3c6410051e7c078e420a21738126c8dda46efa376c0de0070003830437d093284b009550401449b230bc0c38153e0cc0810512a8604aa43822383d1bb60de7073703a1c1d2c0bd749aa0bd686ed2377d24fa8ddb037803a1c0e92135421bf0401424d224d9081a04150c8b238bd0e30871946ed837780de00704073b03a3c0e020e6f03a201c28095495e70af70255808fc194e074f81e440f2a078c478d01e380f12076c078fa291c0a7804d9030e063f90b4a12804855812104a341498308e193f0c4c064f432800f9603e2a1410266c096742ea82ed8326a1f1a2e7c64d22e26861c1def07e607dba1410266c096742ea82ed81f7485c131cf05ec4330a14f009b21929463f819001fb48519430e049346bb45af1324c861c1faf04004ba4856f4b5cc10010814868c434681a601acc496a1aec8d77468b81a340d5406d60ade84e585c7858550baa16740b58261f8c84c1001120e09060205242651a2c84c02bf3166b42930611c3130050431f90d1643472345c1a3c0d3a035111e78272a48a4c4f410010bd886614c73a17c817cc0c7f0320033380f0c0f96429e013640a328d7646bba345c0d1a0d3a034601a84b40c1001093498dc42040102408d808da078305c4d092892282b7b18bf03e481e681f1c0f8707ada31583134117d4c6723478151e06a2035217b282002126928de182508bea57ec28e2040a468f01a881afc11b802a72125514ce478a0800849a42f625cf80a7804d90c4da2ad80ab807de07e30101417bc05f007afa315831408d17035001ad01aec06e20373062790a0a05194a38824180ca897ab0a010946835505e28272c1ad01aec05050a3116bc461b01864beac12690cc2852c052d0296c0a5c0775079b81f300faa07d8024f01f090a0804d903d72315830ba95bd436b21a340d300d6606bb84969257a1462093486614c29214b014b40a5b029701d640eea0f3703e601f540fb007c2428201eb9148e04d9062b058782bce0f1a42e083e7930ba8c2f0adea60680dac8cbf4346819481aee146622fa84e5468f01aa90d620d67068b813c1248a86d504d310848c13184f82552178898146108308c8a470c2386120308a96620ed916620f2b17e42de116620f19173e029e01364c20c59883c743ffc3072861c061b018640b88973f468b86d0820023ffc09ca86aa4356235691a2e06900349034580d680d76036901b180814850502e2243100b4a425e091c5fe60cc28d1643472345c1a3c06be06dd01a881b9e11b80a3895da849b23a1d0e8c8ddb037901c101cec0e4e02552543915ce16120800840a468b21a310d1c8d1f468b81a341a3c0690035f035dc0d440dcf06b7046e028e2050502a72146114ce090621330400424d214982e5a8c36030c85f902faa840802048236811b60f0603c303b9d2b7a86d64346813640a780d770a310400424d22038101e088e044781d980ed20eaf4adea1b590d1a04d9029e0359827e410012f5807c907cb01e681f1c0f870adea14100daa86d646d721b611eb68d170346834780d240d47035501af81acc06a206e781a4423701471020521368138c97b202a7214d009d4125425cb049a42a3014f8128c88e7044f04ae8b9f010010bd88661426c814f02efe8ab6055b815700fbc07e60202814101ebe8c560bc52345c1a5e06b2035a035d81b2e06e20282814610a328906032a233dc0c621013422d22d1c2cd41aa80d7c06c904e3216410b1a84ee04eb02d1c0c7212050a9d0400424d217b10cc28fff0bad231fc0c800cce0332014651aec8d77435e235e91a2e068d068f01a401a74068c035081a981ace06d4034a010292370090702492239c128c8458025c213f910b685990bc105ec4330a5d242b7a908403110199413f48d6646b3a1a341a3c06b5035e0371c0a0a06540a330400436b236bd0db0868d034801a481aee0d6e034896b38aeb84008200212690bd8899604cb813301334040404e321aa91a2e053c069781ac81aec04fc4b8a125a8200212690bd896f00b8985c29132c09970266026681e8c079a4273214100d548f2e4ac2a345c0a78089e035001ac81aec04fc44a3225b828c41001093488da046d83b9d09b2053c0272a45d428c417b12dcc87de07e301f980be00f87428203d7d09b2053c062b013950d548d57468b834780d680d76037101b980dbc0505028ca51c425e819520800849a44470223c1d5e84d9029e01395202891c60d5505ec4330a14102db68c7f032003e5909b2053c0272a45d428cc5b602dae96bc0f9316bc1f1d049a4330a5af01eb6917d4a37831581a3c14710351035f81b1e06de06eb831d9237006310319019a90b0c0534033aa153916bc053e0945a22784a34100109b2053c0272a1aa91a2e0d16035a035d808148505048385188330a58780f4207d0077d01fc80fdc0fba03b001fc00f8c95e70523814100f2087b2426c814f018ac168d4b49851bc22fa9471068f01a881afc06de08dc15da87ff818702b7a86d5468b81b405c3410012d0095bd436aa36b90db08d17068f01a481a7406a20348846e0b3b410012bf6117d4272a34780d5486a2068b846e01a2c04954483840a849b223fc0ca00bb6028aa12a9135c0706437810dc8b32058782bce079045db01768a13c4458380459851e34961e2bcf04004b0f0579c1e4e078e03ca83a7c0f12076c03c625901148e06190adea1b591b5e86d8426c814f00d1a06900349035981aee0dc606b701a440a0a040a428ca14610ca88429202706614b0f0579c1e4e079103c701e541d3e076c03c621410148e0f16426c851bc22fa8c560272a51c41a3c06aa46ab21b781a2e068d063b21b540db406310842219a9134c064805638604849b219890e00905846ed81c101d1e14a3095509b709cb0936486fa2f5d0de00e6e4737a1c581bb60dde050781c100e12132e0255211f84b3c24d92bb804aa43822383d1bb60de7073703a1c1d2c57da171e2f5e1a7491772b9f0d17047392ca842d040a85c795f48a0186ac833122f590bc40cdf4327032d865f42f6917340bd745eb24d5118740c3b0bfd05ce023e04998200a2f690cc4899b02670267c144e8a3e4327151885c7958886ed870882a7231d90a6846921a2c12e4081506a043512345c1a3c06aa034715c9869d234f91a2e0690068b01ab009ca840042f6226d8212a0be7496b040a832d05fe85f3a4210137613fa0c502f9e0bd886192ac3040042f6221bc10ec040a494021a450c320c36034901b605f3c40e4ac941a4836c456b110f61db20c3856aa10f63c6a10f60791074f93608330a1b551b5c8d17068f036e81b9e1048095490bd8269040a82aca1c790e408ddb037904cd81bf6235a18f4860d213f060103068be782f6218680c302f9e115e251a0d32869a468b81a480dcc0dbf2ac105a92ac70d170d4107382acf040042f6226580998078947972149818ac09c74278a35590d1a1ac21bb60e6e2acf0bda4331219600cb40cdf42ff21d250de01cf20cc48dda46efa376c0de00e9703a4928c85ad0b7a82f085e982f08b7a838e032d851f453b0aab44ab8392430d85f3c51c463dc198921be8bd74378039b921b88ddb032703a3c66fc10050cc494d40a6e854202a1c865a0a9a0437d17ae86f007372377c21b88ddb020a219381d1e153c19bf078a447b012652a1890930e0305ce05cd0f1f823f0114012ce870946ef039bc178e17aa1bb61c8a126c866242ee012c817740bb6025802e3c2a5086f003a48546466fc100517b48ddf037a81c701c8e0745086e21051197e8614061d028f915ae051008490738256f065819bf06614979a31d9136c0dba468b81ac80dcc10130cd50bda4a8405fe8200a2f691336099f144d040145ed2327c29ea8ddb06ed04cd80828847e04d7014550e30871a46ef01bc80e8806f6033023038212424d917b48e2f073703a1c17ae866042580303c28ac1005126c8bda44cd81338133e0cb6051f238d90e388ddb0378038bc21be84b0144d0662473b21cf11bb606f0073701d2421be94a317ad040145ed219891ffe055a055d02aec0abc0bfb075d01de40f3c0f9a03e703efc0fc487e403f283f3c0fd0040e05f7017e827260f1e4345051910a02050403d821498293407dc45cd02c1d0e48872543932376c1bbc06f0038203a3c0df40dfa039c0437d17ac94a245dd110d849b21989095484bc02f28233d19be8bb708ad093642bc821ec0c38146f0a38852110b8005c109bf03eed0ca010d6465b02ed8197c84aa4743a245c178c0ddb03990b7f8200224d928ce0fbb432802e5821ac937e05db012a9096805a5062b04b2d24c290af08c9a10b00ac4102a0cc28684210b06e646e7a345c1a3c06aa08bea13482734345c3764169418ac056024c313ad03ee228182896061c0293145b86ed8395859fc4ab866fc1985284a8684034282a6c0cd486e646e7a1ba51a2e0d1e0349034e80d1c0d4608d4144382e00170420628fbb437801940196c0745197d0400424d21259092a847105c7840c5275006f0038c81d14285a8a9e0a17a19380ca012b647dda255808ea478e197c8a3a0a2905594537814e021fe046a445d824d9222a198a277013c94457050710a80141d098022e3c9d442e3c9cfc24d90cc49401025521c110e0a8e0f46ed837781bce071e07370395c0e820e960a04214e019be8bc705c78bd6831b015650a84063502f08b3e83480d3e85339220824d2198512ac0a6f09f182359114c07b0462b0169418f690ab0857836e90dbc8dbe48dc0251923500d17068f01a400a7c06e606ab835fc0a9c8534033524a208e5c19891bee86fc46fda376c1bbc06f2074781d300e40073902aca150819be8bba032702f5d0cf285c005cb018981f7685a502b0042bc23504986126c86360235237dd1bf68ddb037901c101cac07400390012a914de055942a0015080c6a1682126c8541045d811a91bee8ddb070b039581d1e134444bb0b3f85cd13ab845385948818a2c1d0de01c9a0e3c87204390a376c0de40de70382037ec0e74409e0cc487044707a376c1bce071e073703a580ab28bd6429c0178866fc4d89155e1372049b2173826fc1369431b01c010e048e064703a41611bb606f003790379c1d1e10df473f03a389b9c18d80e088e0f46ed8379c1cdc0e7b074383a5817ac8bd7430f1354849b22e6c160e872447272376c0de40704070301265093088f626030c5618f7113417ad0c56036f0c7b899d012289a7c10e408784a0226b20559495b228ec0c9c32fa0cc4853802890337d0cb032fa0cc48660465fa33b819fe337e268a8ddb03800172024c4345c1a3c06e6036f019a90c5431ee265024da0cc4846a44bda37ed0bca06f2066fa1c800a7015660bbc17aa11ec05c8024ca44b0818c1005126c8dda03820105108a012aa1bb48ddb1c5f0401437701c600828842102100a26838204080906c138015de10d608028936446b237dd0df88dfb46ed837780de40dda0382038581d1e0709039001ce4082890060987012a90a82090e240f09364331211e8260c896605dd015650a84337e0cc4896742f5229d8886c2ee866fc2438255424d9117405400255229bc2acc18110db286da468b81a340dcc0dbb234b063118ed12a30bd904c20a9d049a4260825fc4a341c011bb638da126c8dda46efa376c0de00df7201f1058093112dc0801040042f6219850d6406d505f3a42100c44122113f705ec4330a30fc0c4031da16be159609aa139a1a3c355e126c8ddf493ea1bc00bc80706086fa2ed82554136428c4447c63dc34e824b417280ad22c1e0802883f020a237691bb60def088906f20e730724160f05dc22dd045208290400442b810a480a417602c842f59178c12aa178e2f5a126c866242a08150809548cdf4707a379c74b4376c747c19851ab606e604e7218a833541b791a3c45f613cc8c76481f86b0892a02f9d18ec924c0dab049a435001ac80daa09464842014f88edc18a4335448c024b438bd0e308ddb06ef01c101d1e0e3e082e920b88d209fa862b0c76833c8cdf86cb059084a3214f82a7413a8273419850ce80a6602d804798906054e82b301764938c1001215e102a169e3ede1bb48ddf46ed81bc01cdc074920a509ce2029089f0b2111dc0cd50d5709cd068d1b8d0ae6160f05ba4916a397d207841761ffe0fe745ab87e987ff816a40b503f5a1ffe0ebe45ab8764868b922682d28313c0b02911e18f705a502c0a40d91b0e868d0d9504fc44fd218c822d434d80dc811cf19750661431884211216c19aa0d6406d5084209fb868b923e868b8dba837221b951a2e06920350034fc91fc12690cc28a5a029709fa88da847082370125a0d541396080290df43780377c08288452046b237dd1bf68ddb037903a3c0e7243761a7c8690035604e6886fa16e90de01cc608b810521a2e1aaa0daa8d171a7506aa09cd0c0609cd0400442b0216827e410a84fd429f80c620c7646dd236f91a2e06900350035fc2370153a0cc286a906e7019a90a680a6609ad04ac128d0906128d06f01bbf120a126d09f609cb10060ab30704070b012a90bc808bb12f70a8f04bf046e10d42868d034c0359808b4405212dc116a0cc28d1643472345c1a3c06e408f0a373c8d64345c68b417b123d2860c032e21b910dca8d17034901a801a7e479e236a11c208dc049583352329833f425bc2a7410290904251a0bd88dba0372031d90c1819721a2e1b9a12dc27ee0cc28d1643472345c1a3c0dba03720373c18ec865c467b066a86470323c23cc18005f3c229c255429f80c620c7644fda36e91a2e1aca0c6405a418f509da139d0661469d21a791a7e8d17068f01a480dcc06de037291ad824d2130012fc251a0cc286a046a32345c0d240dba037201ba418ec865c465d232980ce219aa08008438043b840a863b218c433541914335412690bd88d3a037201255197484c006470251917ce86a2468f0dae85ed242c918cc45da0934907604a321300092a8d3a434f2345c1a3c06d5037301b7885042f6915de0435430b05a285ed21824182c19e60c6805a242de0d06820021a381aae1095081506d517cf0be7468b86d586170d0688b986aa868b86e4868b8d768331218d8859c34781aae13961bf690ff437902edc0e722f5e0802915542ee0437d17ae86f00737a1ce51bbe070206ef01bc80e120dfb04b3a11e80828887e0467a10c424c41005126c914b443f0110408288ddf489581bc00e0c12aa126c913e082c02f5909308e6e439ca376c0de4070406fd812a90972233e126c86624899012a90e088e0f46ed8379c1cdc0e9605eba2edc886c24d9097809760467a12611bf486f00e05066246ed2377d1bb606f0073701d2421c4437e17b48c2603090d06842f046a82c021b791a3c1b12208c2f9e09cc8c7b46aba347836f439b9207812aa095487044707a376c1bce0e6e074b02f59178e337e126c86624383038fc0e700749086fa12a917ac897a02f2815650cf0337e126c866246fba37ed1bb606f2038203a3c0e7204aa466fa17945eb4160109ca86c643490d5a85438cdf886e21bc086fc1a0866fc24d90cc485e504bd0337d0ab28e8f46ed871e8378073885eb22edc0bca337e0e70074908030bd785ed21cf00e8a05fe465f230983304100517b48bd74737239bd0e708ddb06ef01bc01cec073003a281981197c8c2602ff22ae8157c2dbe0800885a0216051885bd239b91bb61cca0ac22c7a0cc2904808428c7b884a072a83732345c0d5413921b5c8d1e1b9f0ddb1cdd067618b50bc7063305a28328077282f6219851a2c90a7210305ec4330a1a8120ec8d17061f8188080f42f690c0a06080cc10a7e13f51048212105ec45f3a15c1208a1b5a121e054412f704004802849a82b00aff86ef0e26826d04e586ef0e6f86ef071886ed8376820a417b10cc2908a431004211209419aa0bd88661463ba31e9187e06850cd505ec4330a1880833417b10cc28d16434721a451a2e0d1e0349036e81b9e06d820d705ec4330a1a810d448d46468b834780d240dba06d701ba42090066a43428412818f48c5f17cf049a47ff83e9c1fce251a0bc812aa0bc22f5a0bc805dc095509364262026382554126920a019860e00870246ed81bc01d1e073808030bd6864f05fe86670333c4a3412690cc2893f0250066a83428313863dc1a100c6231ea189e31ee0d1a1b0a11f410520bb20b4e17af05b1420c889f83468dbb84e709fa822c840a86ed870485f3a10290db086920d2305610627858d82580bd786278c77820a2122424c41d24200c40aa08028ddf038101051091012621bf40706039c0235908d4893645eb22f5d097804b20955054109550ddb1bb50dba18ef0a660523054e8200a377c0e040498424ca122008f810520a0413f214fc063109fd062a029a09e68383011a9117612aa116c10520c50279a173e0fa603fb01fe42002198a081489464347234783514343c0d12337e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17439 21534 == neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17439 21534 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124)) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 47, 65, 77, 86, 113, 145, 168, 193, 207, 215, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 23 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b23 b32 b38 b43 b56 b72 b84 b96 b103 b107 b124
