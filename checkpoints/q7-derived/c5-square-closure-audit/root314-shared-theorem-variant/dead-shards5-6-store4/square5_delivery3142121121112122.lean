import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 92919001325703) (leaf 92919001325701)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 48932092846103) (leaf 48932092846101))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 125736550106432867944038544)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005338427527)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565)))) (.fork (.fork (leaf 57728185999399) (leaf 57728185999397)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 132504104607919) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 31339772698647) (.fork (leaf 65424633258007) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530505150469) (leaf 125908377182341))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 127008023109831)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 48933166948361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609573945543)))) (.fork (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))) (.fork (leaf 131405666967695) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 132506252353743))) (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250453817950360633488) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164807)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212113) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890896033) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500738633)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 68727329300533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 113039213253971786519593046) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440164409) (leaf 66528305946681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825007)))) (.fork (.fork (leaf 70927023824991) (.fork (leaf 69827243729007) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 116061638510497148659695712))))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4325697) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4325727) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4227457) (leaf 4325761))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424097)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4473317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4506095) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7185aa8b5c616ca35718b3c895c6682239718be88a5c6102231718ed8885c617623e7185648b9c63b423671841e899c66cc23a71859a8a9c6102232718ea9889c63bfa3c71865c8b1c6117a34718bde891c6176e38718ff08a1c6114a30718adc881c62b6a3fb18fba8bec63ea237b1852189ec6191a3bb18f068aec6139a33b18f0888ec611663db186598b6c617a635b18fe9896c62f1639b185258a6c6126a1eb498d8c21c4436309f11f58c59e46d612eb18f2a87db26d6308711358c328c75630b351558c2044656329d11158c23ec79630cfb1658c5bec69631efb1258c5eac7163086b1458c59ac6163096b1058c2bac7e630cbb1798c5aec6e6315bb1398c21ec7663097b1598c23ac66631f1b1198c256c7a631edb1698c22ec6a630a7b1298c241c726315871498c7a1c6263173b1098c34d47c630b551718c24b46c6328311318cc284746309951518c7624646316891118c254c78631d651618c2f8468630af51218c20f4706316d517504a0c610e230318651880c6166a3fd185c48bf46194a37d18f4489f462d4a3bd18bde8af463bfa33d1841e88f462afa3dd186298b746148635d18b6a897462e1a39d18ffa85a3253a3092d0bd64c746194621d18ef18fb463c8e2ed185a38db462f5626d184b58eb4611f62ad1858d8cb462f5a22d18fd68f34669a22cd18be6823da69a308711268c34b41a1138d186518a34676a230d18ef1883463c8e3f518bd58bd46173627509ba8c5d24620127518b3c87a6276a3379115a8c2c2466a32e5111a8c5bec7aa31efb16a8c59ac6aa3096b12a8c7a1c72a3173b14a8c59e462a30ca310a8c2ff47ca321e111084b94610e236518651899462f5a3a518fd68a946185a32518aa9889463ca63c5184c48b14617123451982889146132a385185fe8a14672c20b3a9828c26e440a308791fc8c29e45f23289105db4de4610e2279196c88ee462f5a2b918f968ce464d22239186848f64614f224e096c8c21c46b2308fb12c8c5eac7323161b14c8c342463230b6510c8c59e460213e9184598ba462c72369185e98202a4d2308711d48c328c55230b351948c7cb445231e531e48c34245923161b1a48c5eac49231e071c48c321c642128918fd88c246194620918f298fc46165a2f118bbb8dc4613ea271190888ec463b622b118bd88cc4611a223118ed08f4463c222d1184598d44617a6251185398e44616e629118f788c4463d922d209088c2cd47c231feb1708c206c6c23086b1308c29ac742309071508c5a1c642317bd04fe4884612a609949e08c5eac58230c8705fe4d04610e2241184f88e046474228119d3085eb260230ca31008c20447fc308fb17f0c5bec6fc317ab13f0c59ac77c30aeb15f0c326c67c31e4711f0c7a1c7bc31de316f0c2ff46bc31f2d12f0c75f473c3157d14f0c7f8463c317d105644878610e23ee1859a8bb86171236e18b5289b863f5a3ae1867d8ab862df632e1843588b862cd63ce184838b3863d0e34e18bde85ff249c30ca31c70c586c51c30b1b1870c5eac41c3096b1fb0c23ec5ec30c871bb0c2d1c4ec317ad1db0cd60417f92b61853c8868266c30ca311b0c324c7ac3089316b0c7eb46ac322010bfe4958619261fac9cb0c59ac3d0d29618fe982c2a62c30bd310b0c57cc7cc3080b1730c2e64107136618ebe899862afa1fe09d30c328c54c30b351930c204444c308fb1e30c33ec58c316fb1a30c7bec48c317ab1c30c21ac50c3166b1830c25ac40c31e471fd0c23ac5f43095b1bd0c241c4f431e871dd0c5cec57431de319d0c5b84614123a184388f68619462da18f968d686199225a18ef18e686132a29a18f238c6862f561e3a90d0c76f43db13ea184a18214a5d430ca31b50c2cd44d4308111d50c5fe4554317891950c290c45431ee11e50c5c3459430a791a50c7fd4494309951c50c594c2d1928a1861982aca61430ca31050c2cd47e4309951790c5b646e4309531390c5ef43bf93b218b358306a56430afb0bd64cc861a1223218fe68f486125a1de29690c21942c91352186848948614d6091a9c90c84843e3129218ef18c4862aa609949090cdf0410d93e218542875e25c431f6d1b10c26a4130126218ec98308a744308590b6c4a88619463221869d888862a8e3c2184ca8b08619261de29a10c31b4484308fb1c10c5bec504317ab1810c59ac404309fb1fe0c7a1c5f8327c10f0e4df063d521f6c93e0c31b477830ca315e0c2cf46783173d0efe48f06190e3dc18bd58586a5b83161b1ae0c5eac11f525c184388e706194629c18be28c7063f8a099490e0c5f3c7d830b7d0fef4bb06156636c186198762a4d8308711d60c328c5583091b1960c34ec458315471e60c342459831de31a60c5a9449831d6504ca4e306180228c186358b502618308011060c5ffc7e83080f17a0c257c1301374195a089d0640823b418535831aa56830c0119a0c59e4468320411ea0c29ac5a83081b1aa0c7e6c4a8331411ca0c598452831e610fa04c506180221418bd88f90617622e4190808d9062b32264184108e9063d421f409520c2004648309d71120c28dc13013c4184518b10613ea3441855a891062d6a3841843a8a1061426304185168258a408308711fc0c328c5f03091b1bc0c2bec4f0316871dc0c551c57030d0919c0c5eb447031fad1ec0c2ff45b031fcd1ac0c794c3bc5258184388e60659020ca294c0c29cc63030bd310c0c22cc7d0315f50f084ba0610e23681863689a0619463a818f628aa063bde3281860f88a06163e3c818f0e8b20613f634819040877ea490308711c40c328c51030bab1840c31ac410317ab1f80c29ac5e0308fb1b80c246c4e0315471d80c5eb456031fad1980c2cb44603172d1e80c778c5a031fcd06844d406100225018fff8e40613ee29018fcf8260262030989068448406198a1d989f00c7ec45c0317ff1b00c787c4c0315bf0f784e8062ba62a0185fe8c8063f5a22018f438f0062cd616fa9600c200468031fb11200c774c70030a731400c260460031f6f1000c567c3de1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de31e5cc2cb42f592cb98bd68d2e66b821e46925cc30cc3ce538b984de8778a51731fb1185ccb4e441733f591f9cc2c445e7309c91b9cc7bc44e730a731d9cc25cc56730bd3199cc58cc46730c4b1e9cc212c6cb12d3984598d4e61966253985e98e4e63fa629398bc58c4e614963658909cc21947c733e911fac4b8e63de6363993ac898e618663a3985598fd6254731fcd0fd64c8e63c36223984a38f4027873086b067d4b0e610e23439859a890e61a1238398b0d8a0e62f56303985bd880e611f63fd9841687eb25fb30afb1becc34244fb317cd0fd64ef6611f61fac95ecc787467b31e7d04fe48f6610e23dd986518b7662f9a35d985e6897661a1239d98ef18a766163631d984b582d1a43b308711f6cc328c5db309891b6cc34244db3161b1d6cc2c6c55b317ab196cc25ac45b309eb1e6cc2d1c59b31f511a6cc2f343bc524d984a88343271b3175304b14a3662aa21f40986cc23ec473120d9848d834227eb31ec906884bd6617a61e2a9bacc2f4c2e1527598b798ed666cd2229895acc2cb466b3157d11accd6643ee93d5984388b566194635598643895663d0e39598bd58a5662cd631598b0d885663c8e3e598b7d8ec025cb31fcd0ef14d966126a0ab4932cc328c74b308fb152cc5bec64b317ab112cc59ac78b31e47162cc7a1c68b31de3122cc26f42ff93859859a8a1662e5a30598ef0881662f5a3f99847d8be662f5637998b5d89e662b763b99869a82bd257330a6b19ccc2bec47331e2d0bd64f6663e822d998b28834226b330ca312ccc56ec73331dbb14ccc5eac6333086b10ccc23ec7d330c87174cc251c6d331fad134cc5eb475331dfd154cc2cb465331f130ef148a663f623c998f788b26613923d189a4ccb9a4116524998ee98260271330a6b0b434a26614e6309985e98826611661e109f8cc2ad45e330cb31b8cc7f4c1495271996008ec6617a62b1984598344266330bd3118cc22cc16213d198f798b46618662b689a8cc5ad44a330ab51c8cc284c3d7929198fff8c4662cfe2119841487cda7c33086d170cc7db46c330935130cc327474331e9d0b5a4a8663f623219845188866138a3c198ae282852583309951a0cc761448331e3b1c0cc5eac3bb5281984358256a60331fb1100cc21b47fd308a317f4c7d346fd30ccd13f4c2afc77d31f6d15f4c327467d31e9d065a48fa610023de984368b7a6114635e984d4897a6158239e98fb68a7a62c7a31e9849e85ad243d331a104fd4fba6190e2ee98bd5827ea6dd308791374c29e42e1d3ae986518aba6166a32e9866988ba62da63ce98ef18b3a63c8e34e98bd5893a63cb638e98f038a3a6177a1dd89874c328c41d31dfb1fb4c96045ed30a6b1bb4c334c4ed316d31db4c551c3bc52b69855982c4266d31f6d11b4c795414693d6984388b5a6123635699334834224ad317ff1cb4c592c52d317cb18b4c29f42ce9216985e98f9a62c9608749734c7bc46cd30bd30539499a610e23a69869d8a9a615f6326984ca889a617121fac9e34ca88458d31e5305fe4d1a6194624698f898e1a6671228699cb085ff260d31f590fcc481a618023fa986368bea62ffe37a98fff89ea62e823ba985948aea62e5233a98f9488ea611523da98be38b6a6104e35a98bf3896a6102e39a98f3b8a6a612ee31a98ebb886a62dee3ea98f7b8baa62bee36a98bfb89aa63fee3aa986078aaa6121e32a98bc088aa614823ca98f768b2a617da34a992e4892a6745228a89c54c29ac15f528a98b3c8c2a64c5220a986518fca66f922f298bd58dca63c8e3d209394c20047653086d1594c3444665308b31194c2acc7a530bd31694c30cc6a531dd31294c332c72531ef31494c7c64625317191094c7da45c413e2984d487db25c531d7d065c4d8a63de639209314cef242f593a2986518a8a62ac632298b3c888a677922c289e14ca2843f652c298fd68d0a63f9a242984388e0a6779228298bd68c0a66892202986848ff262c362fc98bd58df262ad627c985cd8b72277930afb15e4c29ac67930b6b11e4c7e6c5b913dc98fe987fca5b9308111ae4c25842d3125c986518e726166a29c984088c7262bea21c996f88fb262ac62ec99fa48db26134a26c98fe68eb263f5a2ac9867d8cb2610d622c984758f3263e362cc984ad8d32656c224c98f708e3262f1228c984a8823da61930bd31064c342c2bf13f4984388bd26194637499f2489d262cf23b499ca48ad262f5a33498fd688d2668923d498f898b5261a12354991e085ff24a9317ab06434e52615f6294985358c5263f36275090a4c2b743ed93e4984388b9265d1236499124899262f563a498b0d8a9261a1232498b3c8d122449308fb1e24c7eb458930bcd047b4d12610e2244984648e1262e5a284986648c1266b12204999c48fe262cd62f898fad8de26110e27898f438ee2611722b89847e877f267130ca311c4c2cec7b1316fb16c4c958413293589865189626112639898f898a626132a31898fd6886262e763e8984b587bea5d1308711b44c2cd44d1317ad1d44c23ec55130cfb1944c2bec451316fb1e44c7bec591317ab1a44c21ac49130a6b1c44c59ac5113096b1844c586c41130c9b1f84c776c5e130cbb1b84c5aec4e1315bb1d84c21ec5613097b1984c2e1c46131f471e84c206c5a131e871a84c5cec4a130d091c84c34d4521316791884cc024421316151f04c2d245c131f491b04c79944c131db11d04c20f454131dc31904cf024441316d50ec64f02615ea2c09867e8d026131a24098ffa8e026181a2809850682a4a60130ca31004c26547fe3089317f8c77f46fe317d113f8c5a1477e30ac915f8c20f467e31dc311f8c76347be317750b6a4b7c610e235f1859a897c671a239f198e88a7c6636231f18496887c62f5a3ef1847d8bbc619f636f1857d89bc62df63af18bd58abc610d632f1853588bc62cd63cf185758b3c62c3634f1864d893c63ab638f18b5d8a3c62b7630f18663883c62bd63f71845d8bdc614f63771848389dc62b0e3b71840d8adc63d0e3371868488dc61a6a) (ReplayFast.packedGroup 6 0x170e92eac7ec473ab22d514eac2f4c63ab08b310eac312c7dab0b11176ac7b246dab1ef1136ac25cc75ab1633156ac212c65ab093517aa48b563f623cd585398b3562f1634d58f7889356126a38d58f648a356162230d58659883563fa63f5585258bd563d6a375584e689d5677ca1fac9daac21b456ab09c919aac2c4446ab08b31eaac32cc5aab0bd31aaac7f4c4aab178b1caac332c52ab0a4b18aac24d442ab2eb10b5a4f9564bca17fc972ac21b46cab0cdd0fb6499562cf239949d2ac285454ab3015192ac319444ab20450f5a4f1563f622c5584368d156513224558f788e1563d9228559fac8c15610ca205584598fe5619662f958b598de5617a627958fe98ee562c662b9586658ce563e56239585a58f6562d162d9598f28d656142a259593c28c852732b1fb114cacba54632b1ec910cac27247d2b28990f784ba5610da3695984a89a5616223a9584598aa562d66329585e988a562c663c9586658b2563e5634958b458925663ca3895980a8a2565d6228b8984ac7ec4412b0d111f8ac22cc5e2b0cb31b8ac5acc4e2b0bd31d8ac7f4c562b1633198ac29cc462b15f31e8ac202c5a2b1f2b1a8ac2d2c4a2b168b1c8ac7bc4522b31e5188ac2194422b0a151f0acc8545c2b08bd1b0ac77f44c2b1fbd1d0ac28e4542b0a5905cc4c856114622158fff8f05667622c158f0987732682b1dbd0ef149056537238c09c0ac21c4502b17d106844c0563f62201584518ff962b9a2fe584448df9612c627e586328285277cb08fb15f2c5eac67cb1e471ef248f9618420b549ef2c328c5bcb16791af2ccbe44bcb0c6d1cf2c5f7453cb15dd0f0e4c796560a08a290f2c564419113ee58fe9824aa5dcb0c6d1b72c21e44dcb0b7d1d72c77f455cb0bfd1972c9de445cb159d1e72c29743c392ce59c328d3963e4624e584238e396188e28e584358c39614d620e5857d8fd962f5a2f6585968dd962e5a276584388ed9664720ca295b2cdd6417653365849e824d246cb1fd30bd94f5962f563df896b2c7eb46acb17ad12b2c2cb44789396584388a59618da316586518859671f23e658f0e8b9963bc63665932c89996168e3a658fd68a99612d6326585e4889963f923c65858d8342258cb3dc906594d19618662f789232ca5842f65386586518a196654a30659392881967d4a3fa59ed28be9640d237a58fd689e963e2a3ba5847d8ae962ffa33a58bd588e961a262cf89ed2c21c45b4b0ca31ad2c2a544b4b0bc91cd2c7f24534b17fd18d2c3424434b0d131cec4fa9610e22ea599928da9615f626a585358ea96188e2aa5856287c8a654b157d1152c2cb4794b0bfd1652c76b4694b1f151252c29e4714b0cfb1452c2bec614b086b1052c29ac7e4b09071792c311c6e4b24c50f9149c9610e23b2591128ac96524a33258fd688c96112a3d2585e48b4963f9235258f91894961a1239259ee087e1a524b0ca31892c23ec424b0afb1f12c5eac5c4b0a6b1b12c791c4c4b0c471d12c778c544b1f231912c7c5471f1222586368f09619462c259be28d096152a24258fd68e09611f628258bd58c0963c8e20258ef18ff161a262fc58f418af626f8b0c6d13e2c2ff4778b17fd15e2ce3e4678b1d9d12fc48f16179a3dc586518b71647b235c58ef189716179239c58b968b2e2538b086b04234c71610d60a7a90e2c7bcc7d8b0c331762c2acc142136c5863689b163c8e3ac58aa38ab162f5632c5853588b163f0e3cc58efd8b3163e4634c585c187872498b0c6d1c62c328c518b0b351862c558c418b157d1fa2c27f45e8b1d9d0bde4dd162b061de293a2c7994768b0bd105644ad1610da33458f7288d161a3237849ea2c5ffc5a8b15d31aa2c274c2bfd2545862387c8a728b0b1114a2c22cc628b0cb310a2c2f4c7c8b1fd31722c202c6c8b0ccb1322c7fcc748b38451522c21b4648b08a31122c58f4788b1e3d1622c34f4688b0a391222c7d942ab1384590a4821b2508b1f1d0fb64c1163ab220458b5e8258a7f0b0abd0eac4be162e3a16b49bc2c75644f0b0abd0fb64ee1610da2b8584518ce1614722385843e8f6163eda2d8584b18d6162e3a2585868e8e616136a29858ff18c6163c260a1490c2c328c7d0b0b351742c7c4c2f793685843889a16166a3a8584088aa163b1216e09942c2044450b16eb1e42c2d6c54092c858fd88d2161166248586598e21617a628858fe98c21614e620858af98fc163fe62f058f788dc162f322705869285562760b17ab0ead4ac1616a638d89982c21c4460b08951e82c2f245a0b1fc91a82c9d444a0b0d091c82cf7041735290584598c41617a621058af98f81610162e0585cc828e26c0b08111302c2454740b0bc91502c5f84117132059402821c2440b0c6d1e02c328c580b1f7d1a02c5df443f124058ede8e0162b7a25f89402c77ec600b30e91002c29ac7ff30bc917fcc7f2441b137f9843889fe6190e3bf99eac8afe62f5633f985e488fe63f923df98b0d834225bf30abd0b5a4d7e6139a1eb492fcc31b473f30ca314fcc55f463f31e7d10fcc778c7df31e1d177cc551c6df30a6b0efd49be63bc63af984168abe6165a1dac997cc2ff445f338f91e7cc55f43bc52cf98f238778a69f316690eec493e678520b109c7cc31b451f30bfd187cc5ff441f31e7d1fbcc26f43c392f798559834426ef3166504c249de6166a3b798bd68ade611f633798bd588de62d763d798add8b5e61a6a1f749abcc2c444af30ab31cbcc30cc52f31ef318bcc7c6442f316a91fdc4f9e618022e798ae08d9e63d8216d8933cc78cc13013a7984a18308a54f31f0306114c9e61002227984518f1e62ffe2c7985608d1e61352247985548d46270f3159d0eec4a1e62b3a0bbc983cc2bec40f30a6b040d4fee610da2fb984598dee63eda27b985e98332a777317ab0f234aee6194633b984fd88ee63bf63db98bd58b6e614d635b9847d896e62a8e22b89cdcc2f4c176529b985358551a637317ab0f03486e63bf61e1c9f5cc328c5d730c871b5cc7a1c4d7317ab1d5cc59ac55731e47195cc5bec4573))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a1d1a2ece5d448bb279d1c2ec277450bb2fad1df64c17612c21598902ec30047f3b087117cec7d846f3b0ce1067a49e76107a3b9d86518ae766e3a339d8f9388e7619de3d9d850f8b6762ec6359d924e8967617fa399d8bfe8a67616fa319d845e88676169e3e9d8adc8ba761622369d845989a7619663a9d85e98aa763fa6329d8bc588a7614963c9d849a8b2763d6a349d84e68bc72493b0b351c4ec2a1c513b32ad184ec21ac413b177b1f8ec20b45e3b1e2d0ed64dc7618da271d86518ec76166a2b1d9d0e8cc76190e231d85438f4762d0e2d1d99568d4762f56251d84358e47614d6291d84fd8c4763c8e211d8bbd8f876188e2e1d8f0e8d8763e46261d8f4189be2743b2bad06514a87618da321d847d8887615f63c1d8b7d8b0762f56341d8535890762cd6381d84fd8a076188e301d8f438807677da3fed8f0e8bfb617ba37ed8f9189fb63b3a17fc9df6c277457db1e7d05fe4cfb618da23ed86518f7b62c362ded8f0d8d7b6123625ed96968e7b62f5629ed84358c7b614d621ed86438fbb63f0e2eed8b838dbb63bf626ed85fe8ebb62ffa2aed847e8cbb63c3a22ed8ece8f3b618a60d229676c25843b3134ed8636893b6194638ed85fe8a3b62ffa30ed9db6883b63e463f6d8b918bdb63b3a376d868989db618a621f89db6c31b456db0ca319b6c2cd446db1f871eb6c211c5adb0c471ab6c5eac4adb086b1cb6c29ac52db09fb18b6c2c1c42db1e471f36c29ec5cdb177b1b36c2bec4cdb1e1d1d36ce8b454db09bd1936c767444db0b9d1e36c23f458db0b0d1a36c794c4e59246d84ae8e1b63cba286d8b918c1b63f0e206d8bd58feb612f6158c97d6c5a1c6f5b0a6b13d6c311c775b08c30b914aeb62ffa33ad92d688eb671f23dad86898b6b613f635ad955687c8a4b5b0c6d1cd6c328c535b0bfd18d6c5ff4435b157d1f56c97e45d5b1d9d1b56c778c4d5b1f231d56c791c555b17ab0fc34cab618da22ad86438f2b62d0e2cad8bd58d2b614d624ad84fd8e2b6188e28ad8f0e8c2b63b061f229056c2ff47e5b17fd1796c76746e5b1e5d0f0e49cb6105a1dac9d96c328c565b0bfd1996c7c8c465b17231e96c314c7b492d2d8b0d8d4b61236252d858d8e4b62f56292d85358c4b612d6212d86438f8b63bf62e2d85a38d8b617fa262d8bfe8e8b618da2a2d86518c8b63afa222d84be8f0b67ef21de29616c25f417f9342d845282652485b164d066f4e0b62ffe2b4c9416c29a4605b15e90f4c480b62c421f409fe6c27d42c212fcd84528df3618d227cd84ca8ef363c762bcd869d8cf362f5623cd85358f73613f62dcd8fcd8d7364bca1e9892e6c227c739b154d04f74a7363cd21f4098e6c778c439b1dbd0aec4fb3617362ecd8fcd8db362f5626cd85358eb3613f62acd8f238cb362d0e3de49166c5664799b1d991666c2fa4699b1de91266c7874719b15690fa04a33618da30cd8acc883363b323f4d85f48bd362cd21e1c9ba6c7d044e9b0a690ecc4ed3616e6164895a6c59342bfd334d8bff88d363ffe3d4d85458b5362b56354d8fa98a8624a9b08711ca6c31b4529b0ca318a6c2cd4429b0c871f26c2a1c5c9b17ab1b26c21ac4c9b161b1d26c5aec549b09fb1926c791c449b095b1e26c34d4589b1e1d1a26c2bd4489b15bd1c26c5cb4509b0b2d1826cba3469f1204d8bff8fe363b162f8d8ee58de363dba1e3493c6c593414fd3b8d8add8ae363b76338d8bd588e3610d63d8d86438b6362bf6358d84a38f7924b1b164d1cc6c21343e7d298d91468c6363eda218d868e85ad27d1b39b50fd84ba361a12368d84d28778a4d1b0c011d46c31b4551b0b291946c5ca42d31228d84368f23666ca08a29646c31b4691b0ca31246c7fb4711b081d1446c7b8c611b09e31046c2d9c7e1b1d571786c33b46e1b09ed1386c9f04761b34211586c321c661b17ab1186c586c7a1b2c0d1686c94347219350d97ac829ca4a1b084d049f4e4363f5a290d9d0685eb2621b0a731086c2dcc7c1b1ef11706c2b442c91360d8bf082ae24c1b0c310ed84e83610e22a0d86968c8361a12220d8be6824fa781b09f506884b03663ea08709a06c575c481b082910344e0363eda086c9406c33442d61300d8ade880363b7a3ff58f0e8bfd63bc637f58f618754a4feb1d830f0e4efd610e22bf584528cfd65dea23f58fc38f7d6188e2df58bd58d7d614d625f58b0d8e7d61a7629f584ca8c7d61792337490fac78747deb097d0f5c4bbd6194636f58b9189bd63e463af58fa18abd6198632f59b628dd1245eb1fb11e7ac774c59eb24f504194d3d63afa1d52927ac2f4c71eb0c33147ac22cc61eb1e73107acfd643de13f758abc87a125eeb0b3d1bbac7cf44eeb09d904274edd610e22b7596ba8328a66eb1fc9068448dd62b7a3d7585ee85ff25aeb17c51abac30944aeb16d905474e5d610e2297586518c5d6159a21758b66876b27ceb1fff173ac7b3c6ceb166f133ac2df474eb16650f5c4a9d6100232758459889d615663c759fdc8b1d617a634758619891d63caa38758ee98a1d63de630758ec5881d6146a3fb584c08bed61a4217189bdac21b44f6b214918da4eed63f622bb586658ced62d9623b585e98f6d618662db584598d6d63ce625b585888e6d63d9229b584e487bc2636b2eb510dac7b247d6b09c91e5a4bad6162236b5845989ad619663ab585e98aad63fa632b5866588ad614962cb49e5acfa543f612cb585888d2d6116624b585598e2d617a628b586198c2d62f1620b58f798fcd67c321f18979ac20046e6b2235139ac5e84766b0861159ac2604666b1dd3119ac20cc7a6b0bd3169ac30cc6a6b0c4b129ac7e2c726b0935149ac9794626b1679109ac2ff47c6b17fd171ac55f46c6b1e7d131ac22f4746b35f91cb24a8d614d638c0991ac7b241221223597ea8f0d62cf22c3592f28d0d617fa24358abe8e0d63cfa28359cb28c0d6478a0b3e901ac27747fab0bdd0f0e4bf562cf237d59f2a89f56117a3bd59daa8975257ab25e505fe4cf5618da23d58ace8f7562b7a2dd585fe8d75616fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x299384c08c64e2d8221938ac88fa4e2f222e938af78da4e145e26938bc185c3275270c011549c2cd4652708111149c576479271ed91649c5f042dc1349386008924e10e2389391098a24e2ec2309384708824e11863f138b918bc4e3f0e3713842389c4e2f563b1384358ac4e3c8e3313866388c4e12b63d139bf1857625a270c6d1a89c586c4a271e1b1c89c2c6c522717ab1889c21ac4227096b1f09c321c5c271f871b09c2b1c4c270b471d09c5c8c542737e31909c79742bf922139a098f04e2f562c138fc38eeb268270c011209c21c47027161b1409c25ec60272c0d1009c5a447fc7099117f1c230c131937e3865189f8e15fa3be38ede8af8e3bc633e385a18754a47c708011ef1c30045bc708711af1c21b44bc70ca31cf1c2cd453c7081118f1c7b3443c715e31f71c219c5dc70a671b71c7e5c4dc70c571d71c2bdc55c71d9f1971c7afc45c71fbf1e71c230c59c717231a71c7e1c49c708471c71c291c51c717ab1871c21ac41c7166b1fb1c2eac5ec70aeb1bb1c316c4ec71d5b1db1c25ec56c7080719b1c23ac46c7095b1eb1c22ec5ac70a7b1ab1c216c4ac73ba31cb1c216452c716cf18b1c56e442c70d111f31c22cc5cc70cb31b31c2f4c4cc71fd31d31c774c54c70ccb1931c2ccc44c71f6d1e31c795458c722dd1a31c7d0448c716e11c31c2d5450c716211831c5b6440c709811fd1c32a45f4716c11bd1c56444f47090d051f4ee8e18da2ba384088ce8e12fa23a392d18f68e2fc22da38f5c8d68e2eba168c92d1c300473470c1914d1c7ae4634716a10fae4868e18023ea384388ba8e18da36a38afa89a8e2c9a3aa39e2e8aa8e4f7a32a39e1188a8e11c23ca3841e8b28e76fa34a384768928e5dfa38a395918a28e72ea30a3847d8828e2df63f238bd58bc8e2cd63723862d89c8e3d0e3b2396168216256470c011991c31b4464708111e91c8bf45a473dfd1a91c31044a470c871c91c5a1c524717ab1891c29ac42470aeb1f11c316c5c471d5b1b11c311c4c4717e11d11c2164544717231911c25f444470b5d0f5c4f08e18022c2384388d08e760624238bb08e08e121228238ec08c08e10822023841e8ff0e18da2fc384088df0e488627c391618ef0e43862bc385358cf0e2d0e23c385fe8f70e2aba2dc38f2e8d70e2e4625c385238e70e2cd629c38bb58c70e10b6305c90e1c31b47d8708111761c2dac6d871f9b1361c311c758709611561c566465870b5d0b9148b0e18da3cc384088b30e468634c38bfe8930e190e38c38b438a30e2f5630c385358830e13f63f4385b58bd0e3f363743862389d0e3c3a3b4384b08ad0e3e4633438fce8766246870c6d1ea1c20445a872e431aa1c5e744a871d9d1ca1c7c8c52870a4718a1c59ac4287176b1f21c216c59d92e4386368d90e19462643859a8e90e3c3a2a4384fd8c90e2f5622438f038f10e3f0e2c438bde8d10e1a261f229221c31b470870ca31421cca0c608739831021c8dd47f070bfd17c1c5ff46f071e1d13c1c76f4770709fb15c1c77ec670717ab11c1c29ac7b071f8716c1c551c6b07172312c1c314c3bc5398386368a60e190e318385438860e2f563e8384358ba0e13f6368384ad89a0e3c3a3a838b6c8aa0e2f3a15d89941c328c45073dfd1e41c321c59070a871a41c5a1c490717ab1c41c21ac51070a6b1841c791c4107095b1f81c311c5e0715d91b81c5c8c4e071dbd11fe4ec0e18da2b0393be8cc0e11da230384ee8f40e5dfa2d0397018d40e72ea2503857d8e40e2df6290385358c40e2cd6210386238f80e3d0e30dc9701c30046c070ca31301c2cd4740708111501c8bf464070b811101cf7f478070c871601c2a1c680716871201c5eac7007086b1401c29ac60071e471001c23ac7ffb095b17fec311c6ffb16e113fec7c8c77fb172315fec576467fb0d1311fec2d0c3bc53dfd86368b7f6194635fd85fe897f62ffa39fd8b3e8a7f63cba31fd8ede887f62e463efd9d568778a5dfb32fd1b7ec328c4dfb0b351d7ec2d8c55fb3ae11cba4cbf671fa22fd96068f3f62c362cfd8bd58d3f6190e24fd8fc38ecb271fb0c01147ec21c461fb1691107ec26447efb377d17becbeb417f9377d9236831b24efb083d1dbecc9f456fb237d19bece5d462f9237d86368f5f615f62d7d8b7d8d5f614d6257d8b358e5f6188e297d8f438dfb262fb0c0110bec21c47cfb33ed173ecb0346cfb0a91133ec264474fb34ed153eccab4172d327d8600889f610e23c7d86368b1f63c3a347d9a10891f613f6387d9cba8a1f62f56307d99f6881f6190e3fbd96068bef6152237bd84c88d3b24f7b08711ddec328c577b1ec519dec2094477b0c251edec7c9c5b7b0ca71adec5c5c4b7b08971cdec59dc537b0cef18dec287c437b171f1f5ec5d8c5d7b08e31b5ec20f44d7b3cdd1d5ec8af4557b0bfd195eccab42bdd22bd86008f2f618da2cbd921e8d2f62f5624bd85d58e2f615d628bd8ead8c2f613f620bd85838fcf63c3a2f3d847e8dcf6123a273d989e8ecf611722b3d9b028ccf62e42233d8acc8f4f63f362d3d842d8d4f614d6253d8b358e4f62d0e293d85238dfb2627b1de9109ec30047c7b086d171ec7d046c7b323d131ec2a3c747b1db9151eceed43ed9323d91ba888f62b7a3c3d8eb48b0f6150e343d940c87b62487b0c6d1c1ec2cd4507b0b9b181ec796c407b1e071feec321c5fbb1f871beec5ff44fbb1f231deec767457bb1e1d19eec5ef447bb15fb1eeec5fec5bbb086b1aeec25ac4bbb0b5b1ceec5c1c53bb1e6b18eec23f443bb0c011f6eceb745dbb08b91b6ecca144dbb17210acc4eb763bd22add86008cb763e8222dd9f3c89d3279bb0c6d166ec23b469bb3f5d126ec5eac71bb0c87146ec7e1c61bb0bfd106ec79742e453f5d86368bd76166a375d8eed89d7611863b5d8b918ad76108e335d862388d7610d63d5d85358b576120e355d8b438957617fa395d8bfe8a5763f7a315d84be885762aba3e5d8bde8b976169e365d8f428997618b23a5d8adc8a9763b5e325d868888976174a29049e2ec56d458bb) (ReplayFast.packedGroup 6 0x17ab1c4dc21ac51370a6b184dc27ac41370b9b1f8dc796c5e371f3b1b8dc31ec4e371f871d8dc2d6c56370abb198dc55ec4637091b1e8dc7c8c5a373e1b1a8dc5d844a371f611c8dc238452371e27188dc5ae442370afd0aec4f86e18022e1b84388d86e1946261b940d8e86e3d9a2a1b862b8c86e77d6221b851f8f06e2f062c1b84868d06e2ea2241b85348e06e13821d98940dc300460370871100dcb0347fd7169117f5c26446fd70c4113f5c5b543d193beb86008afae166a33eb85aa88fae14423deb8ee0876625bd708711af5c31b44bd70ca31cf5c7b1453d70c2518f5c329c43d708971f75c287c5dd7171f1b75c7bbc4dd72dab1d75c787455d709fb1975c57ec45d717fb1e75c5eac59d7086b1a75c25ac49d70b9b1c75c796c51d71f871875c2d6c41d71e6b1fb5c7c8c5ed717231bb5c2c0c4ed7336b1db5c56e456d721dd05a74cdae2bde236b8bc18f5ae145e2d6b8b228d5ae72d6256b998c8774a72d70ac314b5c200462d7086d10b5c228c7cd71daf1735c87746cd70b4f1335c2e9474d70d111535c22cc64d70cb31135c2f4c78d71fd31635c57cc68d7080b1235c332c70d71f2b1435c2c2c60d70b991035c28e47f57083917d5c21f46f5708e913d5c258c77571f6d15d5c26046757092511d5c5ea47b5717910afc4b6ae2b7a35ab90d5896ae10d639ab84238a6ae3e4631ab8ec1857ba435708eb1f55c256c75252eab84368daae194626ab97e58eaae3d8a2aab8f938caae2e2e22ab8b3b8f2ae19de2cab850f8d2ae2e3e24ab84718e2ae151e28ab8edc8c2ae162220ab9dda8fcae11662f2b86598dcae17a6272b8fe98ecae2be62b2b8ff98ccae4a56232b848e87db27a570c011695c77a46a5726dd045c494ae10da392b86368a4ae3c3a312b9721884ae13f63e2b8afd8b8ae2f56362b8435898ae190e3a2b8fc38a8ae2e0e322b8afe888ae3e463c2b847e8b0ae17b2342b8bcc890ae2bde382b8bc18a0ae145e302b8b12880ae3cb23fcb8ed487db25f9708711be5c31b44f970ca31de5cca2c57971ecd19e5c219c47970c571ee5c2bdc5b971def1ae5c7afc4b971f631ce5c2e3c53971db918e5c2c44439708b31f65c32cc5d970bd31b65c7f4c4d9715f31d65c7fcc5597258b1965cc92c45971e1d1e65cb90c599709fb1a65c57ec499717ab1c65c21ac51970b9b1865c321c41971f871fa5c2fac5e970abb1ba5c55ec4e9717071da5c57f456971f2319a5c23f446970bd91ea5c5e645a97394b1aa5c5cbc4a971783051f4e52e1802294b8b128c52e3cb2214b86548f92e3b322e4b8f4c8d92e1142264b8af48e92e2daa2a4b8f1887a3264970ac31125c28fc78971d831625c7c8c68971f871225c211c709717ab1425c21ac609708db1025c57ac7f171edb17c5c29ec6f171d7913c5c300477170c6d15c5c760c67170d0d11c5c78347b17085d16c5c30846b171ff90ba84962e2e46398b8fc38a62e2f56318b865d8862e12f63e8b86008ba2e2d1a368b84c689a2e134216d49d45c595455171e0d051f4ca2e1802228b84388f22e18da2c8b9ef98d22e2e46248b8fc38e22e108e288b85238c22e2f56208b84358fc2e2cd62f0b8b0d8dc2e12f6270b84fd8ec2e3c8e2b0b8fa38cc2e2ed6230b842d8f42e3c3a2d0b9f198d42e1802250b86368e42e1146290b86518c42e1022210b84538f82e3ace2e0b85738d82e3b02260b84208e82e144e2a0b9eb98c82e12c2220b8edc8f02e16222c0b84598d02e1966240b8ecc8e02e17a6280b8fe98c02e1952200b8fce8ffce12d22ff38f958dfce3fe627f385498efce124e2bf38ef18cfce2c4a23f38b498c1127be70c6d16f9c328c6be734f312f9c787473e72e4314f9c27ec63e71dfb10f9c5eac7de70a6b1779c321c6de71f871379c246c75e715471579c57f465e71f231179c314c79e71de31679c260c60e534f38651893ce7ce638f38bd58a3ce3c8e30f394b9883ce3e463f7384238bdce188e3773843589dce14d63b738fa38adce2d0e337392b988dce137a21729eb9c30045ae71d811ab9c21044685257386518e5ce15263fb294b9c328c62e71e8310b9c5d0c3bc53e7386368b9ce194636738643899ce3f0e3a738f918a9ce3b3a32738ec1889ce3d063c738afe8b1ce18a634738ef1891ce168e387384b58a1ce1636307385cb881ce2f4e2c0c9fd9c960c2bf92fb386368dece11da27b393698eece4c662bb386008cece18da23b384088f6ce71662db391098d6ce3c8225b38ec08e6ce108229b384618c6ce2e4621b38fc38face148e2eb38bd58dace2cd626b38ef58eace12f62ab38bb58cace10b622b384b08f2ce2b322cb38bae8d2ce3fd224b38f1887632716708711459c31b461670ca31059c2cd47e671ecd1799c2d8c6e6708c31399c5c8c76671f871599c211c66670c471199c5eac7a67086b1699c29ac6a67097b1299c241c726716871499c5ef4626715fd1099c25742d193e3396068b8ce2d22363384c8826324c670c011d19c21c454670c6d1919c328c44670b351e19c2094586708971a19c5d8c486708c31c19c5c8c50671f871819c211c40670c471fe9c291c5fa717ab1be9c21ac4fa70a6b1de9c59ac57a71deb19e9c776c47a7097b1ee9c241c5ba716871ae9c216c4ba717bd1ce9c57f453a7095d18e9c557443a71d8d1f69c7a145da715991b69c7c843c6126d384388eb4e19462ad3862c8cb4e47c622d39a498f34e3d8a2cd386128d34e3e4e24d386538e34e2e2e28d3844b8c34e2cee20d386778fd4e143e2f538b8f8dd4e1186275384008ed4e18022b5384368cd4e166a235384088f54e2e462d538fc38d54e108e255385238e54e2f56295384358c54e2cd6215385d58f94e3ab62e5384038d94e11d6265384ad8e94e11762a53853d8c94e10b622539d498f14e15fa2c53916e8d14e2dc224538fa08e14e16aa28539dba8c14e2c42205392d18fe4e19522f9385a78de4e2b72279386888ee4e776a2b9384598ce4e196623938fb68f64e17a62d938fe98d64e3caa25938ee98e64e1666)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1786518d85e1022261795938e85e434e2a1784f88c85e161222179af38f05e40822c1785358d05e16d624178fcd8e05e3b0e281786238c05e12c220178f918ff9e2e462fe785298df9e634e27e786518ef9e3bc62be78f238cf9e2f5623e7847d8f79e3f5a2de78be68819a6bcf1fb112f3c328c73cf081114f3c5ab463cf3da710f3cbe9c7dcf1f231773c5c8c6dcf0b031373c790c75cf0a531573c778c65cf1e471173c5eac79cf156b1673c2e6c69cf1e3b1273c31ec71cf09871473c258461cf09951073c76947ecf0ac317b3c5ebc6ecf084513b3c819c76cf090d15b3c5e0c66cf159111b3c78bc7acf366716b3c34446acf08b312b3c2acc72cf0bd314b3c30cc62cf0a7310b3c7ecc7ccf1ef11733c2b44116136678fd88999e13ca3a678acc8a99e3b3232678bb48899e19523c678afc8b19e1a16346785e98919e14e638678b858a19e3de2306785688221240cf16431fd3c31a43b312fa786518de9e3f0e27a786238ee9e2f562ba785358ce9e3c8e23a7869d8a4827b4f1dbd16d3cc69c6b4f1f2312d3c2a4c734f084714d3c21ac3e8d31a784c18267a434f08711f53c93445d4f0ca31b53c20444d4f161b1d53c346c554f0b1b1953c5eac454f166b1e53c25ac594f156b1a53c7dac494f0b9b1c53c796c514f1e3b1853c321c414f165b1f93c2d1c5e4f09611b93c26544e4f15531d93cd0547e8d2b2784388cc9e2d4a23278f528f49e114a2d2799138d49e2d5a252786968e49e1a1229278b0d8c49e2f56212784f58f89e18f62e2784c38d89e3f0e26278ba88e89e3e462a2784868590a644f08711113c938449a13c2786008b09e18da3427848a8909e162a3827844a8a09e179230278fe48809e468e3fc784d38bf1e3d2e37c7857789f1e2f3e3bc78fc08af1e2c8233c78b7688f1e581a3dc78b0d8b71e1a3635c7858d8971e2f5639c78b358a71e12d631c78ab58871e3ed63ec784cd8bb1e173636c78f2d89b1e190e3ac78fc38ab1e2cb632c785a388b1e485a3cc784088b31e12c234c7841e8931e194638c78f918a31e2e4630c79da38831e63f63f479d498bd1e2bfa3747842c89d1e1a7215989da3c7664568f0b6919a3c5e0c133d23478fd88f51e11462d4798c38d51e2e9a25478fa68e51e199a294786338c51e10ae2147867b8f91e17de2e478acf8d91e157e264785df8e91e581a2a47848d8c91e14d622478efd8f11e688e2c478aa6830fa688f28471223c763c708f15f51dc34a11e5f0e304784ee8811e45fa3f878f568b44a5f0f0c6d1bc3c78744f0f0bdd11834ee1e10da2b878edc8ce1e1622238784598f61e19662d8785e98d61e3fa6258786658e61e1496298793c287ad2630f21a310c3c7bd47d0f1df51743c56b46d0f1ead1343c26b4750f083d16434aa1e18023287859a88a1e1a1a3c8791f287832590f2fb31a43cbaac490f0c591c43cc41c510f25071843cf41c410f3b071f83c8c1c5e0f1f271b83c5c5c4e0f167716f54ec1e2ac22b0784e38cc1e3f8e2c069183c981c18d93d0784338b41e3f2e3507857b8b01a4a0f17111c83c7b1c520f1fe716034c41e18da21078f538f81e2d2e2e0786778d81e3b3e260796068e81e12362a0785358c81e3bf622078f0e8f01e2b7a2dba9603c3004680f08711203c31b4700f0ca31403cb7ac600f2cfb1003c5d847ff708e117fdc24246ff7398313fdc87ec77f71e1d15fdc27ec67f71dfb11fdc5eac7bf70a6b16fdc796c6bf71f8712fdc551c73f715d914fdc5c8c63f71dbd10b9487ee19463efb8ade8bbee2bfa36fb8aec89bee3cb63afb84ad8abee2f5632fb843588bee3c8e3cfb84238daea59f70c6d1a7dcf5ec49f70b9b1c7dc5e6c51f717ab187dc21ac41f70c5b1fbdc27ec5ef708eb1bbdc256c4ef71e1d1dbdc56f456f73a9319bdc216446f70bd91a9d4f5ee18022d7b84388d5ee18da257b86518e5ee7b76297b8f0e8c5ee13f6217b8afd8f9ee3bf62e7b8bd58d9ee10d6267b85358e9ee13d62a7b8f9d8c9ee18f6227b8fc38f1ee15762c7b8abd8d1ee1236247b8f918e1ee6776287b96068c1ee3d9a207b9df58feee147e2fbb8bc18deee121a27bb8ba88eeee13822bbb84108766267770c0111ddcffac10e13dbb8ade8caea5b770ca31addc586c4b770b1b1cddc5eac5377096b18ddc321c43771f871f5dc2d1c5d7715fd1b5dc7c8c4d7717231d5dc314c55771e830ef14caee180222bb86518f2ee2cd22cbb8f4c8d2ee3b3224bb84508e2ee4f3628bb8bd58c2ee18b620bb85838fcee6a762f3b85ec8dcee10b2273b90d58ecee10d62b3b85438ccee108e233b8afe8f4ee2e462d3b8629823f26a770c01129dc21c472770c6d149dc328c62770b35109dc20447c773a9b171dc56f46c7736db131dc2e6c7477179b151dc7e6c6477085b111dc5eac7877086b161dc29ac6877166b121dc77ac7077161b141dc32ec6077097b101dc791c7fb708eb17edc256c6fb7168713edc291c77b715fd15edc7c8c67b7172311edc7e747bb71e8316edc314c6bb71dd912edc778c73b7176114edc5b8463b70c5710edc56047db716d5176dc2b0c60b536db860089b6e10e23adb99ad8ab6e3e4632db8fc388b6e108e3cdb86238b36e2f5634db84358936e14d638db862d8a36e12b630db8b438836e2bfa3f5b9bad8bd6e2ec234f89badc86ac4eb708591dadc34e456b716690f4c4cd6e18da235b8fce8f56e5b36355a96adc75f43bc5355b86008956e3b32395b8f4c8a56e1142315b93cd8856e2f563e5b8ef58b96e2c36365b865d8996e12f63a5b8b6a8a96e58b6325b8af48896e2d9e3c5b8f0b8b03258b70c011a2dc21c448b7305b1c2dc5a4450b709910f464c16e10e2205b86518fe6e581a2f9b8f188de6e3d9a1e8c93cdc30047737081115cdc55ac67371e5b11cdc25847b371ec11a7c4b66e1802359b84388966e1022399b8bb08a66e3b02319b84208866e3bb23e9b8ecc8ba6e12b6369b84b089a6e10d61d6a9d4dc300455370871194dc31b445371e1d1e4dc27ec593715fb1a4dc77ec4937) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b12f7c236c73df1edb14f7c75e43ff131ef9d77887be170a2aee9f77c5eb45ddf1fad1b77c34b44ddf092d11ec4ebbe61de2aef8bc68cbbe2ffe22ef8fff8f3be1a222cef8b598d3be2c6624ef8b458e3be3b5628ef8fa98285261df08011077c30047edf084517b7c59146edf1d4513b7c56bc76df0c2f15b7c227c66df083d11b7cbbd47adf0d1116b7c7e1c6adf0a4712b7c22cc72df17ab14b7c59ac62df0bd310b7c2eac7cdf085b1737c774c6cdf080b1337c82bc74df09811537c588464df1f411137c79a478df1e991637c5da468df15e91237c20e43a9d386f92978a1be170a306f85f2881be108a3faf84a28bebe2c8a37af8ea289ebe701e3baf8ad78aebe185e33af844f88ebe4b9a3daf8b3c8b6be107a35af977a896be3f0e39af85238a6be2f5631af8b35886be17563eaf842d8babe415e36af868889abe11663aaf85e98aabe2ffe32af960088abe1a223caf8faa8b2be156634af861a892be2c6a38af86198a2be3caa30af8ee587b72415f0c011f97c23045e5f1f411b97c2c444e5f17e91d97c32cc565f1e991997c7f4c465f0ca91e97c31a45a5f1ff31a97c7964191d252f8b3c8e4be1002292f9d478c4be113e212f9e138f8be719e2e2f85008d8be158a262f84aa8e8be6a1e2a2f85e98c8be2b66222f86798f0be10162c2f8b858d0be1996242f85158e0be599e282f94278c0be439e202f861a8ff3e17162fcf9c078df3e2c6627cf8adc8ef3e3b722bcf84398cf3e3a9e23cf86478f73e3d622dcf8bc88d73e185e25cf94078e73e2dd229cf8ad78c73e2a860b0490e7c57447d9f15431767c2c146d9f16e91367c56e4759f0a391567c3444659f0bb51167c32cc799f1fd312474b33e177234cf9c228933e701e1e349c67c21b4519f284f1867cd93c419f0bd31fa7c7acc5e9f0bb31ba7c7dcc4e9f0d0b1da7c262c569f082b19a7ccd34469f1eb11ea7c76e45a9f0bb91aa7c29444a9f3e4f1ca7c7954529f1e3518a7c7c74429f0b1d0f7c4f93e15062e4f8fd487be26c9f08011327c7ffc749f080b1527c5d2c649f2c011127c2484789f1e211627c58b4689f25691227c56e41071384f8be689342509f16b11827c7ecc409f0c331fc7c2acc2c212f8f86518de3e11f6278f86438ee3e2f5a2b8f8fd68ce3e17fa238f8f298f63e1a5a23d896c7c31b46b1f1d5b12c7c27ec731f1e1d14c7c25f4631f0be90f5c4863e10da3e8f8bff8ba3e3d7a368f844e89a3e193a1ef89d47c5844551f08b31947c2acc451f0bd31e47c30cc591f0ccb1a47c762c721d248f8fff8e23e1496288f85a58c23e3b9a0ab49047c20047e1f1db91787c2c446e1f08b31387c32cc761f0bd31587c7f4c661f2c011187c7fcc7a1f0cc10f2c4b43e17a6350f8459858424a1f26591a104e43e10da290f972a8c43e5d621e349087c58b44ad13e0f85798b83e3e16360f8b158983e2a863a0f8b7482c12541f0bb31907c21cc441f0bd31e07c58cc581f0ccb1a07c2e2c481f2e550f1a4e03e68ca1d8a9407c57a4601f166517e64803e18023ff784088bfde3e8237f785d589fde3cd63bf78bd58afde12d633f78ab588fde17363df78bfd8b7de12c228cc9afbc30044bef0c6d1cfbc7e5453ef085518fbc295443ef16a71f7bc2a5c5def1e971b7bc23bc4def0b9f1d7bc5e7c55ef1f81197bc590445ef16ed1e7bc77b459ef242d1a7bc2b147eed24f785888e3de776a28f785598c3de708a20f786198d8a27eef2db717bbc20f46eef2a7713bbcc69c76ef1f2315bbc211c66ef086b11bbc29ec7aef099f16bbc2f343c1935778651895de3bea3977988b8a5de1a2631778f89885de3e463e778fd68b9de71520c469b3bc778c4cef17bd1d3bcc6e43c8d2a7786518c9de6f6e22778bd58f1de12f62c778f238d1de3bc62477849688ada70ef15cd143bc26d460ef0c89103bc25547f6f1e5517dbc2e4410d137b7840889ede2ad63bb784cd8aede173633b78fc388ede12c23db79da387c8a5b6f083d1adbc57d44b6f3e171cdbc925c536f3dd718dbc2894436f16a51f5bc22945d6f1e2f1b5bc59144d6f2cb71d5bcf2dc556f17ab195bc25ec456f17430b464f2de3f0e3956965bc7ec4696f0871125bc328c716f0811145bc778c616f1e47105bc251c7e6f0b47179bc5eac6e6f086b139bc25ac766f156b159bc2e6c666f08fb119bc7e1c7a6f157b169bc2c6c6a6f0961129bc2eb4726f1723149bc3424626f09cd109bc790c7c6f1f89171bc9f5c6c6f1ef1131bc29cc746f1673151bc2f4c646f1fd3111bc22cc786f1f0b161bc3444686f15b9121bc3394706f1f4f141bc5664606f15e9101bc5da47faf17af17ebc22146faf08d10f4649f5e17223bd786448af5e3ae633d78fe988f5e196616109eebc21c45baf0ca31aebc2cd44baf23971cebca55c53af3b5718ebc265443af30d71f6bc5eac5daf0b7b1b6bc23ec4daf1f871d6bc2eb455af1723196bc20b445af16531e6bc778c59af23d91a6bc251c49af0b491c6bc21ac51af157b0f464c35e10e220d786518fd5e2c362f578f238dd5e1a12275785b28778a76af0ca315abc78ec66af0d3b11abc5eac7aaf0a6b16abc791c6aaf0c4712abc778c72af17430b914a55e102231579c2b8855e2f563e5793cb8b95e132a3657849d8995e1a763a578b9d8a95e10d6325785358895e12d63c578ac38b15e16d634578fcd8915e3df62f969c2bc204450af156b182bc2e6c40af08fb1fcbc261c5f2f09611bcbcb79c1759279786518ee5e12f62b978f238ce5e71421de291cbc328c7b2f081116cbc7c8c6b2f1f8712cbc311c732f0a4714cbc5eac632f0a6b10cbc59ac7d2f159b174bc791c6d2f0d3b134bc5dac752f085b154bc778c652f0995114bc2584792f1d65164bc2594692f0a190acc4925e194638978ab18a25e3d4a30978ede8825e634e3f179ed38bc5e3e4637178fe689c5e3f0e3b1784238ac5e188e33178bd588c5e10d63d1785358b45e18b6351793b28945e4356391795108a45e2aca0858988bc77d4422f37f90bfe4f85e10e2) (ReplayFast.packedGroup 6 0x6ac185158983a9583096b3960c5984a5830a1b05d858b06194642c18af49f3062cca5cc184ca9b3063d724cc18f528b56ae98309552a60c5844c9832ec1051a513063eaa70c0bc60c23ccb1830b0b17275a306132a48c18ab289b02e1831fff2860d55046a1d60c194078d07a818317ff3fa0c7ffcbe837e4137a0c7d549e8357413ba0dcd045ca95741843699d062ffe47418fff9ed069a825b41851a9ad063caa4b418fb69cd06159653418fe998d063c9643418fa59f5063f965d418b168c5a2da831fff32a0535063ffe754184c59550617a665418ba58843a8a8308013ca0c332cb2831ecb34a0c2f4c9283093338a0c262ca2831e3330a0c78d48283095504c05f906d8825e4184aa9b90678be4e41972a9d9065a1e56418ad99990619e646418b859e90614565a418f689a9062dd24a41b7c09c9061a0a52418495989062b5e42418fe99f106501e5c41984f830bad88308012620cb004e88309812a20c2f4cc88317d32220c78ccf0831e2b2c20c7f4cd08309332420c76cce0830af32820c7c2cc083162b2020c7b2cff031ed12fc0cb954df03086d27c0c7db4ef0316e92bc0c3414cf0315af23c0c750cf703280f2dc0c308cd7030883061752e06701e7381b64094e0665de6381a2c09860287030cb33ec0c2accbb032a7536c0c7f4c9b030c333ac0c292cab031ef332c0c8fa43e31458184369e6063eaa598186889a6061166498185e99c60619965181972a8cda2c303086d20c0c7ffcfd032b5f2f40c9c64dd0309552740c2c44ed030cb32b40c7f4ccd031f6d2340c2cccf50309b32d40c2c2cd5030a4b2540c2d2ce5030bcb2940c7734c50309b52140c2af4f9030c9d2e40c863c72fd6c8185c2932062cf27481b680952063c8a6481862291206185e78818ad796206d602688195af92206721e708185c69420613de60818618902063aa27f018ed897c062fd66f01860d93c062f5677018b3595c061756670184fd91c0610b67b0192f296c06415e2718b580c21b496031f553980c3444a60308b33180caa3c86030bd33e80c208cba030ccb19b45b406113e4d0185a69d4065d7e5501841e994067182450185359e4062d0e59018aa39a4062d8e4901ae009c4069c0251018faa98406186a410186889f80611665e0185e99b806199639bea700df004ec031d4f2b00c3444cc0308b32300c32ccf4030bd32d00c7f4cd403080b2500cb004e4030a4b2900c28e4c40309552100cfdfc18697c0185ec93002b803317f3600cad7c5ffd4c019d8c9d0062b6654018679990062e16440185159e0061a2258018f689a0062dd248018aa19c00615665001864298006186640018ad78fffe111630fe97ffc34446fff08b313ffc32cc77ff0ab315ffc2f4c67ff1fd311ffc30cc7bff15b316ffc33cc6bff080b12ffc5c2c73ff174b14ffc28ac63ff2c0110ffc2ccc7dff09b3177fc292c6dff088b137fc255475ff3b7f157fc28d465ff1ed1117fc550c79ff3f7f167fc28e469ff1d4f127fc5ba471ff0c85147fc56bc61ff0b45107fc2de4683d3f7f8fde8bdfe176a377f8afe89dfe117a16b49dbfc21b456ff1dd519bfca5fc46ff08391ebfc7db45aff1ee91abfc7c744aff17851cbfc21442d81297f8fff8843a62ff086d10bfc7d547cff0d11173fc22cc6cff0cb3133fc2f4c74ff1fd3153fc202c64ff174b113fc332c78ff1ff3163fce6fc68ff0a35123fcc1fc70ff0c8f143fca1143cb1307f8fff881fe421e3fbf86518befe107237bf851c89efe11d23bbf8fde8aefe2b5e33bf8afe88efe3b7a3dbf8ef18b6fe3e8635bf84b2896fe125a1d529cdfcbac410d929bf845e8c6fe3e6a21bf8afe8fafe3f7a0c74975fc8afc6d7f1fff135fc3444757f0ab3155fc30cc657f154b0fc648afe10da3cbf95af8b2fe5d622cce9a5fc59e4497f1e4d1c5fc3314517f20bf185fcccfc10e120bf8aee8fcfe2fba2f3f9a108dcfe7dde09ee939fc554c7a013b3f95108acfe3e5a3d68999fce304467f37411e9fc29ac5a7f0afb1a9fc7eb44a7f213f0bd64e4fe3f5a293f8bd68c4fe4082213f86648f8fe3e5a2a20971fc328c6c7f083d131fce304747f3741151fc29ac647f1565111fc2bec787f1687161fc7eb4687f3c690bd6490fe1262383f9c2f8a0fe2dde303f8efa880fe47be3fdf85c28bf7e3a8a37df844f89f7e2cf23bdf841e8af7e4b1a33df9bfc8e87247bf15f51cef4f77e3b7a2ddf8f0e8d77e7dd217fc92efc21ac17b539df8b3c8a77e65be31df844f8877e784e3edf92c68bb7e6ff236df9df689b7e5d023adf85ee8ab7e158a3a1c996fcf97c45bf15b91e6fc5e3459bf335f1a6fc93e449bf1eb11c6fc823c51bf0c8f186fcb17c41bf32051fafcdfe45ebf345f1bafc97944ebf38f91dafce0142ff92b5f998c8332a66bf080111afc34447abf08b316afc2acc6abf0bd312afc30cc72bf080b14afc7ecc62bf083910afc78842d613e5f8ea78b97e16fa365f962f8d17a4cbf08011d2fc7ecc54bf1d8b192fc5ac444bf09210b1a4f17e5a1e0cca962fc213413dd345f99028917e6ff22bd49c2fc27d450bf386f182fc2e3440bf16791fcfcc7bc5f3f15b91bcfc76e44f3f0bb91dcfc2f94573f1d4f19cfc323c473f3e9f1ecfc24545b3f08951acfcb0344b3f091b1ccfc29ac533f1dfb18cfca11c433f178d044f4fa7e10022e9f8bc68da7e13de269f844f8ea7e107a2a9f85628ca7e6fde229f86178f27e683e2c9f8ad78d27e563e249f85008e27e12aa289f960f8c27e3ffe209f85858fc7e14962f1f85a58dc7e1796271f90c78ec7e3b9a09b4958fc7ffc663f391f118fc2f4c7a3f174b168fcb0046a3f162d128fc7d544ad1391f84368a47e3ee6311f86858847e13163e1f84158b87e7c9e361f8f2a8987e643e3a1f8faa8a87e629e0a34990fc2004443f09811e0fc5f4c583f1fd31f074d07e2cca241f8af48e07e1586281f8b918c07e3f0e201f8bd58ffbe11b62fef8eed8fdd26fdf08a513f7c31a477df178315f7ca03c67df1f2311f7c7e1c7bdf084716f7c5eac6bdf))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d26a8c2304eaa30a692aa8c2604caa3605122a8c78ccf2a3091d2ca8c24ccd2a31ecb0fb652546180271518635945463f3661518efd90546728228ccbf28c76443de15e518426878fadca3084d059f53946c8a276519e2f8b952aca309a50bc45994610da465184519e9463b725a51aa289a9461a224a518b1e9c9461a7a52518659989467b921558a128c328cf8a316872e28c551cd8a30bfd2628c5ff4e8a31d7d1a0a551469ec2086cb228c21b488a345413c28c7db4b0a31e553428c78d490a3204f0ec55c14616fa50518efa82ff2c0a37f9106365014617a615cabfc8c7e6cbf231dfb21105be463db24f91859c857f2ef23086d2bc8c7ffccf23167f23c8c55fc3ed97b91867282c42b7231fbb35c8c5a1c97230bf505fe5ce461946539185be98e463bea4391950e9f6463f5a5d9185fe9b6462d0e4d919f5c9d64614d65591858989512cb23155b22c8c5d6cf3230d3b2cc8c551cd323519124c8c5854e3231d6518e654646194661918b5c9064699820994bf48c5d0c3aa55e9186009ba4618da4e918fcd9da463bf656919c6099a463c3a469194669ea4612fa5a9185f49aa463d324a9185349ca46401e52918b9098a465b1e42918bd59f2463c765c9186439b246132a4c91856c857f2e92358912a48c759cc9230ae72248c289cf12358e13a0856246100268918451922462ffe70918fff94246d1426091ad0890246b8227f118baf97c462d466f118ed193c46149e77118bef95c463b7267118faa91c461a227b11845996c4619666b118b5992c4617a673118fe994c462c6663118ee990c462be67d118ff9974462d166d118ed593446130275118bcc954462ab265118f2c914463ea67911845e964462b526911850a924462d5e71118ed294446dc226111853590446188e7e11aa709784617061f22b708c328c9c230d3b3b08c5a1cac2315473308c26548c2315fd3d08c2a945ab55a1184369a84611464a118b1e9c8461a7a52118fc7988463b7242118aac9f04658ca0d10ae08dd044d82358e12608c7a3ca8217411b6b0821b2a82308713208c328c8823091d3c08d6384b023098f3408c7d54902354e13808c29aca0230ceb3008c246c8023089b3ff0c34ecbfc30afb37f0c341c9fc316873bf0c551cafc362e133f0c2eb48fc30d2d3df0c24b4b7c30d0935f0c778c97c30b0939f0c2694a7c3099531f0c769487c316653ef0c223cbbc375e136f0c2f4c9bc308b31fe65d786100255e18fd899786166a45e184089e7863ba659e185399a78619e649e18b859c786cf4251e184c0987863de241e18b749fb863c865ee184609bb861a0a4ee18b919db863dc256e1846899b8615a246e18fc39eb862f125ae194369ab863bae4ae18bd59cb8612a252e1843d87fd2c5c30ca32170c8614f9c366212e70c57f4d9c31f232670c75f4e9c30b130ef15538618da64e18efd91386188e78e19dd687872b1c31db93470c2af491c30b113870c22cca1c36b6106595838610da40e18fff9fd862cfe5f618abf9bd862f1e4f618edc9dd86776a5761858899d863eda476184599ed8619665b61855e9ad8617a64b618fe99cd862be653618ff998d862f321558a1b0d2184fac3164d2eb0c7ffcaf416d619e2f87db29ac316730f785d586100255618436995863ba6456186659e586130259618aaa87db2d2c3086d24b0c7954e2c31ed528b0c7d54bcc1616196878774a82c30d113f30c33941a095e61a2a087db2dcc3154d047b5398671320c46bb30c2becccc15661ae108258accc317ad2330c7eb4f4c320412d30c5594767d6a618451929862e1672618515949863e0a62618682909863b261542be30c258cb8c30cbd3630c573413694c618bc885b02e8c309952a30c7a943bc5646185be911863bea78619d0096186743a68619a348fae290c3258d05bf5c1863ffe50618b3798186501e1f2ea030c771cff43200f2fd0c5f5cdf431de936d053e863ffe77a184a685cdaaf430c4d0b1f59e8619e647a18b858e83af7430b7d2dd0c77d43ee96ba18b3082ec297431fff39d0c2dfca74368a1041f58e862d8243a186599f6863fa60b32aed0c214c12c56da18634936865f9a75a18ab291682ab431fd332d0c32cc7f9945a190079e6863bd259a18f4c9a6862f3649a18fcd9c68610d651a185359868612b641a1869d9fa862d0e5ea193609ba863b7a4ea18f529da86fc4221a0ab50c7644116166a1843691a8611467aa18b2496a86145a6aa18eda92a86b84272a18b5a94a862c7a0962b150c31b485431fff3e50c20f4b94317dd3650c577499430b7f3a50c7b5ca94309e73250c337c8943083f3c50c7874b1431df519025a2863bea48a185be9c2866ff20bfca850ca03cc14337ef0437502863ffe7f218afb97c8640d26f218efa85dda9e430c013b90c31b4ae430ca33390c2ca48e4317293d90c7ca4b6430b0f3590c20f496431e993990c2e6ca643179b3190c216c864317ab3e90c21acba43166b3690c791c9a43095b3a90c291caa4317233290c5d0c8a431de33c90c7a94434159218aad9a4861a7649218b439c4864d8251218ede984863d4a41218aec9f8862bfa5e21859c82652dc431e432710c2b0cec430b050bd7558862f56097ab310c31b48c431f873d10c311cb44317ab3510c29ac944309fb3910c5a1ca4431e1d3110c25f42bf942218f0e9f08617d21e98ae10c228cd84316b52610c284c156974218fd895086114664218bff910863ffe78218f6296086138a68218ae2920863b8a702185e294086114e60218f8b9008614ee7fc18f3b97f063ede6fc1847793f063bde77c18bf795f06103e67c1860f91f063c3e7bc1868f96f06163e6bc18f3892f063ae273c18ad194f063f4663c18ae990f06487e7dc1841b9770610526dc19a5f937063dea75c18efa957062dde65c1a5c091706137279c18adc967063b7269c185dc92706102a71c185f2947063a9e61c1864790706198a7ec1a06097b06113e6ec185a693b06107a76c1a26095b06c18266c18ad791b065a1e7ac1867996b062e16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f93d24cc3a45dc95a4984519a9263ffe4a49843a9c92618ea524985c9858b2c49308012124c7ec4f893086d2e24dde24d8930a812624c7584e8930b612a24c259cc89308e72224c309cf09316112c24c76e4d09308b32424c32cce0930bd32824c7f4cc0930ccb2024c7fccff130a4b2fc4c7db4df130abd27c4ce86412b17789840095e2610da6789845191e26e8427b89adf896e2614066b89a4c492e2612da73898b1e94e261a7a63898fc790e263b727d8985889762611666d8986599362617a675898fe9956263ba665898f05916263fe6798984c0966263cf269898ad4825629313760938c4df9c4a313510930c4c56dc831362893f44c9794bd1309fb3744c77ec9d1317ab3b44c29acad131f6b3344c5c6c8d1308fb3d44c321cb513091b3544c551c951364313944d2224a5133fcd04c758a26d142428984c79f22671825c8985359b22619d64c89848d9d22611365489857d992262a8e4489a4448ff32f11315652c44c5f44d1130d2d056452226100270898fd89422610e2608984369022619467f09859a97c2610226f09845993c261966770985e995c263fa667098ee991c2614e67b098f0596c2619966b09bab092c261666730984c094c263cf263098fb690c2611827d098bd4974263dc26d098b60934262b2275098fc8954262b1e65098f78914263f1279098684964262f9a69098bc492426175a710984d28f482a2131db93084d514482130b113f04c5894bc1308b33704c79e49c130bd30f055d82610025609843699826114646098bff9e8263b2a5a0985ca9a8262f2a4a098ebb9c82612be52098b47988263b72420985889f02611665c0986599b0262d664c0985e99d0263fa654098b19990263c1644098b259e0263e56580985259a0262d16480984bc9c0263cf25009ae10980262c4a400984b19ffc63f4a5ff1850a9bfc663ca4ff184c99dfc63d2657f1846f99fc63f6a47f1841e9efc6e7220a9eadf8c2004d7e3086d25f8c5ffce7e352f129f8c7654c7e30b9521f8c5e54fbe31d772ef8c257cdbe3168f26f8c76e4ebe30b112af8c22cccbe30cb322f8c2accf3e30bd32cf8c7f4cd3e30c3324f8c592ce3e30a4b28f8c762cc3e316b520f8c2ad4fde308bd2f78c2734dde376f12778c2374146976f1b45095bc6153e66f1951a91bc615f67af18b4396bc6175a6af18afe92bc6185a72f18fde87ed2a5e308013178c21b485e308a33e78d7dc4b9e3163d3678c24f499e30d3d3a78c7e3ca9e31db93278c2c4489e308b33c78c32ccb1e30bd33478c7f4c91e31dd33878c7fcca1e30a4b3078c260481e309593fb8c2b042d695f71bf389bdc6eee24f718adb955c2eee308012bb8c21b4cee31db923b8cad7cf6e30b112db8c22ccd6e30cb325b8c2f4ce6e31fd329b8c774cc6e315f321b8c7fccfae309812eb8c5e64dae36c7126b8c7db4eae31e0f2ab8d65c4cae30a6b22b8c77ecf2e325e51c60565c619d66971848d925c611367171869d945c615f661718aa3905c62d8e7470bf38c2004bce3086d3738c5ffc9ce31eff3b38c313cace31db93338cad7c8ce30b113d38c7db4b4e308b33538c32cc94e30bd33938c7f4ca4e31dd33138c57cc84e31ff33e38c2604b8e317993638c2af498e30ba904ac5d1c62c325471b3d8991c62aca447186969e1c6132a587185d69a1c6d1a2487185129c1c6544250718b08981c63afa40718ea99fec613865fb184599bec63c864fb1b8e89dec617a657b1ab688223acf63087123d8c328cf7630d092dd8c2c24d7635ab125d8c2894e76309e529d8c2654c7631d6521d8c778cfb631fcd2ed8c2004db630b3526d8c2044eb6349b12ad8c8bd4cb63098122d8c563cf36308c12cd8c2544d3631ee10bc4526c6100271b1859a946c6102261b18b12906c616227eb1845997ac617a66eb18ee993ac6130276b1846095ac63dc266b18bc491ac612a27ab18f28834bab56308013558c21b4956308a33958db0c4a5636b313158c76e4856354513e58c2c44b9630c033658c783c996308b33a58c32cca96372313258c2f4c89631fd33c58c9794b1631dd33458c33cc916315f33858c5c2ca1631ff33058c2604816316e93f98c5e64be631e593798c56a49e6315593b98c5abcae6308bd3398db8448e631da53d98c5994b6630b050eb75acc618024b3186519ccc6166a5331840898cc62b6e4331b9189f4c64bca5d318ac79b4c62f9a4d3184a89d4c6175a55318ed8994c6125a4531860d9e4c63bc659318b359a4c6134a4931842d9c4c62f1251318f70984c62f8241318f3087662fc6316472f18d2b04a0616e318636938c6194676318b91958c63e4666318461918c62e867a31955d87872b4631d8b3518c30cc94630ab31fe65c8c613f652318bfd988c62f56423184b59f0c62fd65c318f359bd42d86308d12618c30c4e86371d12a18d6f442b1d64318efa910c661d23de4bc18c328cb06317233418c2a34906317433818cb964175950318600980c63f0e403185239ff462c8e5fd18bd59bf462cd64fd184b59df46175657d1842d99f46143647d18fa09ef463cc23140ade8c3004d7a30ca325e8c2cd4e7a3081129e8c5f34c7a3095121e8c2eb4fba3092d2ee8c2234dba31de326e8c2694eba317892ae8c7b84cba31fc122e8c7984f3a3090d2ce8c5ec4d3a30a7b24e8c21ac3fd571d1843694746114661d18edc90746a8a27ed1858897b4618066ed18eb793b46116676d185e995b4619e666d18b8591b462dd21f04bd68c76c4b5a31e8d3568c563495a31d513968c24b4a5a315793168dfd443b8542d18be89f3461a5a1e8cae68c21c4d9a30b352668c2044e9a30d092a68c586cc9a317ab2268c7dacf1a31e5b2c68c5b8413b168d18fc4923463da270d19687856caa1a30cf33068c5c2c81a316e906825fd462bd25f518b3285a12dea30c0127a8dae84eea3294105d855d465eb267a0b3a8c7ac48ea324650b7c5ed463f625b518ee99ad4610664b5185e99cd461866535185d998d463ce643518f589f54617221ef0aea8c2004daa3) (ReplayFast.packedGroup 6 0x7059845194166194660598bff9016613027f998be997e6610666f998f1993e663fa67799861995e66126667998f2591e663f967b99865596e663d966b998fb692e665caa7399848e94e66110663998f1190e6618467d9985ea976663c866d9984a19366614fa759984b1956662cea659985f191666197a79998616966661226699984e692666175a7199847d946662f56619984fd906663c8e7e99866397a663c3a6e998ef193a6612fa1d52bb4cc5734ad331e5504da59a669ad24699846e9ea6681d25a998bee9aa66107a4a998aee9ca66d1925299860098a6610e242998b089f2663b425c99b38c9b26614d64c9986359d2661036549985d8992662f6244998be89e266106258998fa09a2662ca248998aa89c2661042509985e0982661a1240998b0d9fc662f565f198f2d9bc66ee324f198b9f89792ee330c6d2b8ccbdd419456719840091c663f627b19843896c6610da6b19863692c6611467319865194c6619d66319848d90c662ab67d198bad974661a766d19857d93466c7d275198f0e95466167a65198b9e914663e7a79198427964662dfe69198bd092466130271198be994466106661198f19904663fa67e1986199786612666e198bb9938663ce676198655958663d9666198fb6918663caa7a19a40c968663de26a19858492866752672198684948662c2a62198452908661a5a7c19865c97066195e6c1985d6930662bd27419844195066139a641984b7910661846781984da9606612866819865e8258a90330871380cc7e24a0330d09300cc5a94803309953ff4c5764bfd31ed937f4c59949fd31d893bf4c32a4afd30c6933f4c25bc8fd30bad3df4c32bcb7d30c2d35f4c220c97d31ef939f4c5924a7d31605061158fa6100243e986009f7a63f625de984389b7a618da4de986519d7a6166a55e98b01997a63c0645e984819e7a6ec5259e98bd09a7a61a1249e984c09c7a6161251e98be9987a6106641e98fe99fba618665ee98bb99bba63ce64ee98f789dba6f1d256e98bf599ba63fd646e98bd59eba610d65ae9865d9aba612f64ae9845d9cba614f652e99f4598ba6185a42e98b249f3a611a25ce98ac69b3a62daa4ce98ac09d3a616aa54e98b9f993a62f9a44e984a885c32f1d308712c74c2ec4d1d317b12474c2344e1d309892874c5924c1d30c2d05d6503a618027f69863697da616526f698b9493da63e5277698adb95da640d267698b7e91da63dfa7b698b0896da63b426b69934692da6173673698bcd94da62f566369843590da63ab67d6984ad975a619726d698b0a87b629ad316113ab4c7684aad359a932b4d7ea48ad368c93cb4ce304b2d30a6b34b4c7bac92d30a5b38b4c5d6ca2d30d3b30b4c5a1c82d35a293f34d39a4bcd30c333734c79ccacd14e6984009d9a610667fa8ab34c2004ccd3086d2334c31b4f4d378692d34c2bb4d4d317a12534c2604e4d317d32934c20ccc4d30a332134c78ccf8d31fd32e34c30ccd8d316332634c24cce8d317732a34c2bccc8d31f0b2234c58aceb5178698400961a610da6869a914921a6123a70698fb6941a63d9660698499901a63c667fa98bd082602bf53080137d4c21b49f530c6d3bd4c7bb4af5317a133d4c26048f5317d33dd4c20ccb7530a3335d4c78cc97531fd339d4c30cca753163331d4c24cc875317733ed4c2bccbb531f0b36d4c58ac9b531e733ad4c32acab53090b32d4c7b2c8b5316e93cd4d06a43ed959a98b0d9a6a6123649a98bd59c6a614d651a985cd986a64d1a38c0a0d4c21c4fd5342a92f54c7fdcdd53090f2754c56dced53268d2b54c7e6ccd53085b2354c29acf553166b2d54c306cd5530bb12554c5ec4e55317d12954c3424c55316892c9050aa63f627ca98438972a618da6ca98451932a6194674a9b464952a6718264a98535912a63dd678a9852d962a62eb668a9869d922a615f670a98b43942a6b45260a9a914902a63c067f29848197ca62bda6f298b2793ca6ec527729868495ca6161267298b5291ca63de27b2984ca96ca62cca6b2985b792ca6b2527329846894ca62c926329844290ca61a0a7d298616974a6145a6d298aa1934a63cf2752985d6954a612c665298441914a6139a7929865e8244ab2530bb13494c5fac92530c1b3894c5eaca253166b3094c32ec8253097b3f14c216cbc53158d3714c56649c531de90b6a5d8a62fa256298696998a61762462984c69e8a6ac4217eaad14c31b4d4530ca32514c2cf4e453173d0afe548a618da62298f0e908a612fa7c29a214970a62bfa6c298fcc930a63eb27429846c950a6132a64298ab296482885308113c14c25f4b0530be93414c32e490530ab93814c5664a05315653014c5f848053085b3fe4c20c4bf93166b37e4c306cd7414fc99f0c9df263eda57c9855e82562cf93080123e4c21b4f7936ec92de4c2604d7931d9525e4c2e54e79317952ee454f26156a63c98b5a90f26139a7dc9845e91bc2bb93091136e4c22cc9b930cb33ae4c2f4cab931fd332e4c592c8b93174b3ce4c7cacb3930a4b34e4cf104b49149c984009c7262b2a51c98b53987263d1e41c98edc9fb2610c25ec984c09bb263ba64ec985e99db2611660910ab64c2004cd93086d2364d8924f59315952d64c5a9cd59308ef2564c597ce593175f2964c7a3cc5931db92164c2c44f9933bb53d38573263c5a6cc985be933263bea74c99acc9ee82a9936e313264d40c4899308313f185e326dbc21dd2ac64c2c241a1168c984389232613f670c98efd94326e46260c9b2a4903262f567f49853597d262fa26f498f3093d262fd67749848d95d261a1267498b2885ec28e9308713da4c328cb693091b35a4c2bec9693154739a4c2eb4a6931de331a4c7f3486932a213ea4c55941a115d4984389b5262ffe4d4985849d5261a125549a2a4834faca9361490600515261a5a794985e682eb2b2930a3534a4c30d492932e550fc65c526164a51498b5e85562c29317fb20a4dc8c4fc93096b2f24c20c4dc931e6b0fa0539266ff2764998748bcd2ac931df53324c78b48c93))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x438584519f616ea0a5d8584019b61618064d8585019d6163b4655858527996163b724585af429e616182a59858bf29a6167d1a498585399c61617a651858459986163c5641858f089fa16106a0a22af42c7ec4dd0b17ff2742dbb24ed0b09112b42c22cccd0b0cb32342c2f4cf50b1fd32d42c5cccd50b15f32542c592ce50b17cb2942c7fccc50b17992142c29f4f90b40852e42dc214d90b17a12642c7d54e90b6d412a42c59d4c90b0c2d2242c3124f10b47492c42c2c84d10b1d652442c5da45c51708584009421613026085843097dc2810b1ee53f82c7914be0b0c453782c55649e0b16af3b82c75bcae0b08bd3382c5994dc2147058fb79ec162b3e5b05862f9ac163abe4b05854f9cc1613ea5305951a98c16123643058aad9f4161a765d058b439b4162a8e4d058b639d416100255058fd89941610e2450584519e416194659058b0c9a416d1924905bc3c9c416fff251058b40984163d02410586489f8162ee25e0585809b816182e4e058edc9d8165caa5605866599816159646058b659e81617a65a058fe99a81618664a058bf99c81615e652058f85988163be6420586559f0162dd25c058bcc9b016e2924c0584b19d0162d265405a3a4990163bc6440586969e0161a12580584d29a016132a48058ed29c0162cca5005868b98016188a400584a182c12fff368f933fc57fe610026ff9843693fe63b2a77f985ca95fe62f2a53c8b3fcc20048ff31fb13dfcde7e4b7f30a8135fcc2d8497f3157139fcc309ca7f31db931fccb95487f30ccb3efcc2b2cbbf30bd336fcc7f4c9bf308b33afcc792cabf31f4b32fcc78448bf317d52d245e7e68df259f984009a7e610da49f98eca9c7e6172a51f98bca987e62d1e41f98edc9fbe6bb925ef98f649bbe67d1a4ef98b399dbe63fa656f98f2599be63e965a48a37cd63e4f5f30bd32d7cc22ccd5f316ab257cdf3e4e5f33e8d297cc79ccc5f30c33217cc5b2c5ca97cf98488973e62c226cf98edc933e6102a74f98672953e613ca64f985f2913e63b4278f98430955a2b1f30ccb172a5a3e6100248f98fd89c3e610da50f98451983e62c5240f984949fde6178e5f7984db9bde63b724f79a8bc9dde62faa5779acbc99de617a6477985399ede62c965b798f959ade67d1a4b7984889cde6196653798fe998de63fe643798f2c9f5e6e2925d7984ac9b5e61a4a4d7984b19d5e6117a55798f78995e62bfa457985169e5e63f7a1674acbcc22ccd2f317f324bcc2444e2f315e50f2c545e63f6261798451905e63c227e7994c0979e611666e798659939e617a676798fe9959e63e56667984d5919e63fe67a7998f2969e63cb26a79b8a4929e612b272798512949e63eca62798692909e612c67c79845e971e6132a6c798f78931e62bfa74798b32951e6145a64798fde911e67d420876bc3cc31b4b0f30ca3343cd3ee490f31e1d383cc25f4a0f315fd303cc76f480f31de33fdcc9b04bf731d6537dcc32b4b6714fb986519dee62b7a57b98b3499ee62bfa47b98ebe9eee63bc65bb98f529aee6132a4bb9859c8ad82e7730ca329dcc586cc7730b1b21dcc5eacfb73096b2edcc321cdb730b47235c536e6180275b98636956e6194665b98635916e63bf679b98503966e63e8269b98f0e926e6183271b9856a946e612fa61b98f5c906e63eba7eb98ead97ae616b66eb98b6193ae62f5676b9843595ae6190e66b984a391ae6682a15fcbd5cc21b4b57308a3355cc22cc95730cb3395cc2acca5730bd3315cc7f4c85730c333e5cc332cb9731f2b365cc272c99730d2b3a5cc7db4a9732e55325cc5ea4897308833c5cc2674b173581906115a2e612860962a45cc2004e173086d285cdd4e4c1730bd3205cc774cfe730ccb2f9cc2604de734b390fb653ce6713238c0bb9cda3244bc957398bd099ce63eaa47398f2a9ece65caa54c0ad9cc5b0c3aa56b39a790856da96731fff399cc5e84a6731f55319cc7954867316113e9cc2accba730c33369cc762c9a73154b2ca45d4e6180255398636994e61166453986859e4e6189659398ea59a4e63c5649398b559c4e6f0b25139842a984e614aa41398f2f9f8e63ebe5e398b209b8e63d1e4e3986629d8e6100256398436998e61146463986519e8e62c225a398ed09a8e62f424a3984c09c8e62fa652398419988e6146642398f199f0e63fa65c3986199b0e62c664c3984999d0e615e654398f85990e63c9644398fe59e0e61956583984859a0e63d9648398b749c0e63eda50398f2a980e6e5b24039846e9ff66107a5fd9866f9bf66d3b24fd985359df663dd657d98bad99f661a7647d9857d9ef662a8e5bd984639af66acb24bd986119cf66160653d9844e98f662e0643d984419f766133e5dd984da9b76612c64dd98f179d7667dde55d984e6997662d2645d984529e7663dfa59d985498778ad3b317ff24ecc206ce3b31d7b28ecc2ec4c3b308d120ecc30c4fdb317af2f6cc2214ddb30d05276cc790cedb309432b6cc79e4cdb3168d236cc29f4f5b308832d6cc30b4d5b31675256cc2f543c4572d9beac94b6619be62d9b9ac90b6689b27cd985359736610366cd9862393366176274d98b919536611a264d98f218221289b3091b3c6cc34ecb1b31687346cd836491b30d2d386cdd8a4a1b3174323a45836610e240d9ac909fd664d825f5986849bd662b124f598ede9dd662d12575984ca99d662bfa47598bd89ed662e725b59860d9ad662b324b598b358216ae6b3097929acc5ebcc6b36e2121acc30c450d97d5984389756610da6d598fff935665caa7559a12c9556614d665598f7591566123679598bad965661a766959857d925662a8e7159ab2c9456618466159844e905662e067e5984da97966139a6e598ee693966175a7659858489342acb308a3332cc20448cb31e433d2cdd8a4b4b326c1352cc5f8494b30be3392cd8b04a4b30963312cc250c2f5d4259840d9f1663f365c598bd89b1663b324c598ac89d166195254598634991663c5e44598441857e2f0b30cc5334c561661002685984369216618da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d71354acb004952b0bd3394ad65e4a52b0ca9314ad95c4852b091b3e4addce4b92b72150ecc5b25611464c95a3a49d256175a54958b4999256139a449584b19e2562d7a09b4ac4ac5ffcd12b4b15244adac54e12b16a7284ac5d9cc12b68c9204addce4fe2b58152f8ace304de2b59a9278ac7b9cee2b0a6b2b8adc854ce2b1547238ac5664f62b6e312d8ac77a4a0616b15b71299f12962b0871398ac31b4a62b0ca3318ac5ffc862b1fff3e8ac2a5cba2b0a57368ac2d5c9a2b68c93a8addce4aa2b38c1328ad66a48a2b0a6b3c8ac7bacb22b169b348ac296c922b175b388ac34eca22b1687308ac551c822b52293f0adc854bc2b1d99370ac56649c2b179d3b0ac57f4ac2b1d7d330ac5ce48c2b1f393d0ac778cb42b0995350ade224942b09a506845c8561802521584389885617364215842d9f0562f565c158b359b05617564c15860d9d056dea254158bd8990562fa2441584188f662f02b0d3b346056056100268158fd892056150270158eb09405616c2601584b39005611ce7fe58b3897f962ae27be4b7f2c2f4c9fcb1fd33bf2d6794afcb0a4b33f2c7b548fcb5c2112475ef96d1925be59c609af96d24a4be585359cf96184e53e58f7598f9614b643e58bad9f7961a765de58b439b7963b724de5ab729d7963b4255e5a91499796123a79e4a2f2c332c3ed979e5a4f293392b3cb164b34f2c5d2cb49149e584369c7963ffe51e58aea987963eda41e586659fb9617a65ee58bf99bb9618964ee58ea59db96e292308eab72c7844cdcb08b32372c32ccf5cb2a8f2d72c2f4cd5cb1fd32572c592ce5cb174b2972c7fccc5cb5a492172dc524f9cb1ed51247573962f626ce584188a36299cb086d3a72c5ffca9cb1f6d3272c2b2c89cb1fd33c72c792cb1cb1f4b3472c7f2c91cb08753872c31d4a1cb5a493072c28b414f940e58ebe9fd963aca16b8afb2dd894decb6b2527b2c21b4eecb08a32bb2d1594cecb080323b2c300cf6cb0a032db2c218cd6cb1da325b2dd494e6cb38c129b2da494c6cb0a6b21b2c296cfacb175b2eb2c7e64dacb5e8526b2c3054eacb17e52ab2cfa34cacb350d061151596894a7965b2329659688ca4964b4b2d7084611d496584009c59610da5165863698596d19241659c609f996d24a5e6585359b99614b64e658bad9d996dd9256658fcc99996cf8a46659dda9e99698ca5a6585009a996c4924a6586229c9963eda5265844798996123a42658b329f1962bd25c658f0e9b19612fa0cb8a632c2004e8cb086d2a32d329413016465862c9019288cb3e8d3c32c29ccb0cb1e733432c2f4c90cb0c333832c22cca0cb08333032d9f143c21406584369fe9671825fa585359be9612364fa5aed29de962bca57a59f4699e9614e647a58f399ee9612e65ba585e99ae9618664ba58b199ce962fe653a58b6598e9617e643a58bcc9f6964f0a1558aed2dbb24db4b080126d2c7ec4eb4b08712ad2c228ccb4b091122d2c22ccf34b0cb32cd2c2f4cd34b1fd324d2c56cce34b0a7328d2c2dccc34b15f320d2c332cfd4b1f2b2f52c7fccdd4b17992752dc524ed4b09632b52c5a4ccd4b47492352c30b4f54b0d2d2d52c3424d54b0b092552c7bc4e54b0a652952c5924c54b6ca52152c2604f94b09d12e52c3114e9496ca5843693296ae721f6cba52c2004a94b0a013252c2184ad9144a584369e296114658a58b1e9a2963c7a48a5849e9c2961a7a50a5b492982963f1e40a5b7129fc96d70a5f25b3e29bc9617a64f2585399dc962c9657259f4699c9618ea4725b3289ec963eaa5b258f7295b22d64b1db92592c2ee4e64b1fe52992c2054c64b0ce52192c2794fa4b0be52e92dd494da4b55252692da4943f1d7525b4928293aaa4b48b93292c20048a4b0a013c92c2184b24b56c93492da324924b38c13892c29aca24b155b3092c34ec824b16873f12c551cbc4b16c73c3c5b8963ba64e25be12820caec4b0b352b12c2044cc4b68c92312ce304f44b0a6b2d12c7eecd44b16872512c551ce44b0bf51b165489610b662259d9085ec2844b17ab05d55f09617a65c2586199b09611664c258f399d0967d1a0910aa12c7b2cc84b3bb52212c24ccf04b1e3333e2560963ffe68258f7a9209613ea70259ef28277aa04b68a13012d1c14b789402585d89ff1613821db0afe2d4644df8b161527e2c7594ef8b3a932be2c2bf4e77167c5840091f162f427bc5843082602b78b1fb135e2c228c978b17ff39e2c5864a78b68c931e2cc2fc878b38c13ee2c7bd4bb8b0a6b36e2c246c9b8b0a5b3ae2c556cab8b175b32e2c34ec8b8b16873ce2c551cb38b08c734e2c5b1c938b787938e2c7e64a38b5cc530e2c7d34838b08cd3f62c3334bd8b0cf73762c2afc9d8b0bbf3b62c5e8cad8b16df3362cb9548d8b0ccb3d62c2b2cb58b0bd33562c7f4c958b0c4b3962c792ca58b1fcb3162c2ad4858b0a7d3e62c27543f695cc5a6629b31619ba78c4a662c2f9ce98b0a772a62c77dcc98b0a0f2262da3e416ed78c58fd89631610e268c584369231618da70c5845194316194660c5a2a290316138a7f4585e297d16103e6f45868f93d16191e77458fb695d163b726745866591d1617a67b458bf996d162ab26b45845e92d162bfa734584be94d163afa63458f0e90d168e927d458ef1975161a5a6d458b56935161a12754584d295516152665458fc1827ba8a8b08013ca2c21b4b28b664534a2c265c928b15df38a2c263ca28b17df30a2c569c828b1f6d3f22c76e4bc8b1ecb3722ceed49c8b09333b22c5e84ac8b0861133c59916d48a4645b9229e91612ce5a45847399fe2d48b1e572522c7d5cea0972458fd89491610da62458451909163ffe7c45b1c2971163cda6c458b1e931163c7a7445849e951161a7a644585d1911163f1e78458edc96116d70a684585e99211614e6704585b9941162c9660458ba5901163e567f859f4697e1614ea6f85863a93e16122277858b1695e1618926785852491e1613aa7b85865996e166e3266a0b5c2c22cc970b17f339c2c2444a70b15e50aac58e1610da) (ReplayFast.packedGroup 6 0x5fd52a865f4362f5617eaae86c7bc4da1b0a732686c2f4cea1b08b3326a55436941a650d85c691436bc1a790db8869643614d6690d8b639243695ea67f4b886c5ffca21b0c473086d5384821b1f233f06c760c1a7d5e0d96069b8362c364e0d848d9d8361636560d8bd59983614d6460d84b59e8363f0e5a0d8efd9a836168e6e30a506debd4e41b780d2906cb034c41b161b2106c246cf81b0b1b2e06c5eacd81b0a6b2606c25ace81b1f872a06c77ecc81b0b472206ce0b4dc61780d860096036a7ea680d8ada92036705a700dbf3894036cfea600d85359003618d67ff58fcd97fd6baa26ff5aa7093fd63e8277f58b3495fd63bd21e98b3fac2cd48feb08113dfac246cb7eb1fbb35fac2bec97eb154739fac5fd4a6e953f58bff98fd617be43f59c169f7d6cdea5df5a6fa9b7d613aa54f4a6fac3004ebeb0c6d2afac30d4cbeb7e7122fadbbd4f3eb0a6b2cfac31acd3eb1f9b24fac311ce3eb5d5128fac7d04c3eb1f2320fac77a4fdeb1e992f7ac7e74a9c16ef5859a93bd63d7676f585dd95bd61a6a4f74b37ad15048deb39bf0f1a5ebd63b165af586199abd6156664d4a57ac78b4e5eb4749297ac7df4c5eb1d653f4850bd610527cf585a6973d671826cf58535933d62a8e74f5b46495322a9eb17ff327ada3d489eb1e553c7add584b1eb40510f6e5a3d610da48f5861a9c3d6131650f58ac5983d617a640f58fe99fdd62f165f7586659bdd61496298ca7bac5d54eeeb7e712bbad1dd4ceeb1e2d23a451dd619467b758ab196dd63efa6b75859692dd64d8273758ef085bd2a6eb087131badd5d4194543758bff9f5d63ffe5d759ea29b5d68cea097ea6bac216c2b3175758fd6955d62f5a65759d9f915d62aca79758eb28f402b2eb17eb34bac286c92eb17ab38bac25aca2eb09fb30bac791c82eb164737185f9d63c6a5e75b4b0858d2dceb0c6b273ad41d4d32976758fdd959d62d0e66758aa3989d28ceb1fff3d3ac574cb4eb1ed305bf5a9d610e24a7586519c9d6159a52758b6682eb2c4eb0ca3213ac7ffcf8eb0b352e3ac2044d8eb1fef263ac32fce8eb0bf52a3ad0944c8eb0bfd223ac5ff4f0eb097d2c3ac75f4d0eb38b91721521d63ffe70758f2682dfaa0eb39410600581d62f1a3a8ea03acc7942c457fb5860097ed610da6fb58b1093ed63e8277b58ae095ed64ea267b5b02891ed62bd27bb5848e96ed63f5e6bb58b6892ed62d6273b59bdc82ecaa76b080131dac3004876b08113edac22ccbb6b0ab336dac2f4c9b6b0c333adac774cab6b0cf332dac782c8b6b0ccb3cdac7eccb36b098134dac22c4936b08c138dac5e44a36b096130dac79e4836b1de93f5ac3284bd6b1e99375ad5ad49d6b54e13b5ac2bfcb56956b5863699ad63f3a46b584b49ead63e4609aead5ac21b4d56b0c6d255ac7db4e56b16e9295ada984c56b091d215ad5384f96b1e1d2e5ac5dbcd96b097d265ac570c3eb974b58fd9952d618e664b58619912d6126678b58559962d62e5668b58688922d6102a0a22b85ac2004a16b086d305ac228c816b0c353f9ac2554be6b0981379ac5f4c9e6b1e333b9ac7f4cae6b0933339ac792c8e6b1ecb3d9acb954b66b1e3d359ac24f418e94b3586009ccd62c4253358faa98cd63e8243358ae09f4d64ea25d358bb49b4d62bd24d35bc9a9d4d62da255358f37994d63ade4535954799352f26b16b12c9ac2c84d26b0bb3249ac2f4c2e6571358ab29a222a26b0801309ac7ec4826b098b3f1ac2e2cbc6b0bd3371ac58cc9c6b1dd33b1ac29ccac6b0873331ac26048c6b1ef13d1ac76443d615a358f919a8d62e464a3586009c8d618da5235859a988d610224235ba6a9f0d63b065c3584be9b0d616ba4c35b0289d0d62bfa54358ae0990d62f7a44358bac9e0d612c258358b9082ae2d06b0801241ac78d4e06b265f20a0540d63f6260358b78900d6106e7fd58ae49d082bfab64d537eacfa349fab366904595df5610da57d5847399f565f7264d4a3eac7d645c517bd5a01283002b7ab0b3535eac5fac97ab0b7b39eac23eca7ab1f8731eac76c487ab0bad3eeac7c8cbbab160d04165b75614b64dd58bad9d7561a7655d58b4394b52cbab0ca322eac5facf3ab1fdb2ceac7e1cd3ab1db124eac7c8ce3ab0bf928eac5c4c2b4961d5b36a90756132a7ed5849d97b562e766ed5843593b5612d676d593b295b563df60bacb36ac21c48dab0ca33d6ac324cb5ab09a5356ac2eb495ab2dc106845cb56154a0994a96ac75f4c5ab1d65216ad0394f9ab15fd2e6acc1a413296cd58f91933562e260994ba6ac31b4a9ab1dfb1c56593563c2244d58ff285842f1ab1e4d2c6ac7ffcd1ab0a4d0b1f523562ffe70d58fff94356166a60d5840890356f6aa7f5584bf97d5610be6f558bc793d56d32a7755853595d563f76675585fa91d56ee724250bdaac5ffcb6ab4b1535aad8d5496ab08ef39aac787ca6ab7955064758d56a4aa4355b6aa9f5562d4e48b8aeaac2f8c12c56d55b4ca9355614d67555848d9555615f66555b4aa91556184e7955b464965564bca6924b4aac7ec492ab087138aad9f14a2ab17d330aac20cc82ab1fd33f2ac30ccbcab1773372ac79cc9cab1ef13b2ac7e24acab0d09332ade3a48cab17eb3d2ac306cb4ab17ab352ac59ac94ab0bab392ac27ec9b2952558600989563f6242558bff9f1562ece5c558aaf9b156189e4c5598609d156106654558619991563ce644558f789e1563f125855b7ca9a15614d6485586359c1561036505585d8981562f62405584189fe563e825f958aa8834fadf2b087127cac2cd4ef2b08112bcac246ccf2b1fbb23cac2becf72b26c12dcac3424d72b17f5151c52e56134a0994b9cac2ec4a72b723131cac5fac872b0c1b3ecac5eacbb2b166b36cac2eac9b2b085b28ca5d65618da559592f2996569f721e1ca2cac7ffcf32b16672ccac295cd62969958635926563f3671958efd94656180261958636906564bca22ccbf4ac7ec4bd2b08a3374ac5ffc9d2b58953b4ac2f14ad2b1727334ac2c5c8d2b08ef3d4ac787cb52b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa73360ec57cc983b59e53a0ec75cca83b08f3320ec7fcc883b1ef13c0ec24f4b03b0b09340ec5e64903b7fed380ec563ca03b602d300ec29ac803b091b35f65ffb610da5fed8edc9bfb6590a4fed86929dfb63cb257ed864e99fb6116a47ed84349efb617220c88adf6cd2641a216bedad768342297db09cd05d65cfb6100253ed8fd898fb63e2243ed84489f7b619225ded85809b7b6132e4ded84fa9d7b693da55ed8630997b6e3da45ed84589e7b6182e59ed8fd99a7b63b722d18a4f6d73d42bcd71edb492947b6c18261ed8af3907b61a2e7eed845897bb617666eed8fd993bb617a676ed861995bb6156666ed858891bb619ca50d0bd76d6484b5db0d2d3db65abb619464aed8aa39cbb62d8e52eda5b68778ac5db15ad2176cb034f9db091b2e76cb4b4d9db0a6b2676c77ec4bc974ed8636953b6114664ed8651913b62c9278ed8516963b612c668ed85f1923b63bc670ed8ebe943b63aa660ed8b61903b62bfa7f6d8ade87872bedb280f37b6c55e4fea14f6db2c88328aeedb16492bb6c28b4e4d9676d841491db6468e0c36bdb6c5b1cb6db474935b6c759496db17431a7a5cdb6122a536d858a98db6112a436d8fe49f5b610525d6d91a39b5b63d5a4d6d8eeb9d5b63bce556d9606995b6107a456d968988c1af2db08712cb6c5924d2db0c2d24b6c333ce2db466d3016545b610e2616d8651905b612367e6d844d979b62a8e6e6da136939b6dbaa766d8684959b62d5a666dab288778a8cdb0a6b3d36c246cb4db0afb3536c342494db17cd05d65c9b62dd2526d8aa182212c4db602d0ac7509b6dbaa4748be36c328cb8db0c873636c2a1c98db1e873a36c5eaca8db086b3236c59ac88db1e473c36c5decb0db0b3b3436c5bec90db678d0ef15c1b62b7a54e0a836c21c4c0db17c92036cd48492a17fadb82897eb69cc20922b7d6c78dc9f5b4bad05eb5deb6190e57ad854399eb62f5647ad84359eeb65b1e5bad84ad9aeb62b7a34f8a5d6c77d4e75b0b7d1a2f54eb62ffe63ad8fff90eb63dfe7dad84ff976b62ece6dad8fb3936b616ae75ad8bab956b6181e65ad8f0f916b6123e79ad84af966b62abe69ad8adf926b63b7e71ad8bbf946b63efe61ad84bf906b62bfe7ead856297ab610026ead8bff93ab6ad9a76ad84dc95ab6152a66ad9dda91ab6d49a7aad84c096ab6705a6aadab9692ab618f272ad862794ab6fb9a62ad8ada90ab6c9aa7cad8659972b63fa66cad8525932b610da74ad8bff952b6166a64ad8408912b618f278adaca6962b6189e68ad84fd922b612aa70ad8bd5942b62f7660ad847d902b63eda7f2d8bfa97cb6157a6f2d8fd693cb6139a09b4bb96da9341301572d840099cb62ffe472d8b0c9ecb63f725b2d863c9acb63b9e4b2d86279ccb6d49a532d84c098cb6fb9a432db26a9f4b611665d2d86599b4b617a64d2d8fe99d4b614e6552d85b9994b619e6452d84059e4b63e56592d84d59a4b63fe6492d85259c4b67d1a512dbab0984b63f62412d84369f8b611465e2da2169b8b63de24e2d84329d8b6b85a562d84b1998b610fa462d85169e8b62c725a2d8b249a8b63eda4a2d8f749c8b6157a522d85d4988b6120a422d8eac9f0b63bca0852ae16c21b4d85b16bd2616c2c94e85b1d592a16c2ea43ed9642d849682eb2885b08a33c16c5ffcb05b0d3f3416d80b4905b0a6b3816d7f34a05b169333e6580b618da402daa709ff3611da74d4afe6c328cdf9b091b27e6c2becef9b15472be6d75243bc567cd84b191f362b9a7894bde6c21b4b79b08a335e6c21f4979b096339e6c7db4a79b0cbd31e6c2c94879b1f1d0eac5f73610da5dcd84aa9b736a39a4dcd85889d7367d1a55cd85399973612e645cd85e99e7362c6659cd86259a736109649cd91469c7364f0a16b4a8e6c22ccc39b0ab320e6d6334fd9b0bd32f66c30ccdd9b1e8b2766c762ced9b08d5051a55b36100266cd8bff91b36ef1a7acd8ee796b362b726acdb52692b36130272cd9c1694b36819a62cd960690b362c367ccd848d9733616366ccd8bd59333614d674cd84b5953363f0e64cd8efd91336168e78cdaca69b8c2b19b086d3466c22cc919b0cb33866c2f4ca19b1fd33066c5e2cdee940cdb1a69fd362b6a6f4cafa6c2b443de16f4d8bff93d36166a774d840895d36969a674daca691d3613f67b4d8bd596d362f766b4d847d9e932969b17ff39a6c2cd4a69b08113b2658d362ffe434d85ef9f53612aa5d4d945c9b536139a4d4db8a69d536b29a554db886995363c5a454d85359e53615f60bacaca6c31b4d29b1fdd24a6c77743c39714d84fd945362f56614d847d905363c5a0bacbf26c7c8cbc9b17233726c260c9c9b1f430ef15d936e21a564d8535999363f76464d857d9e9362fea5a4d9f77834fad49b1dd32526c20cce49b0bd32926c30ccc49b08b32126c79ccf89b3e8d05885713611ca6c4d848c93136568a2e60ba26d0b441a11544d84519913612aa444d851a9e136e09a584d851c9a13610fa484d85da95982e09b1fb12826ca2e4c09b228d2026cc9e4ff1b16c12fc6c7c2410a16f8d843693e367c521f18bbc6c2f64ab19578da1c083442cf1b0ca323c6c2cd4f71b1d652dc6c294cd71b0b4325c6c2654e71b0bad29c6dd354c71b16a5041650e36166a7d8d8b5d976362b766d8d869a85bd29b1b09e93ac6c8fa41631558d8636996362c32458da1869e6363fba598d8eee9a6363c3a498d84fd9c6362bf6518d8efd986362ff6418d8bd59fa3610d65e8d85359ba3612d64e8d8f1d9da3611f6568d85ad99a36158e468d848d9ea3614b65a8d8aa39aa363cd64a8d96069ca36705a528d840098a361802428d8bff9f236a6ea5c8db3fa9b236bfaa4c8da3869d236189e548d8fcc992363b72448d85889e2361166588d86599a23617a6488d8fe99c2363ba6508d8f95982361496408d84c09fc3611825f0d84aa9bc363e824f0db64a9dc363bd2570d8af099c362aea0ab8a386d6c34f61b1d6533ba56c3619466b0d84ca92c363d4a730d8ef194c36440a630d85969fa42861b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bfd8afe96ff64ea26bfd8ede92ff615b27814b9fec328ca7fb0b9b31fec7e6c87fb17ab3efec29acbbfb1d5b36fec27ec9bfb1e473afec5a1c83f955fd8651997f6d32a45fd85359e7f62eb659fd8b439a7f62a8e49fdbd7e9c7f6173651fd8bd5987f613f641fda0be9fbf612fa5efd85f49bbf62bfa4efd8ede9dbf64d8256fdbc0a99bf63bc646fd8ab291f52f5fb0c012d7ec5664d5fb1d99257eca334e5fb1de9297ec29a4c5fb17fb217ec7d04f9fb096b0f35573f6eb7a6cfd8afa933f6d24a74fd84eb953f6d07a64fd8ed0913f6106e78fd869b963f62bce68fd8ae3923f6146e70fd855b943f63e6e60fd8f1b903f63d6e7f7db41e97df6ccfa6f7dafea93df61002777d860095df694fa677d8faa91df69cfa7b7da72896df614d66b7d8f6a92df62eb6737d869d94df62a8e637da89290df6c2c27d7d8bfd975f613026d7d84b5935f61182757d8f35955f680c2657d8fa0915f62e42797db160965f63fae697d9fe6925f61166717dbd5c945f617a6617d8f958c79282fb155b3f3ec34ecbcfb1687373ec551ceb294e7d86359d9f619b6567d8bed9a9f2ccfb0c45233ec7914f4fb1fd72d3eca03c2fad6a7dbc3e929f62c22727d8459949f61566627d85e9909f618667c7d8665971f63b166c7da8c0821b298fb08013a3ec774ca8fb0ccb323ec260488fb2e553a605e1f61002587d86009a1f63eaa487da7289c1f6baa2507d8f6a981f680c2407d8fa09fef616f25fbd8f909bef62af24fbdbfa89def63fae57bda6f099ef617a647bd8ee99eef63e565bbd84c09aef663ca4bbdbd5c8ff32e77b0bc329deda6f4c77b75bd21ded76f4fb7b5cf5285e576f63ffe6dbd8b9b936f6b37a7674badec7ffcab7b68a132dec2df48b7b46bd3cdec5cdcb37b0a6b373a5a6f6126249bda85e9c6f6f97a51bd85be986f68d7a41bd85359faf63bf65ebd86239baf6a9c24ebdb7189daf62b7a56bd8f2399af64a9215fca35ec328cf57b16872d5ec551cd57b15fd255ec76f4e57b1de3295ec9b04c57b1de136ea50af614d21f40be5ec2cd4b97b0811365edd9d4997b0a6b3a5ec77eca97b0c47325ed5384897b6e313c5ec791cb17b17ab345ec5eec917b0c87385ec2fd446e950bdb9c8982f6d07a40bd8ed0974f2fe7b16692f4857cf611826f3d84aa93cf62f22773d8b6095cf6195245a0b39ec20048e7b08b33d9ec2accb67b0bd3359ec30cc967b1dd3399ec7ecca67b280d04c058cf6b7da1fb0a19ec7894fa7b0b9133a8574f618026d3db060934f6d8ba753daaee954f6807a653d8535914f61a76793dbdb6964f6f5da693d8616924f61a5a713d8f60944f64d82613da2d0904f63d4a7e3d8634978f6132a6e3d8ed2938f6126e763d8ae4958f6f07a663d8fbb918f6e7da7a3d8fd8968f6187e6a3da11e928f619e2723d8fd8948f6bdba623d8ab8908f6a06a7c3daf6e970f615be6c3d8437930f67f9a743d8568950f62c92643d8459910f617a60b72bc1ec2114b07b164504175a0f6d8ba483d8acc9c0f63b32503d8ef4980f614d2200ea01ec3004ffbb0c6d2feec77ecdfbb0c4727eeda654efbb54e12beec7c8ccfbb172323eedb8c4f7bb1f9d2deec56f4d7bb1e8325eec791ce7bb275129eedf1b4c7bb17ab21eec77a4fbbb15fd2eeec796cdbbb200f26eec34e4ebbb1ec104ec55776c05a65dd853591776118e79ddbb3096776f6da69dd8696927762d5a71dd9360947763d4a61dd8ede9077613060a92bf6ec77a42fc15edd84009bb763f624edd84989db7618c256ddb5ce99b762bea46ddb66e9eb7615025add85b09ab7612ce4add8b389cb76c9aa52dd865998b763fa642dd85259f376efaa5cdd8f2a91f92d9bb0ca3266ed5d74e9bb1e9f2a6ed80b4c9bb0a6b226ec556cf1bb0d3b2c6ec5a1cd1bb1547246ec5b1ce1bb7b6d286ede1e4c1bb092d206ec27ecfebb1de32faec5eacdebb098327aec7e1c3e45775d8f8482ad2aebb695d33aec20048ebb1fb13daedb174b6bb64d535aec22cc96bb0cb339aec2f4ca6bb1fd331aec774c86bb0a733eaec2cccbabb098136aec7bc49abb08c13aaec2554aabb1d9132aec803c8abb16c13caec77a4b2bb0ca90f4c5a5761802495d8b109c576401e515d853498576d8ba415d8ecc9f9764ea25e5d8f609b976f5da4e5d85359d9763bf6565d862399976c0a2465d8f919e9762e465a5db7189a9762b7a4a5d8f419c9763c8e525dbe36989762f56425d8afe9f1763cb65c5d869c82762d8bb0b9b262ec5e6ce8bb1f9b2a2ec5eacc8bb086b222ec29acf0bb09fb2c2ec791cd0bb0cc7242ec256ce0bb0d3b282ec5a1cf0f1605d846491d2280bb08013fcec7ec4bf3b08b337cec2acc9f3b0bd33bcec30ccaf3b1dd333cec29cc8f3b1fb33dcec2604b73b56a10f785ae7610024b9d84369ce762ffe539d8afa98e76d33a439d8eca9f676172a5d9d8b369b6762d1e4d9d8edc9d6761622559d8559996761866459d8ec59e6763b96599d8f6e828d2d33b409d24cec21b4e33b769d28cec577cc33b17df20cec263cfd3b1db92f4ec2c44dd3b3bb5274ec9e145909769d840095a763f62669d843691a7611467a9d8bff96a76fe3a6a9dab0e92a761406729d853694a76149e629d8edc90a7616227c9d9c079727611666c9d85599327617a6749d8619952763ba6649d8539912763b96789d84c0962763de2689d8f6e9227612aa709d869294276146a609d8baa9d242813b08e73f8ec2004be3b1fb1378ec21b49e3b7d1d3b8ec2d84ae3b0967338ec309c8e3b64d53d8ec22ccb63b0cb3358ec2f4c963b1fd3398ec332ca63b0a4b318ec7db4863b1e5516fc5f4763f625d1db48e9b4763b724d1d86889d4761166551d85e99947614e6451d8f789e4761a4a591dad0895142d23b1fb1248ec21c4e23b626d288ec29acc23b091b208ededb4fc3b0d2d2f0ec3424dc3b0b092e8653876136a761d845e82a4aac3b0801330ec7ec48c3b08713d0ec21b4b43b08a3350ec2804943b1f55390ed9354a43b08b3310ec32cc843b0bd33e0ec7f4cb83b) (ReplayFast.packedGroup 6 0x4ee3868b9db8e108a56e3845899b8ef5c646e38bc69ce0af5c7258d2d71dcef42dad6ae3a81a92b8ed9c672e38acf94b8e157e62e385df90b8ec0ea7ce3ad019738ee77a0c7eb671d428ca9c54ce385689c80ae9c70b7d235e5538ee0a264e3bc319138e171a78e38bc69638e804668e3b9de9238e3bfe70e3b8319438ed8c660e38bb79038ed2c67f63aeb197d8e11a26f63856893d8e9a1a7763840095d8e180267638fd891d8e10e27b638ee996d8e14e66b6384c092d8e3de27363846094d8e16126363900790d8e1a127d638b909c4d2bac7161136b1c22cc9ac7405d3ab1c2f4caac717a532b1c2dcc8ac70cf33cb1c5c2cb2c70a2b3bb65a58e180249638fd89c58e2c4251638faa9858e2da241638fa09f98e14d25e638f609b98e3d324e63ac909d98e2ed256638fc49998e2aca466386969e98e16425a6384ca9a98e175a4a638f999c98e144a526384529898e139a42638fe99f18e135e5c6393eb93582d8c70c012631c2044e8c75f6d2a31d8b04c8c70a312231c7c842fc17863add19618e88866863841f9218ec0c6706384229418e2c8a6a02b031c300480c751a33fd1c5884bf471f5537d1c7d049f470a693bd1c7a64af47176933d1c57a48f4779353dd1c5b442edd5ba386009ae8e10da4ba38ea29ce8ee34653a38aef98e8e2fbe43a3b2619f68e2c425da38fa09b68e14d24da38f4c9d68e2bd255a38fd79968e2da245a38b589e68e176659a395079a68e17a649a38f2a91792e3474b3528d1d068cc3472d0f2e515068e10027ea3860097a8e6a1e6ea385e993a8e3ba676a384c095a8e2c2266a3846091a8e15667aa3900796a8e18666aa38ef492a8e3e4272a38fd994a8edb4262a3afb690a8e3d627ca38bc8820bab94708013651c7ec499471dd33a51c29cca94709813251c584489470ab33c51c30ccb1471fb33451c5ac491471eb13851c2b44fca150a384009828e3f6240a384369fc8e3ffe5f238eca9bc8e172a4f238bca9648aee4708012b91c7ec4ce47086d2391c7ffcf64777fd2d91c29acd6470c6b2591c2dace6470cdb2991c5f6cc6471ffb2191c281cfa470c472e91d088cda471d952691c2e54ea4717952a91c2a9cca470c972291c7dbcf247159f2c91c7e7cd24762232491c7514e247178d2891c30d4c247098b2091c562cfc470b8b2f11c2f4cdc471fd32711c58ccec470a732b11c292ccc4708732311c5ac4f4471eb12d11c2344d4475f6d2511c2ebce4470ad12911ddd743de16223a2218237a84471fff3e11dc30cb8476fc33611d008c984744233a11da08ca84708bf3211de30c2dbd44238fff9e08e2cce5823bc618569ad04757c32411c7514e04708452811c5914c04772c338305008e171a7fc38bc697f0ee77a4ba0b7e1c7ffc9f870a573be1de30c132d57c3860099f0ee84247c3b5619ef0e2c425bc38fa09af0e14d24bc38ee09cf0e3d3253c3b02898f0e2bd243c38ade9f70e18ba5dc385819b70ecd864dc3a2e19d70ef18655c38aef9970e2fbe7fb4a2e1c7ffcf387167f2ce1c55fcd387166f24e1c5b44e38716b128e1c2eccc3870c7320e1c2f4cfd8709332f61c332cdd871f2b2761c5caced872e552b61cc7943c4566c38fff91b0ee5867ac385bf96b0e3b06163eb561d730c958762c33961de30ca5874443041f58b0e3ffe42c385bf9f30ebac269bcae61c7ffcd98764c32661de30ce987167f2a61c55fc9ca164c38aef9130e2fbe4e50bc61c3004b1870b353461c2df491871df531015c30e10da50c384519830e3ffe40c3b1219fd0e97065f438b1e9bd0e127a4f4384b39dd0e3cae57438b3f99d0ea48647438ea29ed0e2f1a5b43ad189ad0e966a4b43b9219cd0e7f9a5343845998d0e1966434385599f50e17a65d438fe99b50e18664d438ee99d50e14965543b41a9950e13aa16b4a2a1c2004f2871fb12ca1dd90cd2870bd324a1c774ce2870a7328a1c2604c2871ef120a1c2554fc871d912f21c5ad4dc871eb12721c8d94149576438fd89590e3ffe664385d99190e18967a438ea59690e3d626a438f5a9290e3e121dccb921dc2d42c695243a22182bfac487086d2121c228cf8871fff2e21c200cd8870c032621c280ce887157f2a21de10cc8871dff2221c5934d37978438ea29610e2f1a6843a59a9210edca27043ab019410e3ade6043bbc19010e1a227f83bdc897e0e102a6f83b3d093e0e5eb20a22bbc1c22ccaf070ab333c1c2f4c8f070c333dc1d9e84b7070d2b35c1c5b9414454b83b03a9b60ae7070bb329c1c21ccc7070bd321c1c58ccfb070ccb2ec1c2e2c721d6d838fff9360e86c2758386009560ee77a6583863f9160e3dce7983844f9660e2dae6983ab019260e2ede718384229460eed0661838b109060e3e827e83853497a0ec0a26e83848e93a0e9a1a5202bb41c7cfcad077a833341c2b448d0753b5326a5ea0e10025a8386009aa0e3f624a8386369ca0ef606528385f498a0e3bd24283844c9f20e3c3a5c838fa09b20e123a4c838ade9d20e118254838ee09920e18ba448384c09e20e1606588386219a20e3ba6488384199c20e135e508385e99820e1866408384599fc0e3ee65f0386859bc0e3ce64f0386889dc0e3f5257038f7899c0e13ca470385c8857e2f60708012d81c3004d6071fb12581c21c4e6070c6d2981c9d44c6070a692181c59a4fa070c692e81c803cda071e1d2681d7a44ea0709af2a81c3284ca07097d2281c7d74f20716c32c81c5594d20773b92481c3424e2070b092881c7bc4c2070a732081c79ccfc070bd32f01c30ccdc070d332701c20ccec075f3d04c05580e2bd266038b329180efe7a2750bd01c59342dad5a038b26831fad40709af2501ca03c2edd7203861685922a40745e504365880ee0a242039dc69f00e190e5c0385439b00e2f564c0384359d00e2d76540384ad9900e1a6a4403a4019e00e401e58038b909a00e19420cf4a401c3004e0070a692801c7b04c0071e992001d8144fffb0be92ffec56f4dffb254d27fec24e413b177fd8b4395ff682fa67fd84be91ff617d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58f3acb99a3ce2cfe48f38abf9c3ce3f3e50f38b9b983ce92e640f38ea29fdce2f1a5f73a7289bdce2c424f7390079ddce14d25773a5b999dce180a47738af49edce4ea25b739f3a9adce760a0b9aa5b9c7ffce6e7166f29b9d170cc6e716d121b9c5ac4fae70bb32eb9c31ccdae70bd326b9c24cceae70ccb2ab9c7caccae7172b22b9cb954f2e77dd3203a565cec5da68a0b4b9c7724a0d9497386519c5ce3ffe5173b539985ce14d64173848d9f9ce2d0e5e738aa39b9ceed664e7396069d9ce16fa567385bf999ce2bfa46738ede9e9ce3bc65a7384569abb2d4e70c012539c7e6ce4e71dfb2939da654c4e748732139c5c84f8e779b32e39c803cd8e70b7d2639c29a4e8e71ec12a39c7a64c8e760512239c2fa4f0e709392c39c56f4d0e739830afe521ce3ffe7073b959941ce581a607384ef901ce16fa7fb3a7d997ece14d26fb38b34936e29f670c013bd9c7a64af67605133d9c77a48f6715bd3dd9c803cb76715fd35d9c7b04ef594bb38fff9cece197e53b3853f98ece105243b39e1382cdafb6776b32ed9c29acdb671f9b26d9c77eceb6769952ad9d2544cb6779b33559516ce18d22750bcd9c3004b367087134d9c20449367094938d9c5c84a36717e130d9c803c83670aeb3f59c29a4bd671ec13759c5eac9d671e5b2c595dace166a56b3840899ace123646b38fdd9eace84a25ab3960682fd2d56772b32559cb034916572b38b0d94ace3c3662b38bd590ace10d67cb385ad972cec9666cb38f4c932cec0a274b38ef4952ce2b7a279ab259c31b4896716693c59c226443e958b3b0289a2ce2b7a1dd8a459c7ffce1670b7f2859d7584f97960b38438902ce3ffe7f338f3397cce3ace6f338ef893cce3fe27733841495cce3b8e6733bd9991cce468e09e6bd99c5e348a695b3386009acce10e24b338fff9ccce10225333aae998cce2ac243338bb09f4ce3ec25d3384709b4ce3c124d3384849d4ce138e55338fe3994ce114e45338f539e4ce18ce59338f339a4ce3ace493385739c4ce3b0251338420984ce9eda413385359f8ce16d65e338fcd9b8ce3bf64e3385039d8ce188e56339466998ce3b42463384b09e8ce2bea5a33aa199a8ce13ce4a3385a69c8ce2e4652338461988ce18da42338f0e9f0ce2cd25c338ade9b0ce13b24c338f2d9d0ce77726e30aa19c21b4c8677fd32219c7f94f0673e8d2c19ceed4d0670a732419c2f4ce067098b2819db1f4c06717552019c8cacafa57fd3a53e97f4e10da6fd38baa93f4eafa677d3848e9b582afa70c6d33e9c328c8fa760513de9c7874b7a7089935e9c25f497a71f5d39e9c5b0ca7a70ab931e9c756c87a74eb905ad5f74e10da5dd384519b74e12864dd384b19d74e2e061f6caae9c7ffccba776d322e9db9d4f3a70a6b2ce9c34ecd3a70afb24e9c9704e3a741d328e9c32fcc3a71e4d353a5074eabfa7ed3b9fe97b4eeffa6ed3a83a93b4ef9fa17fabb69c21c4ada70ca33369d134c8da717c53d69c7f14b5a70c253569c970495a71e3b3969c24eca5a70d3b3169c5eac85a7086b3e69c29acb9a71d5b3669c256c99a71f9b3a69da654a9a73e793269cf4ac401d44d384389e34e194658d38fff9a34ea4a648d385669c34e2d9a50d384339834e3f2e40d3857b9fd4e3b3e5f53865f9bd4e3d7e4f538fdf9dd4e16c65753859b99d4e2b9247538afa9ed4e18c25b53bea99ad4e3f364b5385359cd4e15f65353b53a98d4e171a4353a29a89e32faa7086d2ea9debf4daa7715326a9c7514eaa7178d2aa9d3944caa7162122a9c803cf2a70a692ca9c7a64d2a715e924a9d968c14dd7153853f9454e2c9a615385d69054e11f67e53867d9794e15f66e538b7d9394e2f56765384359594e14d666538b359194e3ab67a5384839694e16d66a5386239294e3d0e7253ad1a828faa4a71fff3129d57f484a71da13e29dcff4b8a715f53629d614c98a715c93a29c5cdca8a75f933229c2f0c88a75cfd3c29c2134126d58538fff9a14ecf26485384eb9c14e2e6e5053851b9814e156e40538f9b9fe4e9f265f938f5b9be4e2c9a73bca7c9c2f0cef275cfd2bc9c2e348a696793840091e4e10da7b938fff96e4ea8266b938b1492e4e3c527393869494e4e178e639385f390e4e14ee7d93867b9764e13ee6d938efb9364e141e7593b4c99564e10ee659384229164eb3267993a2218343ab327178d21495a64e1802499386369c64e2bd251938b329864e4ea2419385349fa4e2cd25e9390079ba4e2e424e9396c79da4e2f5656938f1d99a4e190e469384ca9ea4e19b25a9385ac9aa4e15b24a93a7b69ca4e2bfa5293853598a4e12fa21b8a149c7ec4f9270c052e49d884cd9270ad12649d544ce9270a6b2a49c336cc92709db2249c75e4f12775132c49d4c4cd12717b72449d0cf4e1271ef12849c29ccc12716732049c55ccfe270bd32f89c7f4cde2709332789c342cee271f0b2b89c2aacce270d112389c228cf6270ce52d89c2794d6270b052589c7be4e6270943290954c4e18026313845290c4e18d27d138bfc9744e3d326d1384e09344e3bd2200eba89d044c3f6155138fd89944eeffa451384fd9e44e17f659138bd59a44e2cd649138b6d9c44e15b651138ebc9844ec9aa411384599f84e15665e1385e99b84e18664e1385399d84e3f6656138f789984e3d624613a19e9e84e2b225a138bdb9a84e114a4a13863485fe2e42716932909c7c0c12c562138b589084e17667c138fd99704e17a66c1386199304e2e167413855990582a82708013209c7ec488270b353c09c2044b02777233409c27ec902715fb3809c77eca0270bfb3009c5fec802717ab3ff1c21acbfc70a6b37f1c59ac9fc7096b3bf1c78ecafc717bb33f1c23ec8fc70c873df1c5bacb7c70a9b35f1c2d6c97c70bdb39f1c246ca7c7154731f1d094487c70adb3ef1c79acbbc774e336f1c2fd49bc76c633af1dc78cabc76ae332f1c2a048bc70b613cf1c2bc4b3c7096734f1c59c493c752dd0b085c78e100251e38fd89878e3d0241e38f889fb8e11225ee38f2b9bb8e3eae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb121b5c21b4fad708a32eb5c7ffcdad715b526b5c27d4ead73bb52ab5c3444cad708b322b5c32ccf2d716b32cb5c2f4cd2d71fd324b5c58cce2d70a7328b5c33ccc2d715f320b5c202cfcd71f2b2f35c292cdcd71eab2735c5a2cecd71dab2b35c2e64ccd75dab2335c2dfcf4d70ac52d35d1eacd4d71ef12535c2c24e4d7686b2935c59bcc4d758ab2135c5da4f8d708392e35c7d94d8d716e52635c3194e8d730152a35c258cc8d71f6d2235c32f4f0d709132c35c2a741369686b8451921ae2ffe706b8fff941ae174a606ba695901ae14727fab841c97eae3d266fab8fa993eae2fc677ab8ff195eae11d267abbab0826d28f570b353dd5c2044b757086535d5c28e49757083939d5c7ef4a757176931d5c566487571f9b3ed5c29acb7215dab86009b6ae10e24dab8fff9d6ae63ca55aba695996ae2cde45ab8ba29e6aee55659ab8bb49a6ae2b3249abac559c6ae173651ab8bcd986ae3f3641ab8bd59faae10d65eab85359baae17564eab862d9daae12b656ab869d99aae10b246ab84ca9eaae15125aab8b6c9aaae3dd24aab8534880b2e5571fb12955c21b4c55708a32155c20e4f9571f652e55c2194d9570c652655c7bc4e95709632a55c7db4c95730152255c32f4f15717030489562ae10e268ab8636922ae194670ab8acc942ae173660ab8bcd902ae3f367f2b8bd597cae10d66f2b853593cae2c36772b862d95cae3bb6672b84fd91cae3c8e7b2b869d96cae1a126b2b842c92cae132a732b90d594cae3c92632b8ede90cae2b7a7d2b8ec2974ae3bc66d2b8f61878729a5708a33a95c2e94aa570a393295c28548a5708393c95c21f4b25708e93495c258c925775613895c784ca257161304da584ae3ffe412b85ec9f8ae90565e2b85c29b8ae158a4e2b8ba29d8ae198a562b85bf998ae2e6e462b8ae4910aaf4571fb12d15c22ccd4570ab32515c2f4ce4570c332915c774cc4570a732115c7eccf85735012e15c7bc4d85717911733530ae18da742b8f5c950ae2bfa642b85f49fdb2885715f53c15c5e34b0570c613415d2dcc9ca1482b86519c0ae3ffe502bbf65980ae8cea402b8ae99ff2e11a65fcb85699bf2e2cfe4fcb8abf9df2e2cce57cb8f3399f2e14ae47cb8b2b9ef2e13ee5bcb8bf79af2e3fde4bcb8fcf9cf2e117e53cb865f98f2e3bc643cb8f239f72e2a8e5dcb8bd59b72e14d64dcb85cd9d72e92a255cbb4ca9972e2e6e45cb8ed09e72e2b9259cb8ea29a72e2bea49cb8bc69c72e9ca251cb8b109872e96e641cb94168803afd970c012f65c21c4dd971fff2765d1e2ced975b332b65c2a44cd9716912365c3024f5970a092d65c5824d5971fe72565c5a5ce59716572965c555cc5970cd72165c2e04f9970c412e65c57c4d99717f132655332e18da74cb85fe9532ef91617fcb265c20448997424b3c65c5854b1971ea53465d2d2c91971da13865c3184a1977a8b3065c779c81970a6b3fa5c26c4be971eeb37a5c556c9e970d3b3ba5c5a1cae97154733a5c5fac8e974fb93da5dc144b69717ab35a5c5f845b1d4b4b86519cd2e1022534ba4a598d2e3bce434bbbc59f52ecc165d4b85359b52e3dae4d4b8f759d52e14b6554b8bad9952e1a76454b8b439e52e2a8e594b8b269a52ec8c26a4aa4a5c328ce297081128a5dc92cc297705120a5c7934fc971db12f25c5facdc97081b2725c5eacec970a6b2b25c2baccc970c5b2325c756cf4971e472d25c34ecd49717e12525d4b543bc5724b8b439492e14d6624b840d9312a8497744b3e25c29acb897081b3625dde2c98971e4d0ed85d12e1946544b859a9912e1022444b86759e12e3dd6584b869d9a12e2d0e484b8aa39c12e2dc2504b84ca9812ee0a2404b8eb29fe2e2fc25f8b8ef19be2e9eda4f8b8ede93e42ef1708112bc5c2daccf1709613d4551e2e18027b8b843896e2e3ffe6b8b8b6492e2e122a738b858a94e2e9316638b8bb090e2e3ec27d8b8fe39762e3d4e6d8b8f339362e15ce758bbbd69562e1052658bb8289162e3b8e798b8ed39662e13ea698b8630982ca93171fff38c5db22ca3171da130c5dda2c831716573f45c7fbcbd170cbf3745da5cc9d170c610b9b5da2e1052568ba14599a2ed516468b86308779af5171f9b2d45c77ec51996a8bb4ca92a2e14d6728b848d94a2e581a628b8630830da85170c61059b5f22e2b7a5c8b84be87872d9171fff2645dc22ce9170af72a45c767cc9170cbf2245c7afcf1171fbf2c45d2eccd11708292445d982c166d708b8fff9422ebe16608b842b9022e17de7f0bbc85822fabe1708713785c7ffc9e177d0b3b85c59dcae170cef3385c7fbc8e170a1f3d85c5c7cb6170bf13585c2024961708293985c30dca61715f53185deccc86172347064f5f42e3ffe5d0baa859b42ed2164d0b8ff39d42ef21609f6aa85c7ffcca1717112285c295cf21769732c85d882c83e5690b84389242e3ffe710bbd059442e2d2e610b8b2b9042e2aae7e0b866b9782e2be26e0b8bf89382e1052760b8ef39582e8c16660b8afa9ecca8c1723470f6b5e82e3ffe5a0bb4b99a82e93e64a0bb1059c82e2fde520b8fcf9302ac4172c0d2105d65ccf817091b2e05c29acd81779b334ca5302e18da740b86519502e3ffe640b8b3f9102e2afe780b8b339602e2e6e680b8afa9202ec9e6700b8ada9402e16fa600b8af09002e92e67ff3900797fce3a8a6ff38bc693fce14d277f3a72895fce96e667f38af491fce4ea27bf385cd96fce3f366bf39f6692fce2f5673f3853594fce3aea63f384fd90fce3c8e7df38663977ce2d0e6df39806857f29be70c6d3af9c328cabe71dbd32f9c56f48be73a2d3cf9c778cb3e71e1d34f9c5b0c3eb949f38fff9c7ce83e651f38b33987ce2fde7af2a0f9cb034fde7161b2f79c246cdde717ab2779c29acede70b9b2b79c77eccde772b334ca51bce3e560962bd79c7ffcb5e715f53579d13cc95e776b33979c29aca5e71f9b3179c77ec85e769953e79dcaccb9e72c0d3679c59fc99e7157f3a79c7e7ca9e717373279decccfb6544f38fff9e3ce2b6a) (ReplayFast.packedGroup 6 0x178522ad5d9ee1146567b8651999ee3f7a467b8b3e9e9ee14725a7b8ef19a9ee18ca5d54a53dc7ffce4f715c9293dc2b94c4f73e8d213dc5cdcf8f716732e3dc25ccd8f70cc5263dc7f4ce8f716332a3dc5664c8f70c0b223dc7f2cf0f70bf32c3dc2e6cd0f71f9b243dc2e64e0f717ab283dc29acc0f71e47203dc7eecff7716872fddd3eecdf771fbd051c53eee194677bb859a95eee102267bb8afe91eee17fa7bbb8ede96eee3bc66bbb8b4992eee17ea73bb8bff94eee2b6a63bb863e828e2877717693eddd66ecbb770ae536ddcfa349b7716733addc25ccab771fd332ddc58cc8b770c0b3cddc2fcc5cc159bb84389a6ee194649bb8fff9c6eede7651bb8b9b986ee198a41bbb25d9faee2cd25ebb8ade9baeea1d64ebb90809daee162a56bb8b0a99aee2d4a46bb8f529eaee17365abb8fcd9aaeeddb64abb8bd59caee14d652bb8b0d98aee193642bb8f239f2ee2d0e5cbb86849b2ee3bc64cbb8afe9d2ee17a254bb8f2982b22c9771fff225dd63acf1776fdb28ed562ee10e268bb8651922ee199270bb8aa985d92a17717c90684582ee180240bb86369fcee18d65f3b8efd9ff6ade770931229d53cee1802773b863695cee1946673b8b8a91cee192a7b3b846996cee15a66b3ba87592cee3bc6733b8f2394cee2a8e633b8bd590cee14d67d3b85cd974ee18d66d3b8efd934ee2b32753b8ecc954ee3c3a653b840c90af28a770c6d3c9dd6f6cb2771da5349dc585492771e15389dd43aca2776fdb309dd20ec827715993f1dc2e6cbc771f9b371dc5eac9c770a6b3b1dc27ecac771e47331dc7eec8c7716873d1dc7874b477743b351dc2cd494770811391dc3444a47708b3311dc2f4c847715f33e1dc202cb8770b99361dc28e498771fbd25c85d0ee1946543b8f3e990ee2bfa443b8ede9e0ee3bc6583b8aa99a0ee19aa438ca41dc5da4a735703b8600940ee18da603b85d5900ee13f67fdb8fa097f6e10321e1cb7edc7ffc9fb71ef53bedc27d4afb709df33edcfb348fb7699b3dedd0e6c2b315bdb8fff9af6ef4b64bdb868a9cf6e114a53db8f5298f6e3e5e43db8b229f76eb3b65ddb8f7a9b76e13ea4ddb84ef9d76e7d9a55db8acc9976e3b3245db8b349e76ed336439aacedc7ffcd3b778db24edc5da4e3b754db28edc59bcc3b70ba529cd5076e17367edb864397b6e99221d98b76dc30049db70c6d3b6dc2cd4adb70811336dc23b48db716693d6dc56f4b5b71d99356dc2e6c95b7179b396dc5eaca5b7086b316dc566c85b70c5b3e6dc23acb9b7095b366dc286499b708593a6dc5604b1a154dbac759936e123a44db9fdc82c42f1b70ca32c6dc7ffcd1b71599246dc2e6ce1b71f9b286dc5eacc1b70a6b206dc236cfeb71ddb2fadc27ecdeb71e4727adc5a1ceeb715792badc778cceb7635b23adc56f4f6b715fd2dadc55f4d6b70c5325adc277ce6b71e8529add156c2cdd635b863690d6e3ffe7d5b8f0e9756e8cb66d5b8b379356e8ab6755b84ef9556eedd6655bb34d82dfa8ab70d113cadc22ccb2b70cb334adc5acc92b70bd338adc7f4ca2b7163330adc57cc82b7080b3f2dc7cacbcb70a4b372dc5a2c9cb71dab3b2dc2e64acb74d2b332dcc794d0d5465b8f6187a12f4b708712d2dc7ffcd4b7505b252dc2e14e4b70845292dc5914c4b750eb212dc59bcf8b71f2f2e2dd63acd8b70c69262dcbf34e8b715992a2dd62acc8b70a89222dc2e6cf0b7179b2c2dc5eacd0b7086b242dc316ce0b7095b1d105416e3ffe605bb1b59016e13be7f9bba4d97e6e16fe6f9b8afa93e6e776a779b868895e6e1166679b855991e6e17a67b9b861996e6e2f1a6b9b972a92e6e3ba6739b8ec59a0d2a7370d1131cdcc5841165439b86369f66e166a5d9b9dc69b66e17fa4d9b86439d66e2f56559b8b5d9966e13f6459b869a9e66e3c3a599b8bae833d2d3370c6d24cdc79f4e3373ddf12fc5466e1166619b8b599066ef4567e9b85e997a6e2c666e9b8f1293a6e3e56769b8b4595a6e63ca0a14b34dc21b48d371e7d3d4dc2ff4b5371ef5354dceed495371f6d394dc7954a537178d314dcb95485372a0f3e4dd2dccb9371e35364dc5ac499370ad1289a5d26e10e2549b86369926e3ffe449b85629e26ea1d6589bbb759a26eb1d6489b8b379c26ecfd6509b8bd59826e3ed6409b8f4d9fc6e17365f1b8f2d9bc6e3c764f1b86439dc6e130e571b8fc399c6e3b32471b84ca9ec6e14d25b1b86349ac6e3e5e4b1ba70d9cc6e1612531b854498c6e8a36431b8f0e9f46e3cfa5d1b85ae9b46e2bfa4d1b8b919d46e1a46551b8ede9946e189a1642a28dc77ecf237476b2c8dc29acd2371621248dc296ce2377a2b288dc2164c2370d11208dc5764fc371ef52f0dc76f4dc3725f905fe5386e1802761b84389586e18da661b859a9186e10227a1b86149686e2a926a1bb40d9286e3c3a721b8afd9486e3bf6621ba3b59086e10d67c1b85359706e2b426c1b8edd9306e14b6741b8f5d9506e10b2641b869a9106e7526781b8b7a9606e15fa08f4b40dc300490371e7d380dc2064a0373bed300dc57f480371f413ff5c7eacbfd70c6b37f5c21ac9fd70a6b3bf5c2b1cafd715471bf159fae180247eb84389efae18da5beb859a9afae17564beb8b0d9cfae18b653eb8b5d98fae2b7643eb84fd9f7ae10b25deb869a9b7ae3c3a4deb8f3e9d7ae2eba55eb840c997ae2dea45eb8fa09e7ae14d259eb8ecc9a7ae2f3649eb8fcd9c7ae10d651eb8535987ae12b641eb869d9fbae2db25eeb84ca9bbae15124eeb8aa483422edd70c6d2b75c328ccdd715992375c2e6cf5d71f9b2d75cfb34d5d717ab2575c29ace5d709fb2975c201cc5d71e472175c331cf9d716872e75c7874d9d71e7d2675c57f4e9d71dbd2a75cdf8cc9d71de32275c79d4f1d70a530fae563ae18da68eb8ff4923ae2fd270eba3b587872a1d716693075c56f481d71d993fb5c2e6cbed7179b37b5c5eac9ed7086b3bb5c316caed7095b33b5c21643db1476b86009edae13f65b6b8bfd9adae2f564b6b84b59cdae1736536b8f358dd32c6d7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca33c33c7ffcb0cf0c953433c234c90cf0ad33833c778ca0cf15473033dbc9c80cf0a6b3fd3c5e34bf4f6e750b9b5be9e3ffe4fa7b7939de9e2f1a57a78b9b99e9eaf1a47a786519ee9e198a5ba7b73a9ae9e14d64ba7848d9ce9e2a8e53a7af3d98e9eee4e43a7b6d39f69e11a65da785698778adb4f08a326d3d0a9ceb4f0b112ad3c22cccb4f0cb322d3c5accf34f0bd32cd3c7f4cd34f163324d3c33cce34f15f328d3c782cc34f170b20d3c7cacfd4f1ff32f53c5a2cdd4f17992753cc794ed4f71492b53c258ccd4f0ae92353c2004f54f09432d53c7e94d54f0a152553c5894e54f1e792953c5c14c54f1e2133d050a9e3ffe7ca7a39385e3ab94f1fff3653c20f4994f25e53a53c2dfca94f1dfb3253c29ac894f091b3c53c3444b14f0ab33453c30cc914f1d8b3853ce6fca14f1e353053c5e34814f17373f93d79ecbe4f0cc53b935bc9e3c6a4f278f2a9de42ee4f0b8d3b9c55c9e53023e8cb393df74c3c4547278fff9ec9ebc567a26ad93d10ac2e6d6b278fd892c9e11667327865994c9e156663278b5990c9e17a67d278fe99749e18666d278b199349e14e675278b859549e3e5665278eb99149e3f6679278b459649e63ca6927b7139249e2da2712784589449e172261278f789049e2f4a7e27850a9789e2ef20d04b713c228c9c4f519b3b13de8acac4f1fa53313c2e448c4f7c2704b15e89e3ffe5a27b6139a89e3d9e4a278b0c920aae44f1f930b3a5489e114662278f499089e13261674be13c5734b84f172506445b09e3ffe4c2785ec9d09e918e542784ef9909e13ea44279dda9e09e436a582784519a09e1a22482784599c09e1966502785599809e2d66402785e99ff1e3fa65fc786199bf1e2c664fc785399df1e16e657c7867999f1e2be647c784059ef1e3e565bc78ff99af1e14964bc784e59cf1e3b1653c78b4598f1e173243c7b0e39f71ef18e5dc78fd89b71eb38e4dc784329d71e3de255c78ae69971eef2245c7865e95a62f38f0cbd0fb65671e147269c79cdf9271e770a71c7ae109471e176a0a34b0e3c228c838f08e53f63d4e6cbd8f0a393763ce6fc9d8f087d3b63c258cad8f77913363c32f48d8f08013d63c7ec4b58f08a33563d7084958f09b53963c5ed4a58f15cd3163c304c858f1ef13e63dd31cb98f16493663c7884998f0a050f745d31e3ed254c78f0c9931eb89a44c7bab082672f18f09632c63c3194d18f087d051c5231e3ffe70c78ada9431e870e60c785129031e162a7f47845297d1e3d4a6f478f9793d1e2bea77479dda95d1e3ffe674790da91d1e1a227b47845996d1e19666b478b5992d1e17a673478fe994d1e2c6663478af990d1e10167d478f059751e2f166d478f959351e149675478b459551e17326547849a9151eac8e794784729651e2c8a69478f229251e737e71478b9b9451e16fe6147b1439051e117a7e47b7dd9791e2bfa6e478b439391e14d67647a7d08e302ac8f0c013323c328c8c8f4a873d23c22f4b48f7f873523c5eac948f0b9b3923c796ca48f0c873123c57f4848f17fd3e23c55f4b88f25f93623c2dd4988f1de33a23c551ca88f1d473223c59a4888f47fb3c23c29acb08f166b3423c9d44908f0c6b3823c596ca08f08a13023c2164808f75dd0fa05fe1e11465f8786519be1e3c8e4f878ef19de1e2d26578784b199e1e10264787865e9ee1e2fc65b87ae109ae1e49ee4b87850a9ce1e12aa538785d298e1e12f278c0a1c3c57d4fb0f3bb52ec3da21cdb0f21b526c3c3444eb0f08b32ac3c32cccb0f0bd322c3c7f4cf30f178b2cc3c292cd30f0b4b24c3c24d4e30f39bf28c3c7ffcc30f628720c3c22f4fd0f15fd2f43c321cdd0f0a872743c5eaced0f086b2b43c316ccd0f08eb2343c256cf50f08592d43cea4cd50f0b0934b252a1e10da7287868894a1e5d626287845990a1e19667c8785e99721e3fa66c878bc59321e14967487849a85ad2a90f1f693243d9354890f17193c43c22ccb10f08e518b05a21e2afa48878f3e9c21e480a508784009821e1802408786369fc1efc0e5f078f0e9bc1ed3364f0784fd9dc1e3bf657078bfd99c1e16ea47078bd59ec1e14d65b0784b59ac1e3cb64b07852d9cc1e3cd65307842c98c1e3db243078aec9f41e19525d078be09b41e3e824d078b109d41ed49a550784c09941e12aa45078fff9e41e8ff65907a83a9a41e18d249078b9b9c41e3e5e51078ae49841e2f224107b1d082c42fc0f56072f03c5eacdc0f16692703db01ca1d576079c2285c62ac0f0b9b3303c796c8c0f0c013d03c59a4b40f50eb3503c9d44940f34f93903c7b64a40f08a13103c7b04840f08593e03c7d04b80f3b41052d5b01e18024c0786519d01e3ffe540785d59901e18b644078f239e01e10b258078ef19a01e3db2480784ad9c01e2ab6500784359801e14d640078bcd9ffee3ff65ffb93a89bfee11424ffb8fa09dfee3b8257fb862e99fee3f06163ea3fdc7ffcf7f716192dfdd84acd7f71ecf25fdc56e4e7f74f3b29fdd0eecc7f749fb21fdc2474fbf716692efdc2664dbf70b9b26fdc7e6cebf717ab2afdc29accbf709fb22fdc791cf3f716872cfdd6094d3f73bb53bc8527ee180271fb8438947ee18da61fb8651907ee3ffe7efba53d97beede766efb8b9b93bee198a76fb8acc95bee173666fb8bcd91bee3f367afb842d96bee2f566afb843592bee14d672fb8b3594bee175662fb8b0d90bee18b67cfb861d973ee13f66cfb8403933ee3c8e74fb8663953ee11d664fb84ad913ee1a7678fb8fdd963ee2d0e68fb860d923ee10b270fb8f0e943eebcf660fba9bd903ee2cfa7f7b8ef197dee3d4a6f7b8ede93dee4342777b84ca95dee2bb2677b9d4991dee14d27b7b8b4496dee13e26b7b8fa092dee1362737b8fe885d92a6f7087131bdc31b486f70ca33ebdc57f4baf70bfd36bdc76f49af71de33abdd05ecaaf7717b32bdc26548af716a53cbdc3424b2f70aad34bdc754c92f71d5d21c65c5ee1946517b8b29985ee19aa1f5ca0bdc2cd4fcf7081105fa579ee10e26e7b8ee4942ea9cf7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db78479976de3fe66db78525936de3d5675b78b45956defd6e65b7849a916deb36e79b7b4db87bc2b36f0d25362b5a6de10da49b784329c6de142a51b7841c986de14b241b797c287db2fd6f1fb12f5bdef34dd6f4957275bc84e43de176b78fd895ade2dca66b78afa91ade1a227ab79ca296ade11666ab7865992ade2d6672b785e994ade3fa662b78b1990ade14e67cb78405972de3e566cb784d9932de3ae674b78479952de3fe664b78525912de3d5678b78b45962de92ae68b78f78922de427270b7b6ab94d5aa16f086d305bd815c816f7cd73f9bd84dcbe6f0d25379bdf4dc9e6f0a113b9bc22ccae6f0cb3339bc2f4c8e6f1fd33d9bc774cb66f178b359bc592c966f1f2b399bc7fcca66f0a4b319bc57d4866f7fd734eb5f4de14225d3784519b4de11664d3786599d4de2d66553785e9994de3fa645378b199e4de3e5659378ff99a4de2d164937850a9c4de2fb2513786329415ac26f0801209bc7ec4fc6f08a32f1bd8f5cdc6f09f5271bc3444ec6f22f52b1bc22cccc6f0cb3231bc5accf46f0bd32d1bc7f4cd46f1633251bc29cce46f0b73291bc33ccc46f164b211bc7cacf86f09ab2e1bc7fccd86f0a4b261bc5a2ce86f1ef12a1bc2194c86f7fd7221bc2854f06f0b252c1bc258cd06f087d241bc28b4e06f1649281bc214cc06f1e21201bc24143dd17fd78ef297f5ea5ae6fd78eac93f5eef2277d7840095f5e10da67d7845191f5e17527bd78f4e96f5e13026bd784da92f5e1a4273d78ff194f5ea44e0962b1ebc21b487af71d73eebc7794bbaf0a1136ebc22cc9baf0cb33aebc2f4cabaf1fd332ebc5e2c8baf1ff33cebc292cb3af15f534ebc7db493af3e191fc25c75e2bea51d78fd89875e1a2241d784599fb5e19665ed78b599bb5e17a64ed78fe99db5e2c6656d7853999b5e169646d78b459eb5e3de25ad784329ab5e142a4ad785929cb5ec5ae52d7855e9de42c5af1fff216bc773467617cd78fd89735e2bea6cd786889335e116674d786599535e2d6664d785e99135e3fa678d78b199635e14e668d784059235e3e5670d784d99435e3ae660d784799035e3fe67f57852597d5e16966f578f5593d5e2d167757a4ab95d5e3de26757843291d5e42727b57841c96d5edaae6b57a9ab92d5e142a7357852c8c852a6af08a331abc7a4c86af09633eabc5af4baaf1fe319d85b55e10da4d5784519d55e10fa555784b19955e3eda45578b5e9e55e164a59578f2a9a55ee0ae0a14a4abc2004e2af08a328abc3494c2af6a5720abcc054fcaf0a152f2bc3224dcaf0c65272bc258cecaf16bd2b2bc7564ccaf3877232bc244cf4af0cc12d2bc2be418a16a5784369295e114672578b729495e2c7262578f499095e12c67c578fb69715e2d7a7698b62bc24d498af48573a2bc5b94a8af08a3322bc58e488af1e933c2bc258cb0af16bd342bc5734676148579d2a8228ae0af1fe304da5415ee2920962b02bc21b480af1f6d3fcbc5aa4bf2f21c50f8c5be5e3ffe4f978bc79de5e14f25797b0cb99e5e194647978fff9ee5e2bea5b97b2339ae5e1a224b97a33a9ce5e11a65397856998e5e1166439785599f65e3bc65d9785e99b65e18664d978aa39d65e3ba655978ec59965e14d6459786359e65e3bf6599792f29a65e9e764997a83a9c65e2e6e51978bc69a0d2c32f08dd20cbd1c9cfd2f2e55233a57a5e3ffe6e978f6793a5e10f276978afa99a5aad2f0a51045859a5e3ffe46979c079ea5ed7ce5a97a1ba9aa5e16fe4a97a40b9ca5ec8ce5297845198a5e18b242979abc9f25e16225c9784599b25e19664c978b599d25e158a549785e99925e3fa644978b199e25e3ba6589785399a25e16e6489786799c25e2be650978f059825e2e1640978bc59fc5e2c965f178f959bc5e3fe64f1785259dc5e2d1657178bcc99c5ee292471784b19ec5ed62e5b178ef298382d62f5317398b52c5e117a15fcb98bd3f2410d95317840098c5e3f624317a88b9f45e8a2e5d17850a9b45e1a4a4d178f789d45e145a55178b249945e3c4216e8a28bc2004f22f08a32c8bc7e94d22f1793248bd9f9ce22f0d2106745445ef2ce61178f3c9045ec1c27e1784009785e3f626e1784369385e144a76178fb29585e1a4a66178f789185e145a7a178b249685ec42e6a178b3a9285e124272178fb69485ed8e23500b10bc2004842f086d3e0bc228cb82f1fff360bc564c982f1f6d3a0bc2c14a82f6c71320bc59bc882f09813c0bc5994b02f0cd1340bd2f9c2e6d4817846e9c05e854e501785889805e1166401786599ff9e17a65fe78fe99bf9e2be64fe78ff99df9e2f3257e7a3f39de42cfcf7227045151f9e10da7be7868e96f9e3e3a0958b5f3cb954dbcd4be7b73a9cf9e14d653e7848d98f9e1a7643e7af3d82652fbcf09432ef3c7e9416096de784519379e3ffe75e7b7d39579e88ce65e7b2339179e18b279e785889679e116669e786599279e156671e78b599479e17a661e78fe99079e18667ee78b1997b9e3ba66ee7853993b9e16e676e78af995b9e3c1666e78b8591b9e2f167ae78f9596b9e3fe66ae7852592b9e169672e7861594b9e1a5662e78b4590b9e2f327ce798f29739ee2926ce784b19339e2d2674e7a0b39539eb2ce64e78b379139e2cca78e7b8739639e13be68e7849a9239e16fa6666b873c328ca1cf1fff3073de59c81cf1f2f3fb3d6d9cbecf173737b3db9d49ecf0a6b3bb3c246caecf0d3b33b3c551c8ecf5e7b3db3dcb543bc55b678fd89ad9e9ace4b67850a9cd9e1a4a53678f7898d9e145a43678b249f59e19a25d679a809b59ed8e27790a6b3c228ceacf1f652ab3c764ccacf58e122b3c5a0c184579678b1298382b2cf094334b3c7e9492cf0b0538b3c308ca2cf0a1530b3c7de43cf141678fff9f99e198a5e678ba29b99e3e8a4e678b9b9d99e2cde5667b59387cbacccf1fff2333dbc9cf4cf0b8d2d33c5e34d4cf17372533db9d4e4cf0a6b2933c246cc4cf16872133d79ecf8cf77392e33c57f4d8cf08bd2633c5564e8cf1eb52a33c34943b996467ae5390a9a88cf) (ReplayFast.packedGroup 6 0x42af8fd89f2be11465caf8fa69b2be199a4caf855a9d2be3daa60ceaa57c31b4c95f17ff2257c7ffcf15f40af2c57c319cd15f08572457c2fbce15f08bf2857c56fcc15f6b2f063f502bede5e7f2f841e97cbecb1e53acb797c5ffc9e5f0c9f3b97d8a842bfd572f8b6499cbe2b92472fa9979ecbe18fe5b2f844f91192d65f16df2597c2f74e65f09dd3c5054cbe2ffe632f841e90cbe3ece7d2f8bab974be123e6d2f865b934be2d8a752fb46496532aa5f5a2f3297c229c8a5f0c673c97ceed4b25f44653497c2c44925f08b33897c32cca25f0ab33097c2f4c825f1fd33f17c30ccbc5f1dd33717c5e2c9c5f1ff33b17c292cac5f1d8b3317d2d3c811d462f8b3c9e8be158a4fcead17c3004d45f08712517c5ffce45f1fff2917d9f3cc45f0a912117c5a44f85f0a092e17c7c5cd85f08572617c595ce85f17572a17c7b5cc85f3bb52217df73cf05f15972c17c77d4d05f77cf2417c2c44e05f08b32817c32ccc05f0bd32017c7f4cff9f178b2fe7c7fccdf9f0a4b204753f3e543a371cbbe7c5b24af9f15c9234759f3e2ffe47cf8fff9ef3ecd9e5bcf85bf9af3e18fe4bcf844f9cf3e193e53cf8aff98f3e776a43cfbce79f73ec9aa5dcfb7129b73e19664dcf85599d73e3fa655cf86199973e3fe645cf8ec592d3af39f083f2ce7c77d4d39f37f924e7cc814e39f61cf28e7c5b24446961cf85889073e11667ecf865997b3e17a66ecf8fe993b3e2f1676cf852595b3e126a3134b367d5e3c8d9f434f3d67c2c44b59f08b33567c32cc959f0ab33967c2f4ca59f1fd33167c30cc859f1dd33e67c5e2cb99f0ccb3667c7fcc999f0a4b3a67c762cde9d54cf8fd89933e114644cf8fa69e33e199a1eb4ac67c29acd19f17ab2467c77ece19f0c472867c791cdc6160cf8fd89033e11467f4f846697d3e199a0874b7a7d2d3c9e9f408f3ba7c7ffcae9f0bef33a7c22fc8e9f16df3da7c77d4b69f0ac535a7c59e467bd4b4f84009cd3ec69e534fa2c782602c69f668f043650d3e3f627d4f84519753e3ffe6d4f8b649353e2b92754f85729553ec89e654f8f629153e178a794f8bf79653ea06a694f8b629253ed09e714f8ea79453e909e614f8b3c9053e617e7e4f8efa9793e2dde6e4fb26a9393e1166764f86599593e1566664f85e99193e3fa67a4f86199693e3ba66a4f86799293e1016724f86659493e3fe6624f8ec59093e10727c4fb7479713e8b1e1ee8b627c22cc989f0bd33a27c332ca89f384521c05913e88ca444f85f79e13e1a6e584f8b629de3ad09f08792e7a5213e10da704fb26a9413e1166604f86599013e17a67f8f8fe997e3e19966f8f8ff993e3e8e1e1f6cbbc7c59e4b9e9578f8bff99e3e3c3e478f8adf9ee3ea75a5b8f9dda9ae3e436a4b8f85889ce3e1166538f865998e3e1566438f85e99f63e3fa65d8f86199b63e2f164d8f8ff99d63e1496558f8ec59963e811e458f84369e63e3eaa598f8fb69a63eb01e2368a4c7c2254911d718f84779463e173e3e8cb0c7c3004831f08713f47c2a44bd1f16910ed85ba3e10024e8f84369da3e11d2568f84c099a3e97ee1f6ca347c779cf51f16c52d47c76c4d51f17eb2547c206ce51f0a1b2947c5eacc51f0a6b2147c25acf91f1e472e47c2becd91f16472647c7eb4e91f5d0f0bd65523e1146648f8f959123e13565da0bc47c7ec4b11f16f13a105a23e40d2488f854a88bf2e11f08712847c2bec727d608f8bce88402811f69d704365fc3e18da5f0f8bf69bc3e2b9e4f0f843c8b232ee1f1679164655c3e14d6670f848d8b0328e1f0abd3d87c5aa43ab15b0f8bfe9ac3e17fa4b0f845e9cc3e3f7a530f8eac98c3e2c72430f86549f43e2ed22750ae87c328cda1f17232687c7c8cea1f0a533a705543e3a8a569ab287c5ffc8a1f1fff3c87c79fcb21f097f3487c75fc921f1e673887c595ca21f15f73087c7fbc821f085f3f07c32fcbc1f65773707c2e149c1f1ee53b07d703ccbed560fbed38328acc1f1e472307c551cf41f17ab2d07c29acd41f0b9b2507c31ace41f50752907c8404c41f15992107c79a4f81f0969305d5703e901e6c0f8afa9303e776a740f85889503e1966640f8fe99103e3fe6780fbbc89603e10da680f855e90f32901f15f53807ceed4a01f0b113007c22cc801f0cb33ffbc2accbfef0bd337fbc7f4c9fef0c333bfbc774cafef178b33fbc7fcc8fef0a4b3dfbc762cb7ef53f735fbdde4497ef0abd39fbc2ea43ab153f7840098fde130243f7a96b9f7de3ab25df784369b7de3eda4df79f0c9d7de3caa55f78faa828d2cbef1fff22fbc5e3cf3ef0a792cfbd33dcd3ef1fff24fbc7b3ce3ef7ef728fbd1c9cc3ef482b20fbc55148ce97ef78fff97bde107a6ef792f293bde16fe76f784fd95bde2ff666f7862291bde3a8a7af78f2296bde2f566af784b592bde2cde72f78b9b94bde3e5e62f785cd90bde3cd67cf78af4973de18d26cf7a83a85a6299ef0bd93a7bd55dca9ef7b77327bc57d489ef3bb53c7bc3444b1ef0ab3347bc30cc91ef1d8b387bce6fca1ef1e35307bc7ffc81ef083d3fbbc9794beef0b7f37bbc77ec9eef1d453bbbc29acaeef173733bbc246c8eef5e7b3b935edde19465b778fff9adde8e4e4b77a33a9cdde11a65377856998dde3a8a43778ef19f5de2e6e5d778aa39b5de9e764d7785359d5de18d65074aabbd15dcc32d6577bcbb915de2bea3bb4bcbbc2004b2ef1fb134bbc21b492ef08a338bbd7a5ca2ef0bd930bbdbe5c82ef50b73f3bd01dcbcef1f6d373bc2af49cef1f1d3b3bc5c74acef0a11333bc22cc8cef0cb33d3bc2f4cb4ef1fd3353bc29cc94ef0b73393bc33cca4ef1f2b313bc26ac84ef1ff33e3bd1f9cb8ef1d59363bc5f6498ef1fd93a3bc7794a8ef0d25323bc2c9488ef1ef13c3bc258cb0ef5077343bc27d490ef0a2d383bce514e06d50778afa98a1ac0ef36690bf9501deed6e7fb78afa97ede3f626fb7868893ede728a77b7845995ede196667b78b5991ede17a67bb78fe996ede2c666bb7853992ede101673b78bc594ede3e5663b784d990ede3ae6)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b3fac9f9acfe3ec24b3f86709ccfe1212533f8ee398cfe771a433f84149f4fe2cf25d3f8f169b4fe11ea4d3f8bd69d4fe15ea553f866a994fe2afa453f9a109e4fe2fba2658ac9fdf8fcd47d693f861b924fe2cf2713f8414944fe3c5a613f92e0904fe431217acbf1fce5d4bc7f0b37371fc23ec9c7f0afb3b1fc59e4ac7f0829331fc5eac8c7f0a6b3d1fce304b47f09fb12f25a8fe6ff24a3f99029c8fe5faa523f932a988fe152a423f84149f0fe581a5c3f85eb9b0fe4bca2d2ca61fc59e4e87f0cc52a1fc9794617d643f8bb3910fe3bea15a6bc1fc5ffcb07f0b57341fc77d4132d483f8f268579ae07f1fb1281fc228cc07f4375201fd2a7cffbf09c52fefc7b94dfbf15e527efc7d94efbf0d252befc5894cfbf0b2523efc57d4c7bd7bdf865996f7e15666bdf8fe992f7e186673df84d994f7e3f665696b1efc2c4487bf08b33eefc32ccbbbf0ab336efc2f4c9bbf1fd33aefc30ccabbf1dd332efc29cc8bbf0b733cefc5e2cb3bf164b34efc332c93bf1f2b38efc2ccca3bf0a4b30efc2d2c83bf1fb33f6fc762cbdbf154b376fc772cedbd4edf845f9943aedbf17ff2b6fc7ffccdbf595f236fd837cf5bf174d2d6fc319cd5bf0857256fc5bdce5bf0bef296fc2e7cc5bf08bf216fc5afcf9bf15bf2e6fc5efcd9bf0c7f266fc5b7ce9bf0b2f2a6fd533cc9bf629f226fc77d4f1bf08c52c6fc22f4d1bf3205246fcdfe4e1bf4e1f286fd263cec3d60df84519037e12c67f5f8b4997d7e10da6f5fbbaf93d7e126a631cbbafc5ffcaebf1fff33afc55848ebf1ec73dafc5f1cb6bf1f2735afc5a9c96bf086739afc599ca6bf156731afc5d9c86bf0ce73eafc7b9cbabf15a736afc77d49abf0ba73aafc5534aabf320532afc8f148abf37f93cafd387c70c9595f84009a57e3f62495f84369c57e82be515fb22f9857e16c2631ca0afc2004fcbf1fb12f2fc5ffcdcbf1fff272fc5c44ecbf1f112b2fc2244ccbf09c7232fc5f9cf4bf17172d2fc2a5cd4bf1f97252fc295ce4bf0957292fc2d5cc4bf08d7212fc5b5cf8bf09172e2fc22c4d8bf08c5262fc579ce8bf0b4d2a2fc20a4fddd645f8bff9117ed89e785fa82f9617ea99e685fa1579217e157a705f8f6e9f9d2a0bf1fb1302fc228c80bf1fff3fcfc7bc4bf3f096337cfc28b49f3f16493bcfdce7caf3f7e7533cfdee7c8f3f1dcd35cf5ee7e2ffe5b9f8f2a87b72d73f086d25cfc9e141369739f8fff94e7e3f1a639f840090e7e3ffe7d9f86689767e16626d9f8ee69367e1302759f84aa9567e2d82659f8b2c826d28b3f0c013ccfc21c4b33f0ca334cfc2cd4933f081138cfc20a4a33f660f30cfce304833f1de33f4fc29acbd3f0ceb374fc246c9d3f089b3b4fc3424ad3f1fcd334fc79448d3f17893d4fc7b84b53f17c1354fc7b04b9294a9f8afa9ca7e8e3e529f85c690a7ac53f571f063f50a7e3ffe7c9fa4309727e3ffe6c9fab8f9327e913e749fb24f9527e2c9a1666b24fc7ffc893f164d3c4fc5fbcb13f650f344fc57249f41489f84009c27e3f62509f8fff9827e3e22409f84489fc7e14ae5f1f85a69bc7e2bce4f1f8ae49dc7e49f20cb0ab8fc7ffcce3f2c47045f51c7e10027b1f8fd896c7e2ffe6b1f8fff92c7ebdde731f8b8894c7e3e22631f844890c7e2ee27d1f8fb89747e11e26d1f84e39347e2fce751f8b8b9547e152e651f8fcb9147e14ae791f84ab9647e16ae691f846b9247e2c02711f85809447e14e2611f8b6b9047ea43e7e1f84cb9787e3bea6e1f9bfc9a87a9c3f203506365d87e1946561f9c329987e59ca461f84fe9e87e16265a1f85c1897e2d43f0ac5250fc20f4e43f16791d0e5487ef3de621f85889087e11667c1f86599707e15666c1f85e99307e3fa6741f86199507e19e6641f8af99107e1016781f86659607e11e6681f8ff99207e1496701f8fd99407e3b16601fb8f79007e158a7fef841e97fbe2cf26fefbef793fbecbde77ef843695fbe116267ef847291fbe108a7befb1f796fbe3eda6bef8f7492fbeb9ba73ef8f2a94fbea38e1638b1f7c21b487df580f0fb65f7be2f325defac709b7be3cb24def84349d7becbde55ef8b22822c2cbdf15e722f7c20a493d979ef8b64967be2b9269ef8af3927be2d8a7eeeb8f7c21b4a3df64d530f7c32cc83df1fd337c75fbbe107a778eaf77c31b4dddf0ca32777c5ffceddf1fff2b77dfdbccddf16032377c780cf5df0ce32d77c339cd5df0b1f2577c5efce5df0aed2977c758cc5df09ff2177c75fcf9df0bff2e77ceed4d9df7dcf2677c2cd4e9df1fdf2a77c77d4c9df0ac52277c20f4f1df16792c77c2c8cd1df08472477c311ce1df086b2877c29acc1df09072077c5a1c69c17f6f8bff97dbe3ffe6f6fa9b793dbe2ace776f860f95dbe2d7e676f8fbf91dbe3cfe7b6f9dda96dbefb9e6b6f8eef92dbe3bea770eb9b7d3ce42bf9536f860098dbe18da436f8bff9f5be3ffe5d6fa7379b5be16524d6f8b949d5be2f8e556f8413995be102e456f8f3b9e5be12ee596f8b7b9a5be3dee496f8afb9c5be181e516f8587985be776a416fbee79f9be158a5e6f841e9b9be660a40a0a737c2004ecdf1fb12b37c21b4ccdf426f2337c7584f4df64d52d37c22ccd4df0cb32537c2f4ce4df1fd32937c332cc4df1ff33ed2509be18027c6f8636971be2ffe6c6f8fff931be875e746f842a951be18aa646f84d3911be3d2e786f8477961be15de686f85cf921be2f3e706f842f941be2abe606f8b76901be19be7faf9dda97ebefb9e77aeb7d7c24c49f5f3c271afb5debe2d3e57af8efa99ebe194647af859a9eebe158a5bafb1509aebe2cf24bafa4c79cebe622e53af9abb98ebe56b23676a1d7c5ffcfb5f1fff2ed7d06bcdb5f174d26d7c77bceb5f0cbf2ad7c76fccb5f0a7f22d7ceed4f35f7dcf2cd7c7b7cd35f1df524d7ce5d4e35f0ac528d7c59e4543961afba6a828fa835f552f3f57d5cbcbd5f0b113757c22cc9d5f0cb33b57c2accad5f0bd33357c7f4c8d5f0c333d57c774cb55f178b3557c332c955f1ff33957c292ca55f1d8b3157d2d3ca95d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c35a20c5b0da8831e1d4a20c59a5c883a8415220d41d588830bab4220c7eadf08317ab5c20c21adb0830b9b4c20c766dd0830a190f4c6a107fe020bb0e420c5ffd1083b0417820c31e51301b041e3c0b4107530290418438b81062ffea041869fb01063c5a80418418bfe06aafebf8185d8b7e0614d69f818bf5bbe061236af818b4db3e0615f68f818bd5bde06175ab7818be6b5e06179a97818684b9e0661aea78184f082b238f0317ff43c0c7685f70350755dc0c7985b7030a994dc0c2eadd7031fab55c0c31ad970317ab45c0c21ade7030a6b59c0c7dada70317eb49c0c796dc70308fb51c0c781d87030a9b41c0c246dfb030a5b5ec0d63fdbb030c4f4ec0c34fddb03cd8156c0e46043b61cd818438a36063c5af58185d6ad6061312d5819b42a56061a12e581c2c0a960610b2c5818ef09e2230b030c6d7cc0c328d73030b356cc0c5b65330309d974c0c324c50f1a9818bffb2607a30289818627bc606d62a58fed8c0d08942fd5d181e0c0bba032303087170c0c78b5430317d135367060610e281818bffbfa061a7ebe818f16b7a062fa29e81a336955fbdd030c015740c31b59d030ca34740c2ec5ed0317eb5b40c7fadad030c1b4b40c5eadcd03086b5340c59ad8d030bab4340c566df5030c5b5d40c236db5031ddb4d40c791dd503095b5540c216d950316074540c7d05e5030a695940c5a65a503165d4940c30f5c503159d5140fd20585030bd94140c2165f9030a195e40c7b65b90316154e40c2295d9031ea55640c55e599031de34640c270c1309f4818bffad207f2021dceea40c5ffd290315ff7240c5ffd4903c7016240d9f1509031dd37c40c20cd71031e336c40c2f4d31030c337440c24cd510308b36440c5fcd11030c4b7840c79cd61031f8b6840c7b2d210387017040c313d410332356040cf80501030d2520477fc061802bf018bf5b7c0618369f018bd5bbc062cd6af0185d5b3c0610b68f018fa0bdc0614d22100db80c3005ae030a474b80df8c5ce03166b5380c7a849ae9c701ee80a1c0618f2d500fd80c3005760309fb6d80c5fed360317ab7580c25ad560317eb6580c79ad1603507538bf7cc0618dab301a818b4c063e4693018ec1b8c063c3aa3018bfdb0c068ed6830184b5bf4063cd65074de80c7da4ec0ddd018bffb28033a0317ff7680c26e55a0315b96680c76e51a031dcf7a80c313d6a030cc57c8075406ea5e5cf4ca80c977c3f55e501acbfa94061862c5018bf5a140670321d84fc80c328d720317ff6c80c2cd532030d3f7480c78b55203557f6480c29ad1203169b7880c7aed62030bbb6880d1d2522030d357080d1dd5420315636080c25d50203788913607f806ce4e1622df00c9205bc030cc54f00c5ffddc0350755700c34fd9c030c014700c21c5ec032d655b00c23edac030afb4b00c5eadcc030a6b5300c586d8c03081b4300c2ec5f40317b15d00c5545b40309514d00c7d05d4031dd106846a806aafe0d3ee500dc0fc189d8a018efabc806fd7e8400d900c262da4031d8b4900c2f4dc4030c335100c29cd84030ab33e2660806708afc018b8caf006df1adc018fb4a7006ee5a0800f600c312d58030a4b6600c2f4d18031fd37a00c29cd68030cb36a00cfa341a2194018400b9006a90ea401aa268260388036f8d3b9661006198af8018b3cae006591ad801a33fa60064b82e8018f1daa006cc7e0d3ae400c5ffd100317577800c77d42b2db0018bffb4006b1fe9001856fb80063bbea0018fefb00062eee80018b4f9fffe3dbe5fff8ed39bffe3dde4fff85ef9dffe837e57ffb46499ffeaafe47ff8b3c9effe14d65bff86759affe12364bff844d9cffe15f653ff8aa398ffebbfe43ff8bf29f7fe3dca482eaeffd3bfcdbff17eb26ffc306cebff17ab2affc59accbff0bab22ffc216cf3ff50752cffd7f54d3ff519524ffc2c44e3ff08cf28ffc22ccc3ff0cb320ffcf154fdff0bd32f7fc7f4cddff0d253fe753bfe3f6276ff843895bfebfaa66ff858891bfe11667aff865996bfe17a66aff8fe992bfe14e672ff8eb994bfe89fe62ff868490bfe3f127cff8696973fe2fa26cff8f78933fe175a74ff8ed8953fe1a4a64ff84e68879289ff5bd13c7fc25443b6158ff84519a3fe194648ff8bff9c3fe3bea50ff84ff983fe3ece40ff86079fdfe123e5f7f8aaf9bdfe3b7e4f7f8fbf9ddfe1a7e577f8f1699dfe198a477faabf9edfe14d65b7f857d9adfe2a8e4b7f85d69cdfe139a537f85e698dfe3bc6437f8b499f5fe3c225d7f99d89b5fe11664d7f8b5e9d5fe17a646f2aabfc31accaff081b2cbf515fe2ffe643ebcbfc2a5ce31d597f86009a5fedea2497fa83a97392e2ff28d90bd8545fe18da617f8651905fe3c067e7f8481979fe16de6e7f8f16939fe1862767f8bd6959fe131a667fab10823ea8cff2c8d313f5e9fe2f4e5a7f85939a9fe124e4a7f8f169c9fe1862527f8ea89e1fac4ff7e3f213fcc814987d7c7f8600971fe10e26c7f8548931fe2d22747f8acb951fe3bce647f8f16911fe1052787f8ed8961fe60f217acb43fc565c90ff1de7383fc78b4a0ff0829303fc5eb480ff0cc53fdfc2becbf7f207930c75befe2cf24fbfa9df9defe3c6e57bf8eef99efe3fbe47bf8b4f9eefe3dbe5bbf8ed39aefe3dde4bbf84149cefeee7230bea9dfc3004c77f0c6d21dfdbafcfb7f693f2edfc2154db7f0c5526dfc269ceb7f179f2adfc797ccb7f1f5f22dfc58dcf37f37f92cdfc20a4d37f265524dfd73243e9d71bfa0df946fedd7e61bf8662858da837f0cc50f1b5fafe681a5ebf86628575add7f0c6d275fc328ced7f40bf2b5fc580ccd7f0903235fc2b8cf57f16e32d5fc5b9cd57f0aed255fc5cfce57f16b7295fc78b4c57f0829215fc3314f97f17ad2e5fc23ecd97f0cfb265fc2bece97f17ab2a5fc21acc97f0a6b225fc2eacf17f161b2c5fc22ecd17f0a7b245fc206ce17f6f51285fcaa1cc17f17cd1c0a502feee1e7f3fb39f97cfeae7e6f3f866293cfe186e773f859b9a8faae7f0cc50ee359cfe1802473f84389ecfed27e) (ReplayFast.packedGroup 6 0xdfa1bf3aa7e864132efa185e9abe863ba6cfa18ad9a3e8614e6f7a185b9ade863c16d7a18515a5e863e56e7a184d5a9e867d1ac7a198f2a1e86781afba18659aee861566dba18b59a6e863fa6eba18619aae862c66cba18599a2e861366f3a18eb9ace861616d3a18525a4e861696e3a184e5a8e861a56c3a18b45a0e875d42fda18472af686188adda18be1a76863f86eda1db90b56835b43091304b1736863f628da18f78bd686b492b5a18b9a83223ab4308014ad0c7ec5cb43086d52d0c228d8b43098142d0c2745f34309555cd0c28d5b34366a14cd0c7db5d3431ef154d0e4685934316c144d0c2675e3431f0958d0c32f5a343dea1055a646861002e1a18436a86861146c1a18660a0686193afea1be13afa862d6adea184b1a7a863b6aeea185da8214b5d4308016750c7ec51d43086d7b50c228d6d431fff6b50f82852d43c2a17350c7bc54d4308516350f8a850d4309817d50c2555754316c16d50c7db535430c9d7550c5a75554309b56550c308d15431dcd7950c784d65430aa36950c2855254317a50ea178a863eaaa2a1b700828d3854308014150c21b5f94354655e50c7ec5b943086d4e50c228dd94309555650c7db5994384a14650c5b05e9431f095a50c5c25a94309b54a50c2855c9430cbd5250c22758943262104b1612861002f8a18fd8ae28610dad8a18451a62861982e8a1864eaa2862d3ac8a1be13a2286136af0a18611ac28612c6d0a18444a42863b260a14f050c200541431fb16050c21b501438f217f90c7bc57e436ca56f90c26053e4309557790c7e455e4316c16790c5ea43ed98f218436bdc87ae42b7218faa8cda3ae4308014b90c21b5ce4309815390d31f58e4309554390deae5f6431f6d5d90c25e5b64309d14d90c5ea5d64308835590d9a8596431f650f7c62c862ffef32185cfacc862b7ed32186629dce32643703f0ec778c86113ea321c810b0c862d8a8321853cb3483fa43d9215e90fb485ba4308014e90d36341301ed218faaab48646d2380ce690c21c51a430ca37a90c2f756a4309dd6a90d387d2a4334217290c77ed4a4317ad6290c7eb50a430a6b7c90c246d7243154762107648722429921862ca1883d24317ff5490ddc3c3efdc9218662a2486681afa20f890c7d5418e9b121b81f8793ba24321b52bc664487d802e121f2e0a84862fcac1218472a04863dcafe218522af8861a22de218459a78861966ee2185e9ab8863fa6ce218ee9a38862be6f6218405ad8862f16d6218f95a58861666e62184d9a98861796c621a9b7a188617329400fd10c300574430c6d6d10c5ffd3443ec217510c7e55544308556510c29551443155f7910c59e56443708f6910c29ad2443167b7110c75ed4443099f6110f7085044308717e10d0b4578433d6517c7770862f9a9c2184a882433d84317ff5610f408598430d3f4610cfbbde84338a92abf6d0861236d421857da50862a8ee4218bd6a90863f5ac4219d9fa10861992273efc10c5ffd704309b96c10c56e5304338c17410c773d50430a6b33fa72086e11e88218535bc0863bf6b0218623bbf03a0431679185f640861a3ee021b81f8323b40431fb16010c21c500431f897fe0c5d257f831ef16fe0c76c53f830d2510f27bf0618daafc18f91b3f062e468fc1f9e0bdf070f82b7c18bd6b5f063f5a97c1ae87b9f063c8ea7c18bd5b1f06190e20acc3e0c328df78308fb5de0c5bedb78317ab4de0c59add7831e4755e0c7a1d97831de345e0c344c2ff9f3c18651acf0614a6d3c18629a4f062f5ae3c1910082ff347830c0161e0c31b5078317ff7ee0c56d57b8381c16ee0c21553b830c5576e0c29555b830aef66e0c5e7d1b831e5f7ae0c557d6b831f5f6ae0c59052b831df562e0797061002a5c1de80b10038b83167942e0c2045f383099f5ce0cb595b3831e2d4ce0d7325d38308fb54e0c5ead93830aeb44e0c56ede383097b58e0c23d5a38342d105f06470610e2e1c18651a87062c36c1c18f238f40303830c6d7f60c328d7d8317ff6f60f95053d830a1d7760c7ff55d8316036760c780d1d830ce37b60c2b8d6d8316e36b60c235d2d83160f7360c2c7d4d830b5f6360c5efd0d8308ff7d60c758d758309ff6d60c77d5358315f57560ecd05558315b96560c5f3d158321c17960ce16565830cc56960c21c52583b7417160e130545830d096160c8e65058308fb7e60c5ead79830bab6e60d41d539830c017660c2cd5598308fb6660c2bed198317ab7a60c29ad698316bb6a60c56ed2983081b7260c34d5498317b16260c59459e8184c18600be30610e2b8c1859ab63062c3698c18f0dba3061236a8c1868db23062f5688c18435bc30614d6b0c18b35b43062fd690c1847db83063b76a0c18635b0306137680c18fd6bfd06a0eabf41869ab7d062f629f4184c4bbd065872af418aa8b3d063e828f418af0bdd0613420cf4dba0c21c5ae83db414ba0c3425ce83161b53a0c246d8e8317ab43a0c29adf68317eb5da0c31acdea1db418438a6d073a82eb41b7a8aad063b62cb4185d5a2d061312f3418bd58ef636683b54169a0c2ffd26830cc571a0e350546831da161a0cc365068317ab7ea0c586d7a83ed416ea0c2ec53a832b99040d7b5062e7ead41aabfb350671529180c6a0dbefdea830c4528bf6d5062d8ad5418591a550657320c46f2a0c5ffd4a838a0162a0c7bfd0a830b577ca0c203d72830c0f6ca0c787d3283091f74a0c257d528315bf64a0c76fd1283177f78a0c7dfd6283be0168a0c7bd522839d0170a0e0505428315ff60a0c5b15a901814185e1bf906198abe41e420b79062ffe9e41cb20bb907e082ae419c60b390614d68e41848dbd90615f6b6418bffb590723020d3ecb20c21c5cc830c6d5320c328d8c8317ff4320dc8c5f4836b155d20d63fdb4830c4f4d20c34fdd4830c795520c78b59483557f4520c29ade483091b5920c5a6da4830afb4920c551dc48316c75120c2eb5848317cd4120c2f35f8830d095e20c778db8830b654e20c2b25d8830b755620c278598831de14620c754de883))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc597ec8c76857b2328996ec8cfa348ab59d918651bb6462acaad9184cab36461a5a8d9185d6bd6461926b591f2c8b564619be95918be896f53cb235cf552c8da4958b236b155890616461756f9918575ae6462c36d991864da66462b36e99184bdaa64613f6c9918583a26478322f191c8c8ac646a0ead191b90a9465323230c0170c8e824418d9a1919f468f03383230d2d5748606461946fe91869dafa462d0ede9184caa7a46112615fcf748f2a4418d9ae918636b3a4619468e91d848bda47b122b691e248b5a46718296918535b9a463ef6a691857db1a461a0e86918b43bea46175aba91c548b6a4661ae9a9185b2baa463e26aa918afeb2a462aba08fcc548c3005e5230c6d5948c328da5230b354948c2045c5232a215148c558d8523082d4148e5245f9231fe15e48c7d05b9230ac94e48c5545d9230bd15648c5ec599230a194648ffc05e92308ed5a48c59f5a92317bd0afe652461802e4918ee8a924615420ac8e248c300509230c6d7c48c20457123164164487624618da98918408ba2462cc2a891a83ab22463fc288918ef6bc2464e8a0a18d848c3005a1230c6d4848e0245c12350755048c215581230a552168602461802ff118438afc461946df11859aa7c462b32ef11fe88abc462f36cf118fcda3c4610b6f7118435adc4614d6d7118b35a5c462ef6e711869da9c4615f6c711860da1c46148efb1185d6aec461762db118ee8a6c461692eb1184caaac461926cb118416a2c462aa2f3118b06acc463e82d3118f918337b26231f9b7188ce305462315996188c7a3d06231da1381f7f446a44a1598de88c3005ba230c6d4e88c5ffdda230a295688c2ca59a2317294688c7ca5ea2317e75a88c79ddaa2309774a88c75ddca2316f75288c7bdd8a2317f74288c7fddf2230c0f5c88c783db22317814c88c2905d2231eed5488c5ddd92230cc54488f3845e2231da15888c59e5a223268d4888c2e6dc223085b5088c5ead8223166b4088c586dfc230c1b5f08c2ec5bc2317b14f08c21c5dc2317d15708ca3241a11ce11ebf0a38461372f6118adcad8463b72d61185dba58462b6ee611e008a98475822c6118ab2a18472422fa1193a8ae8462dfada118f7ea68461972ea118eadaa8461a5aca118bd5a2846175af2118fb5ac8463cb6d2119b4282763242308717108c2e6d44231f9b6108c5ead04230a6b7e08c756d78231e476e08c34ed38232e297608d8174a321ac118438b3047d0228c1193a8bd0461736b4118bcdb50463f3694118bd5b904610d6a4118535b10462c36841184adbe046b242b8119360b60461a1298118ac48ad83d02308115408c5bf590231efd4408d7345e02316a55808c7b65a0231e5b4808c5eadc0230aeb5008c756c6c19c011847da004619f6ffe1857daff862f56dfe18435a7f8614d6efe18eadabf8612b6cfe18fcda3f864ea2f7e18b7eadf863dfa5d68ebf0c328d2fc3542573f0e5b854fc30b0f63f0c20f50fc316797df0c9d4577c30b9b6df0c5e6d37c31f9b75f0c216d57c317ab65f0c21ad17c30a6b79f0c59ad67c31d5b69f0c791d27c3095b71f0c241d47c30d3b61f0c2bed07c316877ef0c291d7bc31f236ef0c5c8d3bc30b0376f0f97855bc30bad66f0c294d1bc31de37af0c344d6bc317136af0c7b652bc3703f0adb797861146a5e18651b1786166a85e184e6be7861626b9e18ef1b67862d2699e18fa1ba78618a6a9e18b29b278618ee89e1865cbc7862bfab1e184cab4786176e91e1845eb87862f7aa1e18512b078618b281e18452bfb863f6ebee18bc2b7b868ab69ee1860abbb867d1aaee18539b3b862ae68ee185e9bdb861266b6e18b55b5b861556ada0cb70cb95500c1e6e1f5708258b4dc31f2b6370c2aad0dc30bd37d70c24cd75c308b36d70c55cce8499ae18696a4703d5c3086d5570c7c0d95c309254570de71c1225f2e1e690b208365c308716970ed084194592e18bffb8b8769c2a2e1ebb0b0b863dee82e18bcfbf386137ebce18edfb738610fe9ce186629f8fbd9c30bb95670c298599c354254670ce115e9c3806142706d3862ffed4e184bba538615dee4e18b0fa9386123ec4e18f8fb3d8309c30a617c70cb8e571c3b2016c70c86d531c3d1217470cf03551c308e56470c291511c31f857870c22cd61c30cb36870c2f4d21c31fd37070c774d41c30cf36070c57cd01c3080b7fb0c5e2d7ec31f2b6fb0c2ccd3ec309b377b0c292d5ec30bcb7e9073d86198a8f618b3ca6003eec30b4f5bb0d20ac151dd7618636a5d8786c2e761860ea9d86143ac7618662a1d862e7efb61aabfaed87d6c2db618535a6d861a5a2b20f5b0c21c556c3557f65b0c29ad16c3091b17ec7cd861802b361841eb4d8616469361bf18b8d86a062a3618f90adc0386c3e92141b0ef5859241fd61b81f8305b7ac308716eb0c328d3ac317ff76b0dfafd5ac3a16166b0c557d1ac30cc57ab0fe5856ac30a6b6ab0c246d2ac30afb72b0c551d4ac317ad62b0c7eb50ac30d2d19907e5862ffeaa00dcb0c21c5b2c309fb4cb0c77edd2c3723154b0c5ead92c30a6b44b0c5fade2c308fb58b0c246da2c317b148b0c5eb5c2c337510fd668587acc2d320e0b0c56e4dc498161fe30bf9861372be618adcb79862ffe9e61eb30bb987a642ae618ee7b39861a7e8e618662bd986cfeab6618535955fbacc30c014b30c21c5ccc30c6d5330c7e558cc308554330c2955f4c3099f5d30cfbbdb4c308fb4d30c33edd4c317ab5530c21ad94c3161b4530c25ede4c30a7b5930d0b45a4c3dc210684649862ffee2618aafa89862bfec2618662b540304c3083d066f7f1862ffebc61f630b71862ebe9c61e99087bfbd8c317ff5630ed18598c3169f4630c2f7de8c341bf3b9c6d1862ffed461d230a51862cbee461e99085dfb48c38b216230e418508c3f0617c30ec80570c37e756c30c86d530c33c0d7430c2acd50c30c336430c552d10c31fff0fc67c1862ffeb0618477b4187c6421e1ec830c5ffdc0c380615030c23bd80c3d3210f0f6018610daffa1aa12afe876402) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9b1ac5db26c6a45289b18b9cbc6c62f3a15fcd8d8c31b5a363507548d8dc855c363519550d8c5665836358bb40d8fba45fd631fe95f58cfde42bf9deb18438a7ac618daeeb18651abac6166aceb18ab1a3ac62aa6f6b18f29adac6132ad6b18afea5ac63d12e6b18b52a9ac62f7ac6b1d890a1ac62f3afab18ed0aeac6a44a2100ed58c31b535630ca37558c2cd55563acb16558c558d15630a537958c794d656317236958c211d25630c477158cbe9d4563086b6158c29ad056316a57e58c241d796316876e58c57f5396317bd7658c5bb52da1acb1d058b32c7faa28cb1d458bd2c62e46b4b18546b52c7496294b18ed8b92c612a2099ed258c21c589630a8d4258c76c5f1631e895c58c2655b1631e3b4c58c5eadd16309fb28676a2c61946c8b18fc3a22c6188ef0b18bd5ac2c614d6d0b18f23a42c61a76e0b1a5ca8778b416316156058fa4c5aa0180b18636bfcc61946bf31f598b7cc63bc69f3197d3bbcc63c8eaf3184a3b3cc62a8e8f318b91bdcc63e46b7318bd5b5cc610d697318535b9cc63cb6a7318643b1cc614768731aa70becc61586bb318adeb6cc63f3a9b31b7c8962ebd6631dbd5598f4cc596630a6b4598c311de6631f235998c7a0ca9c1d3318b1da4cc63e0ee3318b43a8cc6118ec3318afea0cc61526fd318ac1af4c63d06dd31d298a74c62e46ed318fc3ab4c6cc42cd318bd5a34c6b176f531f748ad4c611b6d5318eeda54c61862e5318abc856134a6308716298c230d0a630a8d7c98c23f5726359756c98d6485326316890ed87a4c61802a9318636b24c6194689318fcabc4c614aab131eb18b44c614d691318aa3b84c6118ea1318ef1b04c79c6281318bd0bf8c6cf8abe318430b78c610669e318619bb8c63ce6ae319f4699f239c6331a74718c2a4dec631dbd5b18dc0fc3d1dd6318b3da58c7b842099ef318c30054c630c6d6318ebb450c631f957d18c215574630a556d18c5bb534631ded7518c337d5463a3d16518fef4514631da57918c58556463a2316918c29ad24630c477118ff0c43e45a2318651b08c615f682318aa39c0c3f8631fb15e18c328db863081b4e18c7e6dd8630cdb5618c276d9863167b4618c75ede8631d875a18f7085a863cfd14a18c2eb5c86308fb5218c5bed886317ab4218c59adf0630b075c18c791db0631e874c18c778dd0630be35418c344d906315fd4418c23f5e06317395818c5665a0631da14818c7a35c06308d15018cfa55806308a34018c7b25ffa33fcd5fe8e9b85bfa308b34fe8c258ddfa30bd357e8c28b47699cfd18438a3f461312f7d18fe6adf463b62d7d18bd8a5f462c86e7d19f10a9f462ff2c7d1844ca1f4618d29310fde8c328d77a361d56de8f2d4537a31de375e8c29ad57a31e4765e8c59ed17a31d8779e8c311d67a317ab69e8f708527a31f2371e8c78ed8ba1a3d18651b0f462ac683d1c0e8bf747f3a2bdd185d6b774619f69dd1857dbb7463df6add18435b374614d68dd184b5bd74614f6b5d18ac3b5746188e95d18b9db9747b842a5d18f91b1746132a85d186528590bf3a308715ce8c2625b3a30b894ce8c2655d3a31e3b54e8c34ed93a3173b44e8c5eade3a30a6b58e8c25ada3a31e4748e8c206dc3a30c4750e8c7bed83a378310ed8607461946fed18b29afb462e46ded18fc3a7b462f56eed184bd85a335da3e6d16768ce3051da30a6b7b68c2bed6da30bad6b68c5f343e7d96d1c9b083003cda30c015368c328d8da39ad14368f1345f5a3acd15d68c594db5a393610b9166b4618daead18651aab463f9acad185d6a2b4611f6f2d1857dacb462df6d2d18bd5a4b4614d6e2d18b35a8b4613f6c2d18623a0b463d0efcd18b91af3463e46dcd18689a73463d06ecd19b96857f359a3b4d16668c2eb519a308fb7a68d633c15f5b4d18438b5346171294d184cab93463c76a4d1ac67834eb89a30ca34268c90543bc5f8d18438ae3461a12d8d18b0da63461236e8d1858daa3462f56c8d18535a234612d6f0d184f5ac3462fd6d0d1847da43463f0ee0d18efda8346168ec0d1fda8a03467182ff518600afd461946df518fc0a7d4619beef518b91abd463e46cf51d3a8a3d4614a6f7518ef1add46151ad75184c1a5d462b06e7518fa8876c34ea30ca363a8c2eb50ea30b1310b97ed4704c225e4dda8c21c5b6a309f14da8f3945d6a3083d55a8c337cee71cb51857da2d4654420bacf9a8c328d66a3171369a8c260d26a3158371a8c265546a31f5161a8c24ed06a3086b0af57f5461946bd518bf5b754610369d51850dbb5462f56ad518535b354612d68d518f23bd5461a76b5518b23b5546d9aa1de2caa8c31b5caa30ca352a8c2cd58aa3895142a8dc8c5f2a37e315ca8c5c8db2a31f234ca8c2c4dd2a31de354a8c20b592a30b4313fa6254610e2f1518651ac546166ad1518ee8a45461692e151a818a8546132ac1519510a05462e46fe518f91af9461926de5185a1a7946105aee51f980ab9462f0615a4e728e16451ca317ab7b28c7dad6ca317eb6b28c796d2ca31fdb7328c78ed4ca30b7b6328c23ed0ca31f877d28e764574a3d7916d28ce30534a30a6b7528c7bad54a3169b6528c296d14a315477928c216564a36b156928c31b524a30ca37128c2cd544a3bf916128c2eb504a3b4517e28c5c8d78a31f236e28c2c4d38a35bd57628c778d58a3082d6628c774518a30b437a28fec044fe9b4518438b51463f9e9451d890b914618b2a451e428b114617a2845185a4be1462edeb85184cab6146513298518452ba1467d1aa851a73d826bb90a30ca34428c2cd5e0a308115828dae85a0a37bd54828c7f85c0a316e15028c2b2580a316154028c2d95ff2332990aec6fe4610e2df918651a7e463e5aef918664abe462e92cf918ef1a3e46132af7918f52ade46cbaab120ebc8c337d2f231f4f73c8c7c8d4f230d2d63c8c21c50f230ca37dc8c2cd577230bad6dc8c2c4d37235bd575c8c20b557230bd165c8c2d251723178379c8c5835672317af69c8c265527231e2f71c8c5695472317b161c8c5e150723) (ReplayFast.packedGroup 6 0xe68985f1a9a263c5ec6898581a1a262b22fa898afcaea261a16da898585a6a2617a6ea898fe9aaa263e56ca898495be223151308a37944c328d65131da16944d9f15251317b17144c774d451308336144c2f4d05130c337e44c78ad79130cab6e44cc79539130c317644c5ebd59130c456644c267d19131d517a44f058569131f4f6a44c7595291321d97244c778d49130a936244c2f8d09130b037c44ce9e412c5b8898438b622611469889cf04ba22611a2a889e584b22263b428889b3e2bc2262f42b0898ee9b4226106690898f19b822617a6a0898619b0226126680898b55bfc263ce6bf098655b7c263d969f09bcbfbbc2663caaf098be8b3c261a128f098b0dbdc262f56b70984cfb5c262fd69709847db9c262f62a7098ea8b1c263c5e8709a4e4bec277fe2bb098b49b6c26125a9b0984b1bac26175aab0984e6bab83961308714584c228de61308115984e0185a61315b94984c76e5c61308155184c339586130be54184c7d3dfa131e8f5e84c30c5ba1317d14e84c5ebdda130d095684c586d9a131e1b4684effc5ea1317ab5a84c21adaa1316934a84c24b5ca131e3b5284c23ed8a1316eb4284c2d6df213157b5c84c2655b2130bad4c84c5f85d213168d5484c2295921309cd4484c7ae5e2131e435884c78bda21317694884c2215c213170b5084c7c2d82130bd34084c7f4dfc1316ab5f04c2b2dbc1308ab73706782610e2ee09ed04ab82700c2ce098edca38263d1ef609c304ad8277fe2d6098684a582685a2e6098696a98263af6c6098535b2d430c130ca37d04c5a4d7413156359047682610e29a098ed0ba8261762aa098bf5b28262f568a098b0dbc82612f6744cd904c7ec5a41308a34904e0185c41315b95104c76e584131fe54104c2055f8131f4f5e04c7a3db813092d4e04c7a35d813097b5604c75ed981317ab4604c29ade81317eb5a04c23eda81378154a04c9b05c8131db15204c2eb5881308a54204c7e25f01315915c04c2735b0131e2f4c04f43c5d0131ef15404c29cd90131e734404c55cde0130bd35804c30cda01309334804c5aadc01316cb5004c2aadcdc1c0098400a0026f1920980fff8c5eacb47dbff18651b7fc62c369ff1858dbbfc62f56aff184b5b3fc63c768ff185a39d183efe36ced048d6dfc6e46225e4ebf8e9fc52fe30a9773f8f54042dada7f18438b1fc6194687f1c4f8befc62b2abbf18acfb6fc63abe9bf1854fbafc611beabf1841eb2fc71be28bf1efd8bcfc7a0e2b3f18ba4b4fc63e5a93f18664b8fc7faa2a3f18ed8b0fc6f7aacef0c1f8c21d5fbe3164b5ef8c792dbbe30bd34ef8c7f4ddbe308b356f8c59cda801cdf19f8c878431be308717af8c27c56be30ca36af8f9b452be316ad72f8ea1c54be30ca362f8c58550be315537cf8e02c4b3f1b9f19600b67c62ce699f185e9ba7c63fa6a9f18625b27c63c965ff8c4f8e7bc5e3e30b9f58f8f540418fdd1f185b2a47c61946e1f18675a87c614b6c1f18aada07c62a8efef1842cafbc63bc6def18ede8ea4b3de3daf17778c5d7d5de3d5010eff73bc671828ef1cb68bdbc614d6b6f18f91b5bc62a8e96f1f9a88778bcde30d0b5378c2c2d8de30bd34378c7f4df5e30a735d78c32cd4321daf1ec38a6bc62b72eaf18edcaabc61772caf18ff2a2bc6102af2f18672acbc613cad2f185f2a4bc7d6a2e2f18600a8bc618dac2f1c238a0bc63f2afcf1842aaf3c614aadcf18b76a73c62d3eecf1866fab3c63d1eccf18fa7a33c75ee2f4f1c278ad3c62acad4f18eb2a53c7f1a2e4f1a3a4a93c614d6d630e278c7944942584f18438be3c731e2b8f184f8b63c747a2fbd0cc78c328dd1e3f8d15478f7dc591e315634478ce55de1e30c475878c29acd5d9d0f18451a43c6c9aae0f18459a83c61966c0f185e9a03c63fa6ff718f95afdc63ae64626efb8d1d253ee30a6b77b8c75ec85a1af718616b3dc7eee28f718696be343eee308715bb8c328daee309f14bb8c5a95cee3fb7153b8c558d8ee30a5343b8cbe9c2e45fb718438aedc61946db71f4b8a6dc7faa2eb71d458aadc6132acb718b91a2dc63e46f3718f1dacdc61276d371859da4dc62e76e3718f21a8dc61606c3718bd5a0dc610d6fd718b35af5c612d6dd718f23a75c612b6ed718f43ab5c63df6cd71bc18a35c63bc6f5718ed8ad5c617c6d5718edea55c62b06e5718ac8a95c62d12c5718afea15c63c5ef9718eecae5c63f7ad9718654a65c66192548ef4b8e71c552e30be364b8c76f512e3917178b8c211d62e3086b68b8c29ed2c6191718b91b85c63e46a1718f21b05c6160681718ac1bf9c63c5ebe71cb38b79c614d69e71848dbb9c61a76ae718b43b39c6c1b28e718afebd9c63b42b6718fdeb59c69a1a548ecb38c21c5cce3081b5338c7e6d8ce30a8d4338c2ec5f4e31db15d38c7685b4e315914d38c5a25d4e3a2715538c57f594e30a874538c21ade4e3095b5938c7765a4e30ca94938c57e5c4e355a10585689c63f7ac2718b9ca09c6a91efc7193a8af1c617a6dc7186548832338e378157638cbe9d58e30a6b6638c5c8d18e31f237a38c206d68e3167b6a38c761d28e30a8d7238f708548e31db16238c79442c858471ea80be1c63f9eb871a4158793bb0e3cfb14c38c5a7dd0e3d501041f6a1c710e2c8718529abec310e3fd517838ea2c560e3a4b10b91741c6718290718535b81c61076a071869db01c63ef68071857dbfec62a8ebfb1caa882eb3bf6308714fd8c3425df632a35048d6bec72da21722e7d8eed451f63f8d17bd8c2c256f63eb516bd8c21c52f630ca373d8f98c54f6316ad63d8f6ac50f630cdf7dd8ce30577630a6b6dd8c7bad3763091b75d8c296d5763155b65d8c5d6d1763163b79d8c34ed67630d0769d8c7c1d2763168771d8c551d4763deb161d8c778d076309a57ed8da3257b6309956ed8ec6c53b630bab76d8c5ead5b6317eb66d8c2e6d1b63f9b17ad8c76856b63b1216ad8ddff52b631dbd72d8d62ed4b63085962d8c30c50b6399310aec7e6c618dab9b185d8b66c6420299b18accba6c61862)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ca98bcebb2a610b62100d654c328d995315534654c778de95368c95a54dc855a953f9b14a54ec6056361e4a99c60a92a614d6c4a9857da12a62a8eb9c8fc54e28a5715316196c54ce30531530a6b7454c246d51530a5b6454c556d1153163b7854c34ed61530afb6854c7c1d215316877054c551d41539b296054c5b7d01530a9f7f94c5f7d7e53aa296f94c26553e53fb297794da4955e5390296794d41d51e530bab7b94c5ead6e5317eb6b94c2b7d2e5317cd7394c25454e530bad6394c76c50e530c312c5d7eca6131ebb298edcb6ca6a84ab000cd94f0ca5d653159f5594c2efd965364d54594c22cde6530cb35994caa3da6530bd34994c7f4dc653164b5194c292c855dc3298400a0ca610dafd29d514af4a6132add298ed2a74a7ea52ed298ecaab4a6172acd29dde4a34a764020a34fa94c7ec56a53086d6a94c228d2a530ca37294fb8a54a5380616294c200d0a530c037c94da32572534d656c94c2cfd325320997494c5f35525309516494c2f4d12530bad7894c29cd62530b736894c30b5225315537094c7bc542531de36094ec6c5025316497f14c2ead7c5308d16f14c5ead3c5317eb0ed87b8a62b72ae298edcbd8a39c530a4f4714da494179df629f514ad8a6d24ad629c814a58a6199ee629a83aa98a62f9ac62984a8a18a61756fa2985d6ae8a62f56da29ac5da68a62fd6260cf514d7d942e1daa298438b28a7f3920ca2c514c7685e4530a615914c21c5a4530c6d4914c328dc4530b355114ce30584530a6b4114c296df853155b5e14c58edb8530d3b4e14c2bedd8530d075614c5a1d985315474614eaf25e853159f5a14c757da8530a9f4a14ec0a5c85316a55214c2e2588531e894214c2695f0530bad5c14c5ec5b0531de34c14c306dd0531e535414c59ad905315fd4414c216de053608f0bde6c0a6132ad029acfca40a610e2e029aafea80a610b2c029a875a00a75f92ffc98ec4aff262d12dfc985d6a7f27fa22efc9ac75962eb5f93087167e4c328d1f9315d97be4c5b656f931dbd6be4c778d2f93155373e4c2eb54f93098963e4ff4450f9317b17de4df4357591bbc98adcb6f263b729bc98ba7baf269056168ed5e4c7ec5979367c545e4c774de79317d359e4c20cda7930bd349e4c7f4dc7930c3351e4c22cd87930c4b41e4c5dcdfb930c0b5ee4c792dbb931e734ee4c77cddb93e5c956e4c5b7d9b931ef146e4cc8d5eb9315b95ae4c76e5ab9308cf4ae4d20ac131de5c98438a97261946c5c9f4e4a1727b392f9c985c49242373933d2105d676726132a99c98ed2b0723d3931fb154e4c228d93931f4d44e4c2335e3930ccd58e4d833da3930a7548e4c5755c3931fbd50e4d2c5c1969c1c98fd8a07263de2fec99f46afb26f1d2dec9d2a4a7b262fd6eec9860dabb261732cec98bd5a3b262cd6f6c985d5adb2613f6d6c9842da5b26a32ae6c99080a9b262b32c6c98bb4a1b277592fac9922785c3b759350eb6d64c29a4e0759ac98600bab263f62aac98636b2b262b2a8ac98fcabcb2614aab2c985cfb4b262ebe92c98b4fb8b27a092a2c9f670b0b2611a282c9e264bf326cf8abcc98be9b732610669cc98fe9bb3261866acc98bb9b33263ce68cc98f78bd3267d1ab4c9d224b53262f4a94c98b24b9326133ea4c98616ba123899380614264c56e5f1931db95c64c7f95b19308154c64c3395d19309e55464c2f9591931f4f4464c7a3de19316a55864c267da193a4494864f7085c1930c315064c31ed81931e7b4064c5eadfe93096b5fa4c236dbe9315db4fa4c75e52491ef498600abd2618dacf49846ea3d262dfaf7498f7eadd27bf12d7498584a5d273292e749c6a4a9d262b2ac7498fcaa1d2614aafb49854baed26173edb498bafa6d262d3eeb49e824aad2611a2cb49c1a4a2d2700c2f3498edcacd263d1ed3498b52a4d26133ee34984caa8d27b842c34998e2824eb06931fb17ea4d9f157a9382496ea4c20cd3a930c3376a4c79cd5a931ef166a4c5e9548918d4992f2bd52613f6b5498bfdb55262f56954984b5b9527fa02c548d2a4c76e41221c5498438a15262fd6f9498f1dae5262f62d9498f448265332931da574a4c58555293d14964a4c2a5cee71894984a88765be293165158a4c2b842f11d149d0a4a45276092e1498468b0523429315953b9c70527e0928149c124bf927a892be498600b792618da9e49da24bb927d9c2ae49c030b39262b728e498edcbd9263fcab649840ab592613ca964985f2b9926ee72a6498fcab192614aa86498f47be9274892ba498fa7b6926133e9a49ee10ba92618f6aa498f3db29262f568a4984b5bc92611b6b2498aedb49267c429249e278b89263c5ea249a45cb092612aa4bbcc124c7ec5f89367c55e24c5f4db89308334e24c7f4dd8930c335624c5dcd98931e734624cfa35e89394490f786d1262ebe7738ea24c5a7cee7194498b24b9126185ac448d224c30c42f5dc4498600a112618daf849bb9cae1263f2ad849852aa6126133ee849ee10aa1262f9ac849853da212678720bacf824c2e7cee71b049dbf8b4126180290498636b81263f2aa049852ab0126133e804984a8bfe27b842bf89b4e8876c3bf130c014fc4c21c5df130c6d57c4ddce59f13159547c4c7e55ef1308555bc4c2955af130a974bc4c2e7dcf13175f53c4c7e058f13164143c4c77b5f713169f5dc4ee225b71316154dc4f3625d713da0955c4e0185971315b945c4c7d3de713156559c4c267da7130d0949c4c586dc7131e1b51c4c246d871317ab41c4c21adfb130a6b5ec4c5fadbb130bdb4ec4c55eddb13178756c4c336cf5a1cd898438a36261146f5898651ad626166ad5898408a56261692e5898684a96262c36c589858da16262f56f98984b5ae6263ed6d9898bf5a66263cb6e989863daa6262e8ec98985a3a26262dc2f189c544ac62700c2d1898adca46263b72e189840aa862613cac18985f2a06263e9efe898f47afa263acade898b32a7a263bb2ee8984cfaba2647b2ce898ef1a3a262f5ef6898654ada2618d2d6898549a5a26121a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0998acfac2661202d0998f80a4266153ee0998b0ca82667182c099dde4a026614d6ff19848dafc661a12df198fc4a7c671e32ef198488abc661392cf19dcf88fa331e3308b37b8cf1c641965b719b492b5c6779d297198ab2b9c66a0eaa719c08c92f9b8e330bd3438cc7f4df633164b5d8cc292cbff1db198fd8a6c661146eb19cb0caac663e9acb198466a2c66199af31985dfacc6612e2d31985b8a4c662dbee319d68ca8c677232c3198567a0c662b72fd19b26aaf4679be2dd198459a7466551eed198f6a885a35a3317a1668cc21851a3367c57a8ccb0056a3317d36a8cc2f4d2a331fd3728cce3054a330c4b628cc792d0a330a6b7c8cc5a1dd391b9198438b646671829919b492ba46614d6a919848db246610768919869dbc4663ef6b119857db44661a1291198ab2b846779d2a11984cab0466a0ea811985d5bf8662f56be198bf5b786619469e19859abb8662fa2ae198696b38663b628e1985d6bd8661926b6198ad2b58663aa2082ccb0cf97a5cc335425530cf70658c3317df430cf2865f433da195d0cda495f651da198438a68663b42ea19acd4aa86779d20d08e50cdac5514330871790cce3056433fb29690cc29ad24331eeb710cc246d4433169b610cc34ed04330d097e0cea065783316156e7477067e0329c1985ecbb067a032ac198438b306619468c199c60bd06614d6b4198f75b5066123694198b4db906615f6a4198aa3b10661a128419d40cbe06616cab8198664b60663bc6981985d6ba066179a0b3ed40cc2045903317d1440cc34b525d1f019c80cac066179ed019b58aa5b832033a019700ccb954bec9a0198436b0066114680198401bffa61406bfe98438b7fa671829fe9b492bbfa614d6afe98527b3fa612368fe98b43bdfa61a12b7e98fc4b5fa62aca97e9de74b9fa697cea7e98ed0b1fa6a0ea87e98512befa7cde2bbe985d5b6fa62f569be98bf5bafa6c9aaabe99642b2fa7a7d28be9845ebcfa63c8ab3e9b70885abba7d31fb149f4c22cdc7d30cb351f4cb21587d30bd341f4c7f4dfbd308bd5ef4c29cdbbd31d734ef4db845dbd315fd56f4cfa359bd31ef146f4c5abdebd31d7d5af4c27e5abd3cb514af4c7c254041e5e98adca97a63b72c5e9fcf4a17a79c52d9e8fcf4c233d73d3692504c7767a610e299e9db74ba7a63b42a9e9b3e2b27a63c6689e98499bc7a63d96b1e9972ab47a7d45291e9b492b87a67182a1e9acd4b07a614d681e98684bfba6e42abee98b4db7ba61a769ee9ee74bbba62fa2aee98696b3ba62b328ee98b0abdba72922a840db74f9ba5add32e554b74d34341995e6e98438a9ba61022c6e9f514a1ba67182fae9b492aeba614d6dae98f75a6ba61236eae98b4daaba61a76cae98684a2ba62fa2f2e9ee74acba61a5ad2e98b0aa4ba61592e2e98ff0a8ba62cc2c2e9ca48a0ba6e42a1598fe74c2ce4e771bce98be89ce53b9d3d1f104ca673a610e2ece984f8ab3a61612cce9ded4a33a61002f4e98fd8ad3a610dad4e98b6ea53a619bae4e9f834a93a746d2c4e98f40a13a63e22f8e98648ae3a6152ed8e98faba63a62c02e8e98fb6aa3a67182c8e9f754a23a61996f0e98565ac3a62d96d0e98535a43a63b42e0e9a83aa83a63cc2c0e985e9a03a63fa6ff698619afda619d6df69844da7da61a76ef6985d5abda61166cf698fb9a3da61a16f7698605adda63be6d76984caa5da62f56e7698ed2a9da61736c769fdb4a1da71292a1a8fdb4c316576d369256db4c7ea536d30b9975b4c585d56d315b965b4c344516d3083979b4c579566d317e569b4c5da526d316f971b4d16cc122da3698400b0da610da83698651bf5a7d2d2bd698acab75a6172a9d698bcabb5a62b3ead69854fb35a777928d699c60bd5a7dd52b5698535b55a63b429569869db95a615f6a56984cab15a7b2d285698aa9be5a6175ab9698be687a7bb2d3a2314cb4c30b507e1e9698436aa5a61146c969859aa25a61022f169ea34ac5a61006d1698501a45a618c6e1698bafa85a62fbec1699c60a05a7dd52fe698535af9a63b42de69a83aa79a63cc2ee698675ab9a61136ce69852da39a62ab6f6698b1dad9a61a76d669857da59a62a8ee66985d5a99a6132ac6698bd5a19a62fd6fa69e134ae9a63dc2da69cc34a69a6149eea69f378aa9a798d2ca69d118a29a68b3ef2698b56ac9a62d5ed2698bc4a49a63c8ae2698b12a89a62b2209f8e134c21c504d30ca37e34da49578d308596e34f31a538d31de37634c5d9558d31dbd62d8731a619468c698aa9bd1a6175ab4698be682cfba8d3086d4a34c7db5c8d30ccb5234c7b2d88d30bd34234c24cdf0d308b35c34c78cdb0d367c5326a661a62b72e8698edcaa1a6a04a170ee434c2e7d10d3efa90f477c1a610dab0698512b41a62d4a90698652b81a6134aa069dbd4b01a75f5280698acabfea6173ebfa98bafb7ea63d1e9fa98fb6bbea63b725424d7d4ce3059f530a6b47d4c2bedef53154755146dea61002d7a98fd8a5ea61146e7a98651a9ea63d02c7a98f88a1ea61922fba98478aeea6152edba98faba6ea6122eeba9972aaaea67182cba98f22a2ea61996f3a98b65acea614d6d3a985e9a4ea61866e3a98aa3a8ea61a16c3a98655a0ea63bc6fda9b909827e37b5308716ed4e7aa53b530a9776d4fd6a55b530b8966d4c26951b53e4a906517d6a7bd52b5a984cab56a6718295a9f754b96a63cc2a5a98535b16a6a0ea85a98675be6a61136b9a98b1db66a615f699a9c4a4ba6a61756a9a98bd5b26a62fd689a98ed8bc6a74352b1a9b492b46a63b2e91a98be6b86a70e520bacd0d4c2cd58353081140d4c7b85fd5317895f54c5f343b2ddea9951a834eb3d539ac97c547baa610e2aea98636b3aa619468ea9859abdaa67182b6a9acd4b5aa614d696a98f75b9aa614b6a6a98aadb1aa62eb686a98b1dbeaa61a76baa9857db6aa61a0e9aa98f83baaa62d0eaaa98aa3b2aa6132a8aa9c814bcaa75952b2a985d6b4aa7446292a98fe6b8aa61312a2a984a9b0aa62f6282a98afebf2a61836bca98bdeb72a62cd6) (ReplayFast.packedGroup 6 0x6698fd9cc20f57673a1990b7f76ce618b2703ecd9cc2005d673086d559ce676596731629459cc78a5e6730929599cc34a5a6730be7499cc29ddc6731577519cc33dd86731df7419cc283dfa730b775e9cfd8e5ba7377394e9cce305da730a6b569cc7bad9a73091b469cc5a6dea730d3b5a9cc5a1daa7385394a9cc56e5ca731db9529cc76dd8a73692504db614e78cb2f939ec9cae4e7aa020d0eec9cec4e532739e39749cc76dd52730839649cc7ec512730ae5789cc2194b7d9b1398438b44e61612913984e4b84e61a12a1398588b04e61166813985e9bf8e61016be39cf1cb78e75c721db6cf1cda495dc73517904db6b8e617b2ce39841ca38e63b4aa818fb1cc228d6c731da16b1cf54052c730d0f731cddce54c7338c1631cd66a50c730a6b7d1cc7bad74730d3b6d1cc5a1d3473dfd9751cc76dd547315b9651cf20e5147309c9791ce9b8564730911691ccc795247308b3711cc32cd447316b3611cc2f4d04731fd37e1cc58cd7873080b6e1cc7fcd38731eab761cc5a2d58730c39661cc20e518731fbd7a1cc21f568731da56a1cc7d95287308e5721cc57f548730963621cc265508731e597c1ccc055707308bd6c1cc26dd30730913741cc229550731f030bdb720e671828839acd4bc0e614d6b0398f75b40e61a769039efecb80e63b6ea039cbecb00e62fca80398472bff661072bfd9a7648202bbfb308714fecc2045dfb3bce957ecc34259fb3eea947ecc7a25efb315895becff445afb37edd28b665f663f62e7d98451a9f67bbb2c7d98ed2a1f663ecafbd98572aef6610cadbd98632a6f66132aebd98f78aaf6614e6cbd98ab9a2f6617a6f3d98499acf661166d3d98685a4f661556e3d9d2a4a8f6612c6c3d984dba0f66114afdd98bdbaf7663e061ef8eeecc7ec53bb3087176ecc20e55bb3080b66ecc302d1bb30bd37aecc7f4d6bb30a8b6aecc59cd2bb308ab72eccfa354bb31ef162eccc7950bb31f897cecc285573b30d096cecc2895dd5199d98fd8ba7661146a9d9d3acb27662de289d984e2bc7662b8ab1d985e2b4766162e91d98fb7b876611dea1d9840fb07661a3e81d98f38bfb663ae2bed98fd1b7b662dde9ed9c96cbbb663b42aed98bd0b3b6610c28ed98530bdb66cf8ab6d98be9b5b663fa696d98605b9b6735b2a6d98adcb1b663b7286d98ff2beb66102abad985f2b6b6691aa1d4ecd6cddce5d5b359a9556cecb6595b31d4f456cda495e5b37e9506476cb661072d2d98bb4a0ba325b3788f716cc7f9545b37739616cce30505b30a6b7e6cc5a1d79b3e8d96e6cf9d6539b398d9766cc323d59b36925666cc753d19b34d0d6a6c7d36618d2b4d9845285b63a9b3086d4a6cc202dc9b30ccb526cc28e589b32e55426cc2ed5f1b31f6d5c6cc7955b1b37af5051a66366f4de086cf46cf9d6551b356e5646cc323d11b36925786cc753d61b3ef59686cc22f521b315fd706cc7ef541b30a39606cc282d01b3160b7facc58cd7eb309336facc232d3eb3094b42ac7bd6610daaf59ba86b3d6617a68f598665bdd663edab7598f2ab5d66c9aa9759978c85ad3ceb3d501044f69d6610dac7598451a1d6744b2fb5984b6aed662c7adb598f1ea6d66127aeb59869eaad662cc6cb598f2ba2d662cbef359dcac8577b66b3080169acff7c526b38d5971acc2f4d46b31dd361acc29cd06b33e8d7eaccf0357ab30cb36eacc7f4d3ab30a4b76acc31d55ab31f5566acf156413018d598459bd5661a22b5598f64b55667d1a95598b39b95663fa6a5598fa5a15638ab309550b5a615663ffef9598b16829d372b391596cacd9f1532b31dd374acc5f4d52b30bd364acc7f4d12b30c4b78acc792d62b30c7568acc57542d699159bb9cb85662c32a1599c60b056614d68159869dbf967f4b2be5984e7b79662b729e59e32cbb9661472ae59861cb396615ca8e5985d2bd9661a22b6598459b596617a696598679b99662c96a659f89087ba38cb3080b432cf77c41815fa59b492ae9663f1eda598edca6967a4b2ea598512aa9662c4aca5984caa2966115ef2598ab2ac9663aca459ee92cd684524b31559712cd81dc7d19a2598600b09663f6282598438bf16618dabc59ebf8b716617869c59f7a4bb16739d2ac59e0ccb31662b2a8c59842abd16614aab459854bb5166173e94598bafb91663f02a4598b20b11662dda84598b4fbe167c332b8598fa7b6167cf3298598684ba1663f12a8598ab2b21672f328859ebccbc1663fcab059a168b41662fa290598696b816612f6a0598ebdb01662f5680598535bfe662fd6bf99e5a8b7e663b629f998b49bbe670c12af998ac8b3e665caa8f99e878bde662d96b799925c87bc3af3354254b7065e662fa2da08f3ccc20454f33161b63ccc786d0f330d1b7dccc2c6d773317ab6dccc21ad3733166b75ccc25ad57331f6b65ccc5fad1733099b79ccc2e6d67331e5b69ccc78ed27330c8771ccc5bad47330b5b61ccc55ed0733165b7eccc2d1d7b3395996eccc55953b331d6576ccc5f855b33ce9966ccc7a3d1b3399997accc76e56b3317a16accd1194939195998408b9666132aa599e4ccb16663b428599ccccbe6677fe2b999a96ab666685a217e0ccccf21a5d3331e8f54ccc76e52dc1c9998bd8a26664202f1998efcac66616d2d199dff8a46663afa41daf0ccc56e543335425680c70666100281998fd8bfa675132be998448b7a6619229e998478bba663eaeae99f54ca3a639d33fce92fe263a6610e2f6999c60ada6614d6d6998f75a5a661236e6998b4da9a661076c6998fbda1a6615f6fa998aa3aea661a12da99db8ca6a669a1a8c98f54cc21c555331da1654cce305153359a9794cc29ad65330d09694cc7bad2533169b714cc2bed45331547614cef3a50533a8197e4cc21c579330ca36e4cc2d9539330cc9764cc778d59330bad664cc2f343b2d8c998451bd2661946b4998b85b52663e569499d40cb92663b4aa49985b2b12663cca84998ef1be2661a2eb89985f1b6266188a9899b45c85c13d1331fbd061c6a2661002c8998438a2267b632))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9058438ae4161522d9058b48a64161412e9058b04aa4163aaec9058f6ba24179002f105841e9df3b620b1d676882c555d220b165f7082e07042bbda10584fa99353820b092d4d706041615cefe05ed9c8289b7c0bceb961b077817940a9e058bcfbb81614feae05b53ab3816107a8e05951a82bebec0b0c6d5b02c328dac0b17ed4b02c2075cc0b1ee35302c278d8c0b0b674302c755df40b86b916466e817e40ada05de02a6817940aea058513aa816b6661e26e502e4b85140bb4e14d9c7c8162d9eb205a41582e3ba40b0c014902c21c5c40b08e15102fd364124dc2058fc6830d3040b44d305eb7f016169a4874de02c3005b80b0b414e02c285dd80b7ecb0f0b6b016df5e0cdee602db984161d8c0585ffbd0162a9a173eda02c5ffda80b1fff4a02c7bfdc80b09ff5202c7d9d880b17574202c303df00b1e1f5c02c247db00b095f4c02c557dd00b15bf5402c76fd900b177f4402c7dfde00b097f5802f80158009d005d9008e43b200b1e4d065b780162ffea0058426834fb800b17ff4002f5be5fff3abf95ffcc5a55bff31e954ffcfc6e5dff3154757fcc29ad9ff3d7f947fcc56e5eff31db95bfcc7f9537f1d7f98afaa5fe6776ae7f9d900a9fe62ffec7f9972aa1fe68deafbf9869faefe62f1adbf9aabf832db37f31dcf75fce09e4189dabf98bffb2fe7ebf28bf9c9fcbcfe62d92b3f98ae4b4fe77bf20cb6c9fcf77e5c7f36f9b61fc68fe65caa85f8e1fcc5ffd07f30cb77efcc20a57bf3a3c16cdc777e62ffe9df98afabb7e6f666adf9865bb37e610528df9d1e0be083ebf317ff5afcc2375abf3f9f94afcc5b25cbf3082952fcc32dd8bf315f540fc617e62f1a7e74fcfcc5ffd73f315f56cfcea7e533f315c974fcc7f951df1a9f98bffb27e7bdf289f984dcbc7e62b72b1f98edcb47e63b9e91f98627b87e7f772a1f985efb07e744f281f98bc6bfbe69ca2bef9ad7a8997bbdf317ff4f7cd5095ddf3b201577cd1bd59df3178d477cc32ddedf3d7995b7cf950417bdd6f98bffa5be686eae6f98affa9be722f2c6f9862ca1be735f2faf9865baebe61052daf9863ca498335f317ff757cc572555f3b979657cc773d15f315b9797cc31e5a5f1b2f9bf268328ba5f315f5497cd5b35c5f30d11517cc588585f308b3417cc2f4df9f315f35e7cc202db9f317cb4e7cc2e65d9f362cd567cc5ffd99f3af79467cef9e5e9f30c015a7cc5ffda9f30b354a7cc2045c9f31fbb527cc2bed89f31547427cecb85f1f317f55c7cc56d5b1f31e2d4c7cc2eb5d1f3df79547cc7e1d91f30a47447cc5eade1f3166b587cc2eada1f3085b487cc7d05c1f30a69507cc7a6581f31769407cc20e5fef30c395fbcc319418f9df798651a7de63e46ef79c3a885c8b5ef30c0167bcc21c51ef30ca37bbcc5ffd6ef30b356bbcc20452ef3594d73bcc27ed4ef315fb63bcc77ed0ef317fb7dbcc5ead76f3086b6dbcc29ad36f3096b75bcc34fd56f30b9b65bcc796d16f317bb79bcc23ed66f31e0769bcc2b1d26f3091b71bcc296d46f3154761bcecb8506f31e6b7ebcc21657af317f56ebcc7d053af31e2d76bcc29a55af30bad66bce16051af30bcd7abcc5f356af31ec16abcc778d2af30d0972bcc5a654af3174362bcc2d950af317697cbcfa2643aa5b9798bdcb65e762f29979aca6ba5e63bf6a9798535b25e6123689799606bc5e7bcf267f4d8bcf05e5a2f35e0d6f3c645e62ffee179ee80a85e63b720c4ee0bcc5ffd02f35e0d7f3cd9fd57cf30a6b2886779e63c5a9e79bc86bb9e6b29aae798feeb39e613f68e798afdbd9e63bf6b6798bd5b59e610d696798535b99e63c76a6798563b19e62a8e8679a3a4be9e63aca5b0cdd3cc5ffdb4f31d454d3cc5915d4f30845553cc57fd94f30aaf453cc55bde4f308a5593cc5995a4f33bf5493cc2655c4f321e92ca6689e62ffec279d1e0832db04f317ff7e3cc5c5578f343756e3cfc6e538f31e47763cc551d58f30b47663cc5ead18f30a6b7a3cc25ad68f317eb6a3cc5c6d28f30b9b723cc796d48f30c6b623cc2c6d08f390797c3cc32dd70f350756c3cdbd4530f317b1743cc300550f30871643cc5f4510f30831783cc342560f31f41683cc2625e29190798ea2b81e618c2a0798afab01e6180280798bffbfee62f1abfb9a728b7ee62c429fb98fa0bbee6e706afb98b58b3ee62da28fb98ab7bdee614d2b7b98af4b5ee6180297b98636b9ee63d32a7b98b4cb1ee63d8287b99c3c8eba3f77315b55ddcc27d5b77383b94ddcd0dd5d773f1b955dcc791d9773154745dcc5eade7730a6b59dcc5fada7730c6b49dce8ee5c7730c613d9968ee62ffec3b9f75c832db07730c017edcc5ffd7b7367f56edcc29ad3b730c6b76dcc77ed5b730c4766dcf66e51b730c617adcdeccd6b7315ff6adcdde352b73162172dcc7d054b7317ff62dcd65350b730a697cdcc7c8d73737e0d3028766e62ffe99b9865bba6e7237292e0d4dcd2fb44fadc9b98ea2832db13730d250f787c6e61946b1b98669b46e62da61de2c8dcc2cd5c373081150dcc5fd5837317bb40dcc7eedfd7317ab5f5cc29adbd730bab4f5cc206ddd7317ff575cd65fc1a7dceb98662b1ae31d7317a17b5cc21856d7367c56b5cc774d2d730bd3735cc78ad4d7316ab2c2c71ae62cf286b98636beae61946bab9cd9cb6ae63fda9ab9851ebaae6167aaab98b9eb2ae63e7a8ab984abbcae617eeb2b9860fb4ae614be92b98b5fb8ae619fea2b98eefb0ae6e6de82b9fd9cbf2e62b72bcb98edcb72e617729cb98ff2bb2e6102aacb98672b32e613ca8cb985f2bd2e62b9eb4b98427b52e6107a94b98b7fb92e71e72a4b9849fb12e6aafe84b98535be2e619d6b8b98aadb62e62eb698b9869dba2e69172a8b98460b22e612aa88b9ff9cbc2e62d4ab0b98f6cb42e6132a90b98634b82e62ccaa0b98657b02e612de80b9bd5c99353fe730b355f9cc2045be733a934f9cc5b85de7309d9579cc58559e730c99065c63ce610c2f739b3e2adce63ba6d73985e9a5ce61166e7398685a9ce61896c7398f15a1ce62d56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee258f52ab8962d4ace258ef1a38961a12f6258b49ad8963f12d62584b1a58963de2e6258ae689f5b4c4b08716312c26550c4b58bb7d12c2eb5744b17cd6d12f73a41a119a25d612ba896180aaa258422b2897a44a8a258697bc896abbab225b4358253ba44b0c694912c2295c44b33ef5112c2e0d844b17834112c560df84b54e15e12c29adb84b78154e12da1ac199dec25b0168333b584bf5c56612f7f15184b1da57a12e1095684b08a56a12f0f15284b09957212c34ed484b0a6b6212d80b410dd84258438be096105eb8258697b6096158698259a0fba096c05aa8258b91b2096129e88258535bc0963f0eb025e49cb4096123690258bd5b80961612a025846db00963bb680258684bff162af2bfc5851882613bf8b08014fe2c21b5df8b08a357e2e6f159f8b082f47e2cd07def8b094f5be2d4e6daf8b0a394be2fa515cf8b1e2153e2c21f58f8b0a0143e2c7db5f78b7bdf5de2c258db78b1e552e3066f1618d2ebc5e1e2aaf16a142cbc58437a2f162a9ef3c58bc1acf16a736d3c58f91a4f162ed2e3c58523a8f1696b22750e1e2cbbd5078b1f877ee2c211d7b8b0a476ee2c5ead3b8b086b76e2c59ad5b8b0c5b66e2c256d1b8b085b74627d71611cab5c58f72bc713ab8b0c6d4ae2c328dcb8b0b3d52e2c7cf58b8b0cff42e2c5bfdf38b0caf5ce2f6ce5b38b083d4ce2c59e5d38b084f54e2d68a5938b0c6944e2c22945879f1c58400ac7161802d1c58436a47162ffee1c5e862a871614dac1c58befa07163bfefec58eb7afb162d5edec584faa7b17fbe2eec59e06abb16107acec58b3ca3b176402f6c58459adb161966d6c58559a5b165deae6c585e9a9b163fa6c6c58619a1b163f0efac58423aeb16188edac58523a6b163ba6eac58599aab1611e6cac58ff9a2b163b96f2c58bd5acb1610d6d2c58535a4b162cd6e2c58f6ea8b161756c2c5862da0b1612b6fcc58b43af31610b6dcc5f462a7316149eecc5e262ab3161302ccc58460a331612aaf4c58fa0ad316409ad4c58bf4a53163e62e4c593a8a9316195216c0e262c2005098b0a017c62c7d55718b08696c62c28d5318b29bf0eac7a31618d2a8c59407b2316114a88c5d4a2bc3163b32b0c5842c8f9e3a18b08a34862c328dc18bdb395062c59e5818beb854062c27d5fe8bc6595fa2ff7c5be8b3c0d4fa2ceed5de8bb20157a2c22cd9e8b0cb347a2c2f4dee8b1fd35ba2c774dae8b17334ba2c29cdce8b0b7353a2c33cd8e8b15f343a2c5d2df68b1f2b5da2c75cdb68b0a4b4da2c2e65d68bd54555a2ec485968b176f45a2c26bde68b706359a2c7f3da68b539b49a2c28e5c68b176951a2c21f5868b2fcd41a2c258dfa8b09655ea2c2f8dba8b1de34ea2c791dda8b154756a2c5ead9a8b0a6b46a2c2e6dea8b1dfb5aa2c97948b65d5458400a5517248ae54584c0a95161182c545841ea1517028af945f4a2ae516a4a6d9458aa7a6517528a094ef4a2c7ba4a735a9458600b25165dea89458fc3bc516148eb1458bd5b45162cd6914585d5b851610b6a1458fa0b05162fd245b2c0a2c3005fc8b0c6d5f22c7c3dbc8b088f4f22cbbd5dc8b1f875722c291d9c8b17ab4722c59adec8b0ac35b22c2eadac8b1ddb4b22c27edcc8b08075322c791d8c8b085b4322c7d05f48b17e95d22c58c5b48b27514d22c5665d48b1d855522c25a5948b0ca14522c5995e48b1e1d5922c7d75a48b767b0b87649161802e2458b10a8917888ac2458f87a0916111efc45841eaf1165deadc458fc3a7116148eec458bd5ab1162cd6cc4585d5a311610b6f4458fa0ad1163cd2d4458f4ca51162ed2e4458af4a9116a736170ee222c20f5088b1f557c22ea115708b17316c22c34c5308b0cd17422f36841869a8458451b21163eaa88458590bc117b70ab0458f98b41178f0a90458fc4b81162c92a0458616b0116145a804584b1bfe17bf0abf85a9299e5b3bf0b086d4fc2c28e5df0b1f6d57c2c5ed59f0b091d47c2c7955ef0b0cbd5bc2c32d5af0b09cd4bc2c2eb5cf0b0afb53c2c29aca9c1c7858fd8a1e163de2fb85e878aee16d18e0ae8edc2c21b5370b2eb1061a7ae161946ab858497b2e163f5e8b85841fbce16131eb385b150b4e16114a93858634b8e16501ea3859dfab0e165dea838584b2bf6163f0ebd858423b76162f569d858435bb61618b6ad858f23b361612b68d85842cbd61643421de2dac2c5ffdab0b1eff4ac2c27fdcb0b1f6752c2c5d5d8b0b0c0f42c2c247df30b155f5cc2c76fdb30b177f4cc2c7dfdd30b15ff54c2e45e5930b0c5944c2eebe5e30b0cb758c2f9a15a30be18548c2eb215ad09e1858bffa8616122ac185844aa0616152afe859606afa17680ade85848da7a162c8aee858422aba1614d6ce858557a3a162adef6858efdada16b29a3bf4eb42c57d52d0ba68529d679a1617cafa84d342ceed58d0bb2014342eea15f50b0ac55a026ea161002da858436a6a162ffeea8585c2aaa1611caca85863ca2a1774f2f2858ee7aca161a22d2858459a4a1617a6e2858af9a8a161016c28585cca0a161072fc858690af2163edadc858f2aa7216146aec85868e98a1b590b086d6642c56d5190b09f57a42d4eb5690b0ac56a42ed015290b0be57242ceed5490bb2016242c7d55090b1f6d7c42c7955710b0a356c42c2374969998858bffba2162d92a8858ae4b22162fca88858ff2bc2167d1ab0858539b421617a690858459b8217fe0aa085da02b02162bfe80858b62832dbfe0ba1055f82c57d5be0bc7054f82c7cddde0b16b75782c30dd9e0b08b74782c58ddee0b1dc75b82c2cddae0b15d74b82c779dce0b1e375382c77d49c91c705d882a1c17d60afb05c582aec162dcedb05856ba6c1747821fdef582c209d560b08176582e8f042eed8b058600bcc1610e2b305c282b4c172a0a93058aa0b8c162ec2a3058470b0c163c1283058484bf41616cebd0584f3b74163b4e9d05c082bb4162d8aad058efab341614f28d05841ebd416d43eb5059221b54163d4a3eb8ca82e8f05ca0b92e15282c7b7d8a0b1eef675c614161802) (ReplayFast.packedGroup 6 0x1723550ac7e1d942b0847450ac311de42b17ab590ac21ada42b0a6b490ac586dc42b1e47510ac7d1d842b0d3b410af519415bdfc15a4158233b782b1fff6e0adf87c14ad9c158400bb0563f62ac158fffb30562b6a8c1584fabd0575fcab4158f88b5056112294158fb8b905614aea4158fabb105616028415feb0be057b672b815ec32b6057aa0298158af3ba0562b92a815c40ab205690561616c40ac3445e02b08b3580ac2acda02b0bd3480ac30cdc02b0cf3500ac57cd802b080b400ac7ecdffcb0b995ff2c22c5bfcb08e54ff2c2115dfcb1ee9041c6bf963ffecfe5cbf2a3f962afef7e58bf7adf96117ed7e5ed9c90a9b2fcbae6573f2e40854fcbabe563f2e62150fcbebe57df2c20a577cb3c276df2f619537cb0ab76d9c7af9797cac820d5f2c2efd2641cbe5f378a2f978cb2f3e59ddaacf976402d3e59e06a4f961166e3e58659a8f961566c3e58b59a0f9617a6fde58fe9af7961866dde58b19a77963ba6ede58539ab79616e6cde58679a37962be6f5e58f05ad7962e16d5e58f95a57961496e5e585a5a97963b96c5e58b45a17963b56f9e5c672ae797b672d9e585cca679753cae9e5e35c8775b53cb0c0164f2c21b513cb093178f2e119563cb158f68f2d80b523cb0a6b70f2c246d43cb0d3b60f2c551d03cbeae57f72da1ad7dcb09796f72c223d3dcb1f6d7772ecbe55dcb1e556772eb6951dcb1f877b72c291d6dcba3256b72c20e52dcbe9457372c5ead4dcb166b6372c7c3d0dcb17697d72c588575cb0bab6d72c216d35cb29cd0f4c7ab9610e2aae58451b2b9619468ae58b87bcb96f6dab2e5bf8eb4b96185a92e58496b8b961a5aa2e58ef1b0b961a1282e585f1bf396134abce584b1b7396132a9ce58532bb3962ccaace58b24b339615a2088ec672c7ec5e9cb08715a72c21b5a9cb08a34a72c328dc9cb17ff5272c7ffd89cb0c034272c280df1cb0a6d5c72c5a8db1cb1da34c72ee195d1cb0a4f5472c7b7591cb1f534472c24c5e1cb84655872da0d5a1cb0b3f4872d80b5c1cb0a6b5072c7bad81cb091b4072c5a6dfecb0d3b5fb2c551dbecb08c74fb2e6d95decb0bcf57b2dae759ecb7b6d47b2c7e25eecb0c715bb2c30b5aecb16ad4bb2c24b5cecb0d0953b2c77358ecb256943b2c778df6cb1ed55db2c260db6cb09a5270e66d961802eb658438aad961022cb6585eca2d97fccaf3658eb7acd961586d365d97ca4d963f0ee3658423a8d96148ec3658bd5a0d9610d6fd658b35af5963bb6dd65845da759614f6ed65842dab597f2cacd65850aa35963b4af565e49cad5961612d5658684a55961a5ae5658518a95961592c5658ec2a159615421fe0fcb2c21c572cb0ca36cb2c289532cb162574b2c265552cb16af64b2c799512cb096578b2c5e0d62cb0d0968b2e470522cb1de370b2c2d4542cb0a9360b2c26f502cb3beb0b867f9963f62be6585d2b79962e0a9e65850abb99615a289b8d732c228d9ccb17ff4732c7ffdeccb0c595b32f6195accbc8214b32ea195cccb0c635332c298d8ccb16a34332c768df4cb98855d32cf035b4cb16b34d32c58cdd4cb168b5532c76ad94cb1f534532ee195e4cb09315932e1195a4cb0b3f4932d5775c4cb602d5132c2f3d84cb0a6b4132c246df8cb163b5e32c34edb8cb0afb4e32c551dd8cb08c75632f519598cb1d6f4632e9895e8cb0ba55a32c28941429d4658651a5197878ae4658561a919765f2c465e39287e1b08cb16457c32c2115eb89b865e35c82adbb0cb16c94c32c2f25d0cb736d24c76a1979042c865d832a2196a06af0658498b281360cb086d6832c228d20cb89a57032f1ae540cb82056032c34dd00cbb2017fd2f9bc57f4bc6596fd2ceed53f4b988577d2fb0055f4b0d1167d2c22cd1f4b0cb37bd2c5acd6f4b0bd36bd2c7f4d2f4b163373d2c29cd4f4b0b7363d2c33cd0f4b15f37dd2c782d774b1f2b6dd2c7fcd374b09cb75d2c5a2d574b1dab65d2c2e65174b1f6d79d2c7955674bada569d2d4e6d274b0a3971d2c21f5474b096361d2c32f5074b46c77ed2da1ad7b4b09796ed2c7f5d3b4bf5a576d2f0f142fadada58451b369792728da586329f183eb4b08015ad2c21b5ab4b08a34ad2d4e6dcb4b0a3952d2fa5158b4b087d42d2c3485f34b1f6d5cd2c258db34b0c834cd2c7955d34b092554d2c7be5934b1f1d051a626963f62f1a58451ac6962ffed1a58fffa46961262e1a58ae4a8697394ac1a584b8a06961346fea58bd1afa97b54adea58688a7a97354aeea58659aba962d66cea58597a3a963fa6f6a58b19ada97878ad6a58645a5a962d16e6a58ed5a9a9618dec6a58f92a1a963ea6faa58422aea96174a0a14ed52d494c159d9aa58400baa961a22aaa58459b2a9619668aa585e9bca963fa6b2a58ee9b4a962c9692a58665b8a961666a2a58525b0a96c19e82a58faabf2961302bca5bab0b729660324c60ce52cf035d94be6f15652f1965994b3bb54652ec805e94b08b35a52c32cda94b16b34a52c2f4dc94b1fd35252c58cd894b0a734252c33cdf14b15f35c52c782db14b1f2b4c52c292dd14b168b5452c76ad914b0b994452e6895e14b0b795852c5915a14b99254852c25e5c14be5255052f7c95814ba3254052f24e5fe4b0c655f92c2e45a1e1df258651a7c96a4a6ef258667abc961586cf25b016a3c962e46f7258535adc963f0ed725848da5c961a76e7258aa3a9c96118ec7258bd5a1c9611b6fb258eedaec962af2db25f992a6c96132aeb258f32aac9612cacb25c8e0a2c96c3ba1de2f992c21c5664b16156992c5a95264b09857192c28c41a11a3258400b0c9610da83258451bf496a736bd25851cb749610fa9d258fb6bb4963dd2ad2584b1b349619068d258690bd496124ab5258f7cb54963e3a95258f4e828d3ca4b1fb15292c21c58a4b08a34292c328df24ba9255c92c2f65b24b9125043766496180ae925b435aa4963f62c9258438a24961146f1258651ac496a4a6d1258667a4496c05ae1258535a84961236c1258b1da04961a76fe25857daf8962a8ede25d312a7896144a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ecae21ade23d086b083d441a7e0d610e2b8358651b60d6179a98358be6ba0d63bc6a8358f9683423906b16890eec620d6158af035de02ac0d79042d035af0fa40d733aae0358498a80d767aac035a85ea00d69a1affd58539aff573faadfd58535bb0933fab1fb177eac21c55fab091b67eac58ed1fab0d3b7beac2bed6fab15476beac231d2fab9bd573eac7bc54fab0b0963eac34250fabdce97deac229577ab094f6deac34b553719bd58438baf563f12abd58684b2f562d4a8bd58667bcf57a8caa624d9eac7e3da7ab170f49eac293dc7ab6b9d51eadd43587ab0bd341eac2dcdfbab1f2b5eeaf9755bbab17234eeac2b0ddbab08c356eac223d9bab0ad146eac5925ebab0c2d5aeadedb5abab0a6b4aeadd3542b1de5d58fc3a9756188ec5d58bd5a175614d6f9d58b0dae7563c8ed9d5869dbab9333ab99d974eae08143bada9d58f4bb2756df5e89d58562bc7562c6eb1d5d1e0b7813a3abfed548eac20f5c3abc1d550eaf03553aa9c1d585f3a075614eeded4ff6ac5d357dab0cf7586a77b5610029ed58fd8bbb5610daaed5e06ab3b5761aa8ed58b14bdb563c52b6d58494b5b563fce96d58efbb9b56141ea6d5af0fb1b56158a86d5841ebeb5616eebad5e410b6b578cb29ad5f86abab561262aad5d26ab2b56136e8ad58588bcb561166b2d58659b4b5617a692d58fe9b8b5614e6a2d58ff9b0b563cb282d5b8a4bf356144abcd58fb2b73561a4a9cd58f78bb3578062acd5841cb335611a28cd58568bd3563b6eb4d5843bb53562bd294d58b32b935615862c18d26ae235589ab0c39426ac20e5f1ab087d5c6ac2e95b1abc9394c6ac21ddd1abd0f1546af0f1591ab0b910bdb62356a17a1db6f86af3ae413adb0d5841ea7553a1ab086d486ac7db5c1ab1e55506aeb695be29c0d5b53aa0356158aff55841eafd5615f6df558535a7d56188eef558b91abd56118661aee7aac21c51eab0ca37baac7ffd6eab1ec56baac5f152eab1fc573aac30954eab1f2763aac329d0eab17177daac33bd76ab0bef6daac7fbd36ab0a1f75aac5c7d56ab0bf165aac202516ab988579aac59e566abdb3969aac2b1526ab0a8f71aad9db546ab25c161aac24ed06ab0d3b7eaac21ad7aab0a6b6eaadc1b443559d558400bb55610daad558fffb3557a2aa8d558ecabd556172ab5558553b55563d4e95558b4bb95563f3ea5558b36b1556bc3e85558b3cbe556158ab955854fb655613ea9955f8aaba5562d92a9558ae4b255790428955e75c828dbe2ab346558aac5ffc8b39d1558436a45561146e1558fffa8557ccaac1558b1ea05563c7afe55849eaf9562cc6de558f31a795612ceee558eb3ab9563caece558aaba39561746f6558b3fad956bc3ed6558aefa595613eab358f32ac30054cab0871632ac7ffd0cab16797d2aeb65574ab15616d2ac5d8534ab1f61752ac238554ab09c7652ac229d14ab0c67792ac799d64ab0ae7692ae041524ab9885712af6ce544ab0ac5612af415504abdc557e2ac769d78ab1df57a82771562b6a9c5584fabb156781aac55f378b31578cb28c559ddabd1576402b4558459b5156196694558559b91562d66a45585e9b11563fa684558619be1562c66b8558679b61562be698558f05ba1563e56a8558525b21562a9688558b45bc1563b56b05585ccb8153a0ab0829482acf09c3b8de0558436a8157f72ac0558ee3a0157740aff958fb6afe563caadf95d6d2a7e56a736ef958bb4abe572f2acf958493a3e57a40af795a2d9ade5612b6d795843585e6b2f2ba79573cac5e14d0d5a7958fffb1e57d28a87958faab0813f72b086d5dcaf0e55b72b17a74dcad80b5d72b0a6b55cac556d972b4f6d45caf4815e72b1e2759cada1ada72b1f6d49cac25e5c72b1e5551caeb695eb49c3958b22a0e56108afd958493af657a40add958593a76565deaed9594e28256b5b2b0ac5574a7365615a28d958bd285923eb2b0b915acac78941911d5958400a565610dae59585c8a96561162c5958b68a16561302f995bab0abc83732b1fb16ccac21c5332b0c8774cac7a1d532b17ab64cac59ad132b161b78cac5bed632b0d0968cac2c25232b17cd70cac7bc5432b4ce305d67065684a281959f77bfa5614d6be958b7db7a563bf69e958b35bba563d0e4ccad74ac30059d2b0871474ac7ffded2bcf155b4ac5c45ad2b1ec74b4ac7c5dcd2b0857534ac595d8d2b0cd7434ac2e05f52b0c415d4ac57c5b52b98854d4af6ce5d52bbc05554aea255952b8295454ac565de52bc801594ada87da52b462f494adaa3dc52b1687514ad863d852b0a6b10e160a5613eafc959e06af2578cb2dc959ddaa72576402ec95f600ab2561166cc958659a32562d66f49585e9ad2563fa6d4958b19a525614e6e49585b9a925619e6c4958af9a12563e56f8958ff9ae2561396d8958b45a62563b56e89585cca2253512b0829644acf09c3bcd88958436bc2561146b0958fb6b42563caa9095d6d2b8256a736a095851cb025610fa809584b1bfc56197abf15a363b7c56d0d69f15f4a2bbc563eaaaf159dc2828d39e2b0801478ac7ec5ee2b086d5b8ac7ffdae2be3154b8ac2d85ce2b0af1538ac599d8e2b08e7438ac59c5f62bdb395d8af6195b62bc8214d8ac7bd5d62b64d5558ac22cd962b0cb3458ac2f4de62b1fd3598ac332da62b0a4b498ad73743ed9e3158fffa8c57382ac315bba7a0c57782afd15e68aaf4562fdedd15a81aa74562ddeed158498ab4561052a3c0e68ae94551a2b98857a8ae54556a2b1ef56a8ad263d904195159ddab945764028514d28ac7ffd8a2b157f6bf261457322af915d48aae457b672d915af0f85f7b322b1fff748ac55fcca1da915ec32b2457904289158efabc4562fbeb11584c7b4457f82a9115f600b84561a22a1158459b045617a681158ee9bf8562be6be158405b78563d169e158bc5bb8561732ae159146b3857b42a8e1585d2bd8561002b6158436b5856107296158474b98563edaa615846ab185613028615bab0be856146aba15868eb1563b42b1faf4d0ac2b0dd42b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xec0177fac34455feb3bb567faf19651feb08b37bfac5acd6feb0bd36bfac58cd2feb0cf373fac57cd4feb1f2b63fac5a2d0feb1dab7dfac2e6577ebebf56dfac7add37eb0829619a7afd618daabf58651b2fd612628bf5fa5abcfd6122ab3f5858ab4fd63f9293f59606b8fd62c36a3f58f0db0fd6123683f5868dbf7d61636bdf58bd5b77d610d69df58535bb7d62cd6adf584b5b37d63ed68df58f2dbd7d6190eb5f58563b57d63bf695f58b2db97d6168ea5f5842cb17d6752685f58edebe7d62b7ab9f58ef1b67d63c3a99f58b3eba7d617faa9f58f56b27d63aa689f5e86abc7d63d86b1f5842285dbba3eb0bd92415647d6112ae1f58662a87d7fdeac334e0faec48503eb1db90f277fbd61946bef5862cb7bd7b66a9ef5841fbbbd7e96aaef585c2b3bd63c2a8ef5868abdbd62e8ab6f58fa2b5bd62ede96f584d7b9bd75e6aa6f58fe7b1bd63e7e86f5efdabebd619cabaf584f2b6bd724ea9af5f3bababd7feeaaaf5da7ab2bd7c5ea8af58bd5bcbd63c8eb2f58ef1b4bd6125a92f5fc3a82eb3c5eb0871517ac328d85eb08fb417ac2eb5f9eb0c2d5e7ac24b5b9eb1de34e7ac2d1dd9eb096b567ac2c6d99eb0d09467ac2c25e9eb6de159ba6d3d61802d4f58438a53d61022e4f58be6a93d647b2c4f58684a13d63afaf8f58b0dae3d63c36d8f5858da63d62f56e8f58435aa3d612d6c8f58643a23d62dd6f0f585adac3d6180ed0f585a3a43d69856e0f58afea83d62fc2c0f58b50a03d615424df2ffbac21c57eeb0ca36fbac27ed3eeb1dfb77bac5ead5eeb0a6b67bac23ed1eeb091b7bbac551d6eeb0d096bbac778d2eeb17cd321679dd610e2a77585e6b1dd63b7a8775e93abedd6175abb758616b6dd7a6ea9b758efdbadd614d6ab75848db2dd61a128b758584bcdd69a1ab375988687ec3a6eb0c0149bac31b5c6eb0b3551bac204586ebbe7541bac57f5faeb0c875ebac2a1dbaeb16874ebac5eaddaeb086b56bac29ad9aeb0aeb46bac756deaeb08075abac22edaaeb0a7b4abac7d1dcaeb1f9b52bac2a4d8aeb0b0342bac7e0df2eb1e1d5cbacb63db2eb0be94cbac5f85d2eb172154bac560592eb25a344bac2665e2eb0b5558bac7c35a2eb0ca948bad9355c2eb090d50bac32cd82eb159140bac7f4dfceb0b0b0afc6f9d61802de758fd8a79d610e2ee758636ab9d612face758f0ea39d62cd2f6758fc1ad9d61526d6758ba3a59d6118ee6758bd5a99d614d6c67585d5a19d62c36fa758ffdae9d61a12da75862ea69d61612ea758eaaaa9d63e82ca758b10a29d6da1af2758f78ac9d615a25d62e93af71d418d992758636b89d63f12a2758696b09d788ea827585e6bf1d63b7abc7585d6b71d611f69c75867dbb1d62df6ac758bd5b31d610d68c758b35bd1d613f6b4758fa3b51d63d0e94758549b91d62bfaa4758fc19722b88eb1fb1423af41d4ba19f8758636ae1d61946d875847da61d62df6e8758bd5aa1d62cd6c87584fda21d63c8ef0758663ac1d63d0e48ece83ac2e4520eba9b9703ac328d40eb08fb603ac5ead00eb1e477fdac778d7f6b1693687877ed61a229fb59ddabbed61166afb58659b3ed615668fb585e9bded63fa6b7b58619b5ed63ba697b58539b9ed616e6a7b58f95b1ed6166687b58eb9beed63f66bbb5cb5ab6ed7056a9bb58400baed63f62abb58438b2ed610228bb5c0dabced70b6ab3b585d6b4ed6139a93b58be6b8ed647b2a3b5facab0ed7a16a83b58684bf6d63afabdb58f78b76d62f229db58f0dbb6d61236adb58bd2b36d613028db58435bd6d614d6b5b5dccab56d62c4295b58b75b96d616b6a5b58efdb16d62fc24c2ac2dac7ec5f36b08715cdac23edb36b16fb4cdac5eadd36b166b54dac586d936b09fb44dac791de36b0cc758dac7a1da36b0d0948dac2c25c36b1ef150dac5e95836b0ad13a76606d63f62feb58438afad61946deb58616a7ad6125aeeb58ef1abad6168eceb584b5a3ad61636f6b58684adad61612d6b5e6ca87bc32d6b1fb1735ac21c54d6b08a3635ac2f8d0d6b0bcd7d5ac76f5756b09636d5ac7e95356b82b5755af72d5556b09fb655ac77ed156b17ab795ac29ad656b08fb695ac246d256b0bad715ac3425456b0c2d615ac2c247c1982b58fd8bf2d63f12bcb5eaca87bc3b96b086d4e5ac31b5d96bb995565ac57f5996b097d465ac8cac3c39f4b5d85aad2d62b72d4b5d900a52d7d802e4b58688a92d6776ac4b5e32ca12d61166f8b58b59ae2d617a6d8b58b19a62d619e6e8b58af9aa2d63e56c8b58b45a22d63b56f0b585ccbacd3616b52530fe7742d63f6290b58459b82d61966a0b58559b02d617a680b58fe9bfcd61866bf358539b7cd63ae69f358fd9bbcd7eb2a3e66d79ac56e59e6bec01479ac3445ee6bc6595b9ac22cdae6b16b34b9ac2f4dce6b1633539ac57cd8e6b1f2b439ac5a2df66b1dab5d9ac2e64d0d5db358efaa6cd6640ae334f59af2cd5566b1df5699a72cd6e11e8b358535bccd63bf6b335f19ab4cd6107e9335c232b4353c66b37f9519ac9d7c68bdc3358f5ba0cd6198afd35e810af4d74782dd358f7ab5fc33a6bd135769aef8d55a6b16c9669ac57251a6b1fe57a9ae94d56a6b0a976a9ac55dd2a6b08ef729ac2e7d3109a535ff6ab14d6107a8535cc9abe4d63f2eb935857bb64d63bde9884cc9af4555d26b1fe7549ac275d926b0ac5449ad787de26bd021589ac7bd5e1a9d1358b3ba44d615dee1358562a84d6107ac135e7aaa04d62b72fe358edcbdd837c6b96356f1ac20a53c6b4bb3771acf09d5c6ba895671ac58dd1c6b09d77b1ac20f56c6b9d556b1ac76e5b0c996358afab98d753aaa635e8eab18d62b7286358edcbe8d619caba3584f2b68d617ca9a35ea1aba8d7046aaa35c61ab28d7786a8a35e61abc8d61262b2358b62b48d7886a9235842bb88d6159ea235d1e0b08d79d722e3ec11ac2e3df86be4350b676f0d7186adc35e61aa70d7886aec35842bab0d6107ab434e61af90d43b6d8c3584dbbd0d63b1ec434da1ac2b15b549d435860ba50d62c2ee4358562a90d6107a) (ReplayFast.packedGroup 6 0x1eb156e6c5b459b9b0ad146e6c5e45eb9b7b5104c06d736451ad5cd8fc5a57361866e5cd8b65a9737059ac5cd972aa07e30b9b086d7ce6c228d739be2cd6ce6c28f5339b163d74e6c78f5539b1d6764e6c555d139b17f778e6c287d639b165f68e6c7afd239b08ff70e6c7a8d439b1f8f60e6c273d039bbecd7f66d2eb42bbdbecddb66b7b3611ba9ecd8bc6bbb37ba9aaecdbd7ab3b3612aa8ecd8b1abdb363eaad2ccdb66c7ec5ad9b482b4b66c5d15cd9b1e6f5366c5e358d9baacd4366cff35f59b45435d66f4b35b59b0cb34d66c31c5d59b09551e676ab363eaacacd8b68a2b3618eaf2cd8b58acb367372164ae966cff35259b673d22a178b37369aa2cdd866b0b3611bab4ccc166c7ff5f99b0ae75e66c335db99b1e0f4e66c5c7dd99b175f5666c7efd999b0cff4666c5f7de99b4bad05e76d3361002d4cd8436a53361146e4cdbd99a93361006c4cd8601a13361846f8cd8bc6ae33612aad8cd8f15a6336f5eae8cdba5aaa3362d62c8cd85e9a23362c6af0cd849089263619b90cd6866c5d7cf66590cdeda6b8337819aa0cd8ffe9eccb819bbb4d4066fed35fe9bdf4d5fa6c33fcf665df4da415a7d363e8aef4dbd99abd3610dacf4d8451a3d361006f74d8601add361406d74d8536a5d362d5ee74d8bc6a9d3612aac74d8511a1d367dca78c0fda6c293cf665bb4d85e79eccbb69b1e0f3d9966d37c89aeb4dcd26aad37169acb4d8ffeba933169bb34d79a6f4d352699b34d867fba933a69b1fbf752664d37729ae34d8efaa8d37cc9ac34ded26a0d37b29afd4df6a6af53611badd4d8bc6a7536f5ea1e34f6a6fa9355a9b086d66a6c228d1a9b08037aa6c300d6a9b0a036aa6c293d2a9bd1f572a6c5e354a9b1f5562a6c5d150a9b0a237ca6d5d443addb94dcca6b65363c1eea4ccca6ea535d29b171f75266a537129ac94d8573ba933129bae4d78a6c5775629b17dd68a6c9795229b342170a6c77ed429b0a6b60a6c246d029b15477f26e39357c9b2c0d6f26c7eb53c9b17ad7726fe0d52c99ae4ded26b3937ec9a8e4d866bba933ec9b964d5b26fa935ac9bbc4d052765936167eea4cf326c5f7dd499a64ddd26b19363e8a864de8fabe936149e4534dd26c5abc8a69da4d85e7ba933349b175f7526c2005549b178d6526d3945149b73837926c24842d61b24d8fa28d0b3a49bbc4d4926c5775c49b17dd5126c9795849b34214126c77edf89b570f1f776f136fd96dc4d844ab0653389b0bd37626c312d589b1d4b34b2731365a5a8c4d9606bd1367402b44d8fd6b51363afa944d84be8943bc89b178d5226debd41869c44d8400a113610daf84d8acaae1363b2ad84d85caa61362f2ae84d8f53aa1362d2ec84d8ebba213619def04d8ecfac13618bed04d852fa413616bee04dfdc6a81374f1ac04d8adca01362e9eff8d8bc6afe375f1adf8d85e9a7e379f1aef8da5d682a7b5f1b098b061a73e362c968f8d8be5bde361146b78d8bffb5e3610ea978d863ab9e3617260a7cd3c6c5e351719c78d8f0aa1e361a2a77acfdc6c5865e719bb8d8efab6e36eabe9b8d9bfcbae36640aab8d8abeb2e369c3e0bfcc5c6ce03c1869f38d8436ace363ffed38de6c6a4e362b2ae38d8bb6a8e3619dec38d8ecfa0e363f3efd8d846faf6362cf2dd8d8562a7636107aed8ddde4ab6362c9a9d54e6c6c7ffd1b1b16797ac6f86356b1b167f6ac6c599d2b1b1e6772c6c295d4b1b165762c6c27dd0b1b17ef7cc6c7fbd731b085f6cc6c22fd331b0cbf74c6c2dfd531b0ac564c6c20f5131ba51578c6c56e5631b1db968c6c7b3d231bd1f50bc7786361802a18d8438b06374d1a818d8aa0bfa363c12be8d8484b7a363f8e9e8d8eb3bba3613ceae8d8562b3a36107a8e8ddb46bda362c9ae654db46c56e5ad1b1db94b46c789dcd1bd1f5051369a361002c68dce46a1a361902fa8d8f63aea363e4eda8d8b53a6a3610ceea8d8f73aaa36158aca8d841ea2a37651af28da17a8571b651b09316946c5725251b3c277146f7235451b9d556146c56e5051b1db97e46c589d791b69bd0613772362a9a0ba6ce46c96350919ec8d8b0dab2361236cc8d858da32362f56f48d8535ad23612d6d48d8643a52363bf6e48d85a38f793491b0d0f6246c2d3413ad848dce9abe2363daeb88d864fb623614fe988d866fba2361a1ea88d863fb22363bfe888d8b6bbc23615feb08d844fb4237310a908d8afab823783eaa08d862cb0237c01a808d846ebfc364bcabf0db797b7c3613f69f0d8afdbbc363bf6af0d85fdb3c362b6a8f0d8bd5bdc3610d6b70d8535b5c362cd6970d85cdb9c363c76a70d847db1c362dd6870d85adbec3617b6bb0d8563b6c3612369b0d8aa3bac3615b6ab0d9606b2c37841a8b0d8fe7bcc37c61ab30d8f5bb4c3702c2930d8662a9d63c61b09315186f8835861b1f3f4186d9355fa1b0ca35e86c22cdba1b0cb34e86c2acdda1b0bd35686c7f4d9a1b0c334686c29cdea1b1e0b5a86c5c2daa1b1f2b4a86c75cdca1b1d8b5286cfbbd8a1b7e754286c5bf5f21baa0d5c86c5dbdb21ba90d4c86c778dd21b1d6540866a43610e2c90d8451a243617c6f10d85e6ac43612c6d10d85d6a44363f4ae10d8616a84361a5ac10dac64acdd3021b1fb17f06c228d7c1b0ca36f06c778d3c1bff757706c5a4d5c1b092d6706c7e251c1b09637b06c2eb56c1b1d536b06c7bc52c1b09cd7306c790d4c1b7c276306fd6550c1b0b317d06c79e5741b09af6d06c7c15341b1f457506c5da45f99aa0d8ba2b2836d8c68a0d8af4bc8362ccab20d8b4cb48361972920d85ac82653c41b0b855106c2f9508c9c20d8436a08362b72fc0dd900af037d802dc0d8688a7036776aec0de32cab036fceacc0d8459a30361566f40d8b59ad03617a6d40d8619a50362c66e40d8679a90362be6c40d8f95a10362a96f80d8b45ae0363b56d80d85cca60363edae80d8f2aaa0375b4ac80d851aa2036a736f00d8faaac03710c2d00def8aa4036108a1ee8f006f6cd5401b083f6006e47d5001bd1f57ffac7f3d7feb15b96ffaec8053feb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154160f6c2b9d03db6ebf0ed37fbb61802beed8438b7bb7aada9eed846ebbbb7e6daaeedda76b3bb63c828eed84a0bdbb62a82b6ed8bb0b5bb63ec296ed8470b9bb61212a6ed8573b1bb63b4e86eded76bebb7e65abaedcdd6b43b3b5db1dc74d76c20a5d5db92ed5576c56e595db1db94576c789de5db0a275976d5cfda5db6ced27b664bb76402e2ed9ddaa8bb7f9dac2edd076a0bb6170ae3acfe76e041579db09e76e76d387d39db09fb7676caee559db17ab6676c7a9519db1dbd7a76c796c2bb1b4edcc76b53b63c1e94ede276b93b62baea4ed8414bac1389dbf32d4276ec805f1db3bb55c76e02b5b1db083d0587663b77edae8ed8f4baa3b62ebec8ed8b4fa23b7c1daf0edf6d6ac3b7e65ad0edd900a43b6776aa0ecf076eb4542c6da0ed8b0cb03b79b1a80edc056bfdb6e37e53bedfb6fbdb5bedb39754fb6fffc411f5ef6ddbb6abdb6170acf6dcdd6a3db756daf76dbe3fa2db36edb9b6d6bb6ec8052edb3bb573b6e1db54edb8b6d63b6c335d9b59876d8befbedb62b2ebb6dccd6b6db7015a62a0cdb6fccb5d6dbcb6d55b6c565d3359cb6db43fa2db6640a25e4f9b6c7ffd66db157f69b6c799d26db165771b6c57dd46db085f61b6c32fd06db99157eb6c2ee57adb0be56eb6f36353adb25e576b6c77ed5adb0a6b66b6e07e51adb091b7ab6c5cdd6adb5e7b6990755b63ffe956def56b95b7a2daa56d8afbb15b610be856dcc8abe5b62b72b96d8edcb65b61772996d85f2ba5b63d9ea96d8bc7b25b79b1a896de8fabc5b62e8ab16d866296c9ba2db087148b6c31b5c2db0ca350b6fc9b582db0acd40b6c7b35fcdb1ef75f36c5e7dbcdb1edf4f36ce5d5dcdb08fb5736c33ed9cdb16fb4736c5eadecdb086b5b36c59adacdb09fb4b36c29edccdb1e875336dc1458cdb0bfd4336c5ff5f4db16cf5d36c79f5b4db08bd4d36c56e5d4db0d115536c787594db62874536c76747515f26d8600ac9b740dad26d8adca49b63b72e26d85dca89b7e65ac26dbf5fa09b7d8dafc6d8aa0af1b63c4edc6d8513a71b6ae7ed1f4f636c300558db08716636f41b518db986d7a36c2a4568db16916a36c2e0528db0c417236c57c548db17f16236c779d08db1e177c36c285d70db08296c36c3314c995986dccd6ba1b6622ea86d9bfcb21b6640a886d85febc1b667aab06d9c7c897e3a0db1e974836c5a7dc0db68a10fa7681b610dac06dd900a01b6776affadf7d6afeb6134edfad8f4ba7eb74b5a169ef7d6c30055f5b087167d6f0eb51f5b1e417bd6c25056f5b17616bd6c23852f5b1da773d6feeb54f5b161963d6f36350f5b80ad205f7eeb6170abbadcdd6b6eb7575a1dc6cdd6c7515d75b094570c66aeb61052cbadf1d6a2eb7020af3ad84f3aceb6743ad3ad9221a4eb666c23eb8f1d6c3115475b1e453d3f70eb6180283adead6bf6b63a82bdade6d6b76b6170a9dadbe3fbb6b63a8aadad84a2a72339b5b687f46d6e02b5eb5b9c8d5ad6ce1145d69d5ad8436a56b70b5ae5ad8bbba96b6622ec5ad845e9ca1b0b5ba9ad7cd6e66b5735b16196cd6e02b59b1999ad8f1bba6b6105292e0d4d6c328d935b37f944d6cc815e35b0bfd58d6ce3e5a35b25f948d6c55f5c35b1de350d6c9965835b0b4740d6c25adfd5b0b1b5f56cb0344731dead8fffa7ab615ceeead866babab63c1ecead8bafa3ab63f7ef6ad8abfadab62fbed6adb450a5ab6622ee6ad9bfca9ab6640ac6ad85e7a1ab6117afaad85feaeab62b72daad8688a6ab7d802eaad8f3eaaab62afacaad8459a2ab672caf2ad85e9acab6139ad2ad8bc58a6c3255b086d7156c9ca5455b3b856156c7db5055b171d56d27f2b63d0ebcad85feb72b62ffa9cad8651bb2b63b7aacad8adeb32b63bc68cad8b3ebd2b618dab4ad8f0eb52b6684294ad8efdb92b62f5aa4ad8535b12b61a5a2040c256cb0347dddf8ad960682653715b0c6d6c56c328d315b0c1d7456c7ff5515b16036456c780d115b09037856c2b8d615b16e36856c2b5d215b08ff7056c2bb5415b15ed6056ffcb5015b178d1c877fcb617febf2d8562b7cb6107a9f2d8591bbcb63f0eaf2d8423b3cb6188e8f2d8523bdcb62f56b72d8435b5cb614d6972d8b35b9cb62c36a72d865db1cb612f6872d845dbecb614f6bb2d857db6cb610b69b2d9606bacb7165aab2d8fefb2cb63bea2398c596c56d53c59f32d8636accb61946d32d8adca4cb63b72e32d85dca8cb6102ac32d8672a0cb613cafd2d85f2af4b7579add2dc3e6a74b7cc5aed2d8b01ab4b63c06cd2d8481a34b615c6f52d8b71ad4b62dced52d856ba54b615dae52d8af6a94b617fec52d8be7a14b6158af92d841eae4b61646d92dbfd6a64b63f0ee92d8423aa4b6188ec92d8523a24b62f56f12d8435ac4b614d6d12d8b35a44b62c36e12d865da84b612f6c12d845da04b614f6fe2d857daf8b610b6de2d9606a78b7ec5aee2d8fd6ab8b62f5ace2d8438a38b6709e173efb16cefad6c5b173f6b16c78352c5b16ad1f45798b7b45aa62df9c6b18b612ee862d8f7bbe8b6161eba2d85629ace3b45b08714d16c31b5d45b0ca35516c2cf5945b173d4516c7cf5e45b1ee35916c278da45b0b674916c755dc45b0ced5116c27b5845b16ff4116cb235f85b15cf5e16c213db85b0ac54e16c20f5d85b1df55616d68a5985b0c874616c2a1de85b16875a16c7a1da85b17ab4a16c21adc85b0a6b5216c59ad885b093f4216c586df05b1d5b5c16c32edb05b097b4c16c256dd05b08bb5416c29ed905b1f9b4416c311de05b16fb5816cb035a05b3beb4816c5c8dc05b1f235016e3f35805b0bad4016c5f35ff9b080d5fe6c3425bf9b15654fe6cf4addf9b16b957e6c5b559f9b1d490f4663f3610e2f7cd8696adf362d5ad7cd8f86a5f361a12e7cd8486a9f362d4ac7cd8b44857630f9b0c6d7de6c5875779b09a76de6c2bbd379b1e5f75e6c7d7d5809abcd8436b2f3611468bcdc2e6bcf36127ab3cddae6b4f3610da93cd8451b8f362f1aa3cda29ab0f36100683cd8601bf7361446bdcdb518834abbb9b08014ee6c5ac5db9b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cdd8511bb3762dcaacdd8ef2b337770ba8cdd8efabd3762fbeb4ddc06eb5377d1ba94dd8500b93763eaaa4dd8668b1376c67a84ddacf2be376186ab8dd85c8b63763e6a98dd843487563d1bb0801546ec7ec591bb0981446ec2555e1bb1d91586ee2e35a1bb248f486ec7bc5c1bb0bb5506ec2b4581bb1ee9109c603761002ff5d8fd8afd761732df5da9cda7d7666beef5d84c0abd763dd2cf5d8ec8a3d7756ba1ef0fbaec5ffd6ebb1fff6baed0dd52ebbf35d73aec7ff54ebb0ae763aec783d0ebb0cff7daec7bfd76bb157f6daec77fd36bb167975aec586516b9ab5d8bd2b2d7615a21704c5aec31853a69f35d8bffacd763ffed35df1aea4d7720ba097ef1aef0d7546bb0c614c8a70d77baba835d8b73bf5762cf2f41cdeaec2b157809dd5daa12a757618c2ed5dd900ab577b672cd5dd0aea35766dd2f55dc3e6ad57772bad55d8adaa55763beae55df3f6a9577fddac55d84bba1576193ef95dd4aeb44d372bbd15d6caef257532bb177774aef863552bb9bad1bda72576781a895de316bc577c31ab15dcdd69b13ba2bb1ddf48aecf035c2bb9c5d7316685761a22c15df600a05761166fe5d8b59af97617a6de5d8b19a797619e6ee5d8af9ab9761016ce5d8f95a39762d16f65d8ed5ad9761732d65ded2ea597616cee65dc92ea99763beac65d8eefa197764bafa5de86aae9762c8ad5c4ed2efb17534bb0977752ec7bdd54bb0b0f652ec56dd14bb0a79792ec2b149e41b25d84a2b4976708a2728c92ef0975c4bbe7ed512ec29e4109dc25df62ea0976102efc5d8adbaf17614f2dc5dd64ea7176128a6c4ef62ed509558bb0c61662ecb8e518bbf38d7a2ec25150401b45d8acbb5177a7da945d8ed0b91762b62a45d8bf5b11766d9a081ac22ec7935f0bbcc1d0ef36e1762ffed85de02ea61763dfee85d84afaa177e0bac85d9c16a2177983a9004f82ef817560bb15c9682ef307520bb0c615ac2781762ffea05df4d6832db80bb8f1d402ef2275ff3b15c95fcefa275bf3bd79d4fcec7f7ddf3b17df57cec7bbd9f3b1ddf47ceeb075ef3b16795bcec3185a7d9d79d8436a5e761146e79dfb4ea9e763ffac79d8401a1e761806fb9d8f07aee762e3edb9d8bafa6e763f7eeb9d867faae76179ecb9d8b0ca2e762cf2f39de34eace763a8ad39db728a4e7618c2e39de32ca8e76b462c39d9e06a0e76e96afd9d8459af6761966dd9d8559a767617a6ed9d8fe9ab6761866cd9d859fa36763ba6f59d8af9ad6763fe6d59d8695a5676d06ae59d8511a967611bac59d8b72a16763bcaf99dcf4eae677933ad99d8ba2a66763e8ae99d8eb7aa677bb9a16aee4cef8675133b2c0d78cec586d633b17ab68cec2e6d233b0c872d87786767ddea19db847b06762df6819d8535bfa762cd6be9d8fcdb7a763d0e5b0ecf4ec2e65dd3b0a4f574ec28e59d3bb01d474ec7ef47821f69ddd4eada76fe1ed69d8be7a5a76176ee69d8b0ca9a770d3ac69d8630b36330d3b1d457d4ec31849f35ba9dd24eb6a7618c29a9d9ddabaa778cb2aa9dd900b2a76781a8a9df600bca77b672b29d8459b4a762d66929d85e9b8a762c66a29d8af9b0a763e56829d8b45bf2761732bc9dce4eb7276128a92acce4ec59e5d93b258d564eee2b5993be7ed464ee7235e93b09775a4ec7bdda93b0b0f4a4ec2b15c93b083d344769277f13ac49d9ddaa12776402a3f8fc4ec2005713b1fa16c4ec2e85313b6e2504c07a2761002a89dfe8e821b3913b1679444ef3c75e13bc11d584ef6fb5a13be9ad484ec5addc13b08b7504ec575d813b1637404ec2cddfe3b0c375f8ec2addbe3ba1994f8ec7addde3b0ac5578ec20f5aa29cf1dddf6a66b31e3b15b57b8ef84756e3be31d6b8ec59e52e3bd31d738ec5add4e3b08b7638ec575d0e3b16377d8ec2cdd763b0c376d8ede14d363b37f9758ecc815563b8b6d658ec2ff5163b157d798ec79f5663b23c51cb274c761052931d8ea6a4b83c63b0801518ec21b5863b15c9418efb475fa3b1d955e8ec2e55ba3b0c614e8eec8041869ed1d8630ab476776acd1dd900a3477123af51d8b3cad477523ad51df3f6a5477015ae51ddc8ea9477375ac51d84bba1476161ef91d8aa6bfbb3723b258d6c8ef4fb5323b0977748ecded53919a91ddc56b2477015a8c04c48ec7ff5e23b171f588ec33fda23b1679488ec2135a7d9e11d8b3ca84763d3ebe1ce08ec28dd023b08297f0ee1fb525c1be1d859fa7873bc3b0829720e6787610e2ee1de90eab8762d92ce1d8414a38761792f61d8fe4ad877743ad61d8b5ba5876116ee61d8aeba98762c6ec61d859ba1876186efa1df64683423743bf21d6d0ec3185343b173f750ef9fb5543bcc1d650ef3015143b3c270f9f7c877e83ab21df3f6a0873a43b1e2d490ef5075c43b173f510ef9fb5843bac1d410ed5095f83b0c615e0ef4fb5b83bb2014e0ec25ddd83bedad50766b0764b1acc1daa12a307618c2d004fa0ed5095683b0c61780e75077483a941d8b5bb90763c9a92e0d20ef9fb5883bdbed420ee4b85f03b17ad5c0ef83b5b03b15d74c0ec2cddd03b0c37540ec23ed903b3d59440ecc81457c9f01dd900ae2b3603b161b680ec791d203b2c0d700ecfbbd403b16fb600ec59adf959801d8afabffb73fdabfededf6b7fb7d35a15e6cff6c21b5dfdb15c957f6c32c59fdbf7ed47f6da68c1765f7ed8ae4adfb63a8ad7ed8630a5fb6541e0ab0f3f6c5ffd4fdb1f7f63f6c574c591987ed8f26828dbf7db0cc568fa6efb63c9a1e36edf6c7934f0a59bed8f268775bd7db6e5155f6e5ba58b99cbedc0fca2fb68856f3ed846eacfb62e8ad1f4e9f6c7ffd27dbfeed71f6c5b2547db15c961f6c5f9507db1fe57ef6fe7b57bdb1e676ef6c595d3bdb15f776f6c217d5bdb0cbf66f6c277d1bdb17377af6c7ffd6bdb0cc56af6c58fd2bdb557f72f6da3254bdb0a6b62f6c5a1d0bdb15471ef27e7b7310ab9edccf6b67b7d60a15d6ccf6e47b5d3db89ed54f6c7a5d93dbe0ed0b4f627b6d0fef1edccd6ac7b74782d1ed855b9dcfb23db0c0170f6c790543db) (ReplayFast.packedGroup 6 0xa6b6fbec7bad3efb0d0777bec5a1d5efbdfd967bec589d1efbfb7d7bbec5f956efb08e56bbec31152efb091173bec22cd4efb0bd363bec33cd0efb080b77f27edf610dabb7d859ab6df6e42a9b7d8accbadf64202ab7d8bb4b2df619528b7de6bebcdf617a6b37d8405b4df61996937d841cb8df61872a37d8fb6b0df63b4a837d85d2bf5f63f7abd7d848eb75f703229d7d8693bb5f62bfaad7dac7585ef39afb08b346bec78adeafb59795abec2445aafb0c274abec3055cafb0ae552bec59a58afb083942bed63adf2fb0c0b5cbec349db2fb1fd34cbec2b2dd2fb08ab54becb955fc01c97d8fffa25f7c2faf17db26aac5f617aad17d8feaa45f7389a59e4f0bec22cd42fb6fe50659705f784c21ee6c0bed9355fcfbe18d5f3ec22cdbcfb0ab34f3ec2f4ddcfb0c33573ec332d9cfb1d8b473ece1148de9f67d8ae4ad9f618c249e2eb3ec20052cfb1fb1733ec5ffd4cfbefbd633ec5c450cfb1f117d3ec224574fb09c76d3ec5f9d34fb1717753ec2a5d54fb1f97653ec255d14fb0b57793ec235d64fb807d693ef51f524fb1ef5713ec77d544fb783f613ef31f504fb15c97e3ec318578fb9bad6e3ec22c538fb1fb3763ec30cd58fb0ab31e06731f62bce8c7d8414b3ae3e8fb0c615a3ec5e353fd9d47deff6a51f61262e47d8ae4a91f618c2c47dcdd6a11f61162f87d85d9ae1f610e6d87d85e9a61f62c66e87d8665aa1f613e6c87de03ea21f62daef07df0c6ac1f6784ed07d9c22a41f7e5c2e07d8462a81f672420916e03ec5e350039807d85c6bfef62beabfbda41fb7ef618c29fbdcff69e80bdf7b8ebd57dee3ef59f7b15f5581e63ef6171af7bd8afaab0736f7be43d6bdec58dd2f7b0b3773dec30dcdf59a7bd8414b1ef6198a87bdd5debeef7940abbbd8bcfb6ef62d9e9bbdb53abaef671526994d5dec3005977b087145dec2045e77b0b4159dec5a45a77b1e9149dec2645c77b0a0951dec3105877b17f141dec785dfb7b618f5edec5fadbb7b081b4edec306ddb7b17ab56dec29ad9b7b166b46dec2badeb7b1ddb5adec27edab7b0b874adec216dcb7b17e152dedfd458b7b25e542dedb755f37b15995cdec2fa5b37b1dc32c94666f6198af360f4dec31b5537b0ca364dec2075137b1ee378dec278d637b0b6768dec755d237b08b770def9fb5437b082960dec77d59d7181bd8600bfaf610e2bebd85a0b7af615229ebd8b48bbaf61412b45cd75ec5add9d7b0b4d05ff63af62ffef6bd8b0cadaf7957ad6bd8fb3a5af62eaee6bd8607a9af62abec6bd865ba1af6198afabd8414aeaf7d57adabd85efa6af63c9aa278f55ec56d5557b1e4d6cdc72af618028abd8438bcaf7a17ab2bd84a0b4af62a8292bd8fb0b8af619c2a2bd8f04b0af6121282bd85b3bf2f62dcebcbd8ef8b72f63b8e9cbdab9fbb2f61052acbd8f26b32f7517a8cbdf9c6bd2f613ceb4bd8ed0b52f6107a94bdd25eb92f7d87a1da6d25ec31b5897b1df5425ecee35f17b3ecd5c5ed18bdb17b15994c5ec79f5d17b175d102e6a2f62beac8bdd0cca22f63b4ef0bd8efaac2f6771a5d3ee85ee7cf5217b0817705ec243d417b15d7605ec20a5017b1e4d7f9edfafd7e7ba3c16f9ec7bd57a219f3df39ebbcf7a67aaf3d845bb3cf7cfda8f3d8662bdcf61052b73d8afab5cf63bea973d8f26bd813ce7b0c6d539ec328d8e7b0c1d439ec580df67b1e035d9ec2b5db67b16b74d9ec3315d67b0829559ec7935967ba43d459efcd85e67b09f5599ee866417fdd33df19ea4cf62beab53cf19ec225d467b0aef619ec30dd067b0cc57e9ec20a57a7b25c16e9ec78ed3a7b0d3b769ec5ead5a7b0a6b669ec27ed1a7b25e57a9ec79347181b53d8600b54f610e2953dff1eb94f61682a53d8b04b14f63bce853d8662be4f61052b93dc09eb64f7d27a993d85c6a1173d27b618f549ec5fad927b081b449ec5eade27b0a6b589ec27eda27b1e47489ec5a1dc27ba199509ec565d827bc8011ef2604f6d62af38cff1eed8f57c7bba3d6f1ec58dd3c7b0cc5771ec20a55c7ba63d671ec337d1c7b0b4d7b1ee8f059409b63d859bb58f6198a963d8414b98f70c7aa63d8f26b18f74332e43cc31ec29fdf47b0b4d58ea6e8f6d62ada3de6c6a68f7af32ea3dedf6aa8f7c87aca3d8f1ba28f6126ef23d8efaa6c73647b1fff691ec59fd247b157f711ec599d447b0a57611ec27dd047b17ef7e1ec7e7d787b08bf6e1eeb0f5387b15f522ca7b0f613ea6b14d61ed5c9cca1dcc3d8b0cbefb3187b08a37a1edc524f18db43d8f4ab50f6ac1e943db2b88551bc87b08294a82690f62d6ec43d8fefa10f63beae9acfc1ec7ffd707b08176c1ec57dd307b15d7741efa6b5507b08295e88720f62f3e883d8f4bbc0f77c0a1636d81ec5725a07bf75d481ec7515c07bc03d501ec2b9d2fb9c03d8fffa00f77fbaffdd8abfa5f737fbb17ff6feefbf753fbb15d36bee7bf779fbaafdd8ffea5f739fbbf7dd47eec33fd2fb9f7dd8bffadf77cfbad7dd8f7fa5f762f1acc1cf3eef1f754fbb0cd77d4e71f762cf287ddef6ebef7617b2bbdd8630a2f73b7bb0c694deeec935d7bb08a555eec5a6597bb1e390f6c62f76776af3ddd900acf77015ad3dd8436a4f761146e3dd8401a8f761806c3dd8501a0f763c1efddd8bafaf77614dadddd8bc6a77762c32edddc166ab776781acdddf378a3776e96af5dd8459ad7761966d5dd8559a57763d62e5dd85e9a97763fa6c5dd8619a17763ba6f9dd8539ae7762be6d9dd8479a67763fe6e9dd8695aa776d06ac9dd8bcca27761446f1dd846eac7763bcad1ddd0eea47763df2e1dd8f2ca993343bb080160eec7ec503bb0cc17f6ec21a57dbb673d3ea877b7610029edd8436bbb761146aeddaa12b3b7618c28edd8bc6bdb776402b6ddc60eb5b762c3296dd8401b9b761806a6dd8501b1b7614da86dd8b51beb76179ebadd8688b6b7611669add8659bab761566aadd85e9b2b763fa68add8619bcb763ba6b2dd8539b4b7619e692dd8af9b8b762e16a2dd8479b0b763fe682dd8fd9bf3761a56bcdd8f58b73762d62)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb343e976ada33a687174d41a164d0e2cf2e343d6a1a8d0e2e9ac3438fd3a0d0e18cefd43842baf50e2deedd4385f7a750e2f7eed43c741834db5a87b04366a1c7b151a8717277aa1c229d6a871f176aa1c79dd2a871def72a1c2c7d4a878e83041b7150e126285438ae4be50e18c2b9438bffb650e3ffe9943f721ba50e2ecea94385abb250e101e89438f0fbc50e12beb1438adfb450e12fe9143c0a1b850e192aa143a1bab050e3a8ab404c0a1ec10dfc871f155f21ed015bc871d454f21ce0b56b09ee438400ab90e3f62ce438fffa390ff486f6438540ad90e19e2d6438578a590e2ccee64384b3a990e11cec6438ae9a190e2cf2f482fd21c228d74871fff6d21e290d348716637521c798d5487167f6521c574dd8858a438fffbc90f8486b2438abfb490e14ae924384fbb890e2fdea2438fcf93b7b848715d34121eb10df8871fb15e21e710db8871f7176216710ea06aec438b3cac10b58870c676621c5e5d18870cf77a21c5bdd6887159f6a21c5afd28870bbf7221c5efd488716796221fb6b5f08584438426830fbf087a8435c21c57d5b08722bf4c21fce35d0872a8f06886a10e2beac8438bc6a210f391af043b627834436087086d6821c228d208717ff7021e260d4087096d6021c55b500870a3d7fc1c58f57f071e3d6fc1c24f53f07096777c1c759d5f071e5767c1c555d1f0717f77bc1c287d6f07165f6bc1c7afd2f07177f73c1c23fd4f070ba363c1ea60d0f0715c97dc1e2e0d77070b8d6dc1c3185370715f575c1c5e355707b35965c1e8e0c15fd8b83c1c1bce0e15feb3838630b4e0e2bea938392c6b8e0f66b2a3838aefb0e0f771a1e3ec1c1c7515fb0715f55ec1c3185bb07b2014ec1c78fddb07084d56c1cac659b070bd346c1c774deb07b3595ac1c577dab071df54ac1cc815cb0737f952c1c2c458b070cb342c1c2acdf3071fd35cc1c30cdb3070a4b4cc1da0d5d30708dd109a6a60e3e6ec983948cbda0b1307086d78c1c5ffd6307d68368c1c75b523070b6d70c1c7ff5430708e760c1c2b9d03071f577f41c335d7d071e0f6f41c5c7d3d071fbf7741c7bfd5d07b6836741c2add1d0708297b41c79355905b683b728b3ef3ad0708014b41c21b5cd0717ff5341fd20d8d071d954341c2e55f5070aa75d41c7a9db50716974d41c75ddd5070cef5541c767d9507095f4541c2d7de507c2835941e8a0da50715c94941c57d5c5070c6145c668a0f0fda9c82e141c2e3505079c837e41c572579070c616e41c57d588999c83851bbb20e1052ac83f4d6b320f47828c838f7ab3ae3e90708015a41c21b5a90717ff4a41f17f5c9070a295241c58a589071e294241c24a5f1070d295c41c2f1db1071fc74c41c2f9dd1071fe75441c59dd910715774441c2bdde1070bf75841c203da107160f4841c7805c10717015041ef00d81071ef54041c77d5fe07b2035f81c5865be078f034f81c2e35de07178d5781c275d9e070829786a63c0e3f62f7038451adc0f3a06d70385c2a5c0e198ae7038fa2a9c0e2e8ac70384eba1c0e2f6efb03843baec0e2b92db038630a6c0e867aeb03b109aac0e15a2cb038f78a2c0e14e6f3038b39acc0e2ae6d30385e9a4c0e3fa6e3038499a8c0e1a16c3038f85a0c0e1556fd03bef3af40e12c6dd038492af7633a07ca037681c57255a071d456681c31851a07c6597a81c2c456a0708b36a81c32cd2a070ab37281c5acd4a070bd36281c7f4d0a070c337c81c58cd720715b36c81c29cd32071f2b7481c26cd52071ff36481c7ecd12070d2b7881c5a2d620731e56881c7ac5220716b17081ff80d42071e596081c589502070d2505287f80e136ebe03f301b780e3f629e038f78bb80e2ba2ae038b84b380eaa1e8e0385d2bd80e3c0ab6038edbb580e90569603846e8588bcc071fb15301c31c58c0708494301c2945f40708395d01c2855b4070cf94d01c76ddd407482b5501c23743c45ca0384eba280e1052f2038f26a6ce364070d0f6901c586524070ac57101f863544070c616101c275d0407a48d7e01c20a53671bc03d601b700fa8069c03ca01bb00e18c29bacd601c2e359807b4034601fbc75e807178d06876d00fd35a09d6ea01f900d2807de1d04eb7900e2b92a4038afab100e18c284038688be00e1166b8038659b600e17a698038fe9ba00e1016a8038f95b200e3fe68803defebc00e3eeeb003c801b400fabfa0b76c801eeff5c0071db75001c30e5800708394001e30f5fffb1fbd5ffec7695bffbc9394ffec2e95dffb09b757fec2ff59ffb433d47fec21ddeffb0c875bfec7a1daffb17b74bfec5d15cffb17ab53fec59ad8ffb08a543fec586df7fb0b3b7c566eff65a5adbfd9606a6ff61946ebfd8426aaff65f1ecbfde626a2ff62f56f3fd8be6acff6179ad3fd8f23a4ff6198ee3fd986ba8ff7820ac3fd8ef1a0ff63afafdfdf9e08754b7bfb25e56efec5f753bfb15dd76fec77ed5bfb342166fec7ddd1bfb0a6b7afec246d6bfb084d4256757f6109a95fd9902b97f66ff2a5fdc58e8d17b8bfb080142fec7ec5f3fb17ff5cfef59f5b3fb08814cfec5585d3fb1d6154fec2d8593fb1ec744fec5f1de3fb1f2758fec5a9da3fb086748fec559dc3fb176750fec339d83fb0d0140fec59c5fdfb15715f7eee3f5bdfb15f54f7ef1bf5ddfb1ee7577ef5bf59dfb0b8d477ec2d35edfb817d5b7ec31842b8dd6fdfb3ea5bf62b8ee6fd8414a9bf62d8af2e0e37eeabf50dfb0b8d7d7ec5e3575fbc97d6d7ec571d35fb15a7757ec20a50801aafdd17eb2bf68a6a8afd8ed0bcbf618c2b2fd8ae3b4bf6105292fda61fb8bf6198ab960d17ee13f585fb64d5417ef6fb5f9fb08b35e7ec2acdb9fb15c94e7ee6eb5d9fb0bd3567ec30cd99fb15b3467ec332de9fb1f2b5a7ec7ecda9fb0d2b4a7ecb955c9fb31e5527ec5ac589fbfe010ae8613f618c2f8fd8f268571b71fb1ef56c7ed15fd31fb1df5747efd9f551fb15c7647ec20a511fbdbed787ef05f561fbc97d687ed14d521fb1da1707ec298541fb0cc5607eddce501fb59a97fbece3057efb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9062dcb1c7ffdb2c70ce74cb1c75fdd2c715d354b1e4d0d92c715b941316258e3ffef163ef31ac58e192ad1638ae9a458e3cfee1638f33a858e2beec1638ff7a058e10befe63865faf98ef1aab43cef31f598d3cc715b97731c76e55cc78e636731e4e8d84c58e638fffbd98e2cceb6638f33a598bacc79343591e6598e3ffee663e131a998e3cfec6638afba198e3fdefa63842fae98e197eda63d91ea698e3d9eea638662aa98e3b72ca63b73aa298e2f1ef263e8faac98e14d6d26392f2a498e1236e263af3da898ef1aa68c8e131e4d0d04c71db97e31c7f9578c708156e31c339538c709e57631c2f9558c7d3a36631c57d530c58c638ef3bd18e2d6eb463845bb518e2bae94638b1bb918e3b8ea4638f5bb118e3bae846385ebbe18e158ab863841eb618e8f1676d2cc31c20a5d0c790635431fbe8d90c70b674431c5b9de0c70a275831c789da0c7573f6c116418e1802e0638ea0a818e1682c0638eaba018e15aeffa38f6bafe8e142edfa38f0ba7e8e107acc3cf7d1c31b55f470ca367d1e9e8d1f470c1d7bd1c28756f4716036bd1c780d2f470bff73d1ebaf53379a7a38662b1e8f174687a384bbbee8e3deebba38ffbb6e8e161e9ba385dbbae8e107aaba385a6b2e8ed142f83cc5d1ff015e747a3c159d1fa6f5bc09d3a385e1b568b2747156171d1c7b1d474717c761d1c7c9d074716a77ed1c219d7b4715676ed1c339d3b4715c776d1c309d5b47162766d1c20a51b47cc3d7ad1c33156b471e4d3b9c7568fb34695a38514b968e3f8ea5a38ff3b168e2cee85a3857bbe68e2c1eb9a3c7418275bb347b1a34cd1c7a9dd347169754d1c75dd93470cef44d1c767de3470b5f51416c68fa686d1a3d0d1a468f3d46e1a38f62bd50b43471d6760d1c555d034717f77f51c287d7d471ebf6f51c23fd53059ea3cb51bba8e169eaea38f0bb3a8e3c4e8ea38b67bda8e2f9eb6a385dbb5a8f1d060bd6cb51c57d5cd47eaa35351c5c458d4709c74351c5f9df54717175d51c7e5db54708d74d51e3a0c2bcdeaa3e151aaa8e142ecaa38b27a2a8e2b6ef2a385c7aca8e151ed2a38513a4a8e3baee2a38414a8a8f37daac82e151c21c50547c4a37e51c2255794708296e51c2f2539471fc97651c779d594716b76651c22dd194715d77a51c58dd69470b376a51c30dd29471dc77251c34254947f7f168fa7128e18da84a38651be28f8f86b8a3edf6b628ffa4698a3860eba28e143aa8a38ffeb228e2c0688a38f01bc28e1206b0a38681b428e15c690a38b71b828e2dcea0a3856bb028e2d6e80a3d21ebfc8e198abf23d1e0b7c8eeca29f238b9fbbc8f2646af2385b7b3c8f66468f23bd7abdc8f8012b72384aab5c8e146a97238baab9c8e6a1ea72385e9b1c8e3c168723b26abec8ef572bb238f57b6c8e3cf29b238634bac8e3aa2ab23a868b2c8e100a8b238468bcc8e40da16dad991c2005a6470a01245c64c8e2bd2e3238b32a8c8e1862c3239bbca0c8f2a02e500fe91fa6f57a47f8236e91c779d3a4715d77691c58dd5a470b376691c30dd1a471dc77a91c2add6a47b7bd6a91c56d52a47f9c37291f848d4a471f456291c5d150a4717d77c91c7f5d7247e9236c91cb95532476de106657a48fe246a923a686b248e3ba68923e1248a903e2471f555891f6365a247086d4891c7954cfa9e123b67ea848e11bac12392f2a048e2dfafe238f7eaf88e13f6de238afda788e3bf6ee2385fdab88e126ece238bd5a388e10d6f6238535ad88e2cd6d62385cda588e3cb6e6238b6da988e3c76c6238ba3a188e2dd6fa2385adae88e17b6da238563a688e2a8eea23856daa88f541aca238feba288e3af2f223e111ac88e1532d223c111a488e114ae2238ffca888e10867814e111f6f75044717d77e11e708d7847ec236e11d6bd41a559c23968787cabd84708a35611c328d9847af434611c5855e8471ea55a11ffdd5a8471de34a11c34b5c84716935211c754d884709634211c790c54f1f8238662ae08f5046d8238600a608e10e2e82384a0a6d0b5047f0236411c205d1047a3c17c1e7c08e1802b0238438b408f7f869023f4d6b808e1682a0238b04b008f037a8023d7e1bff0e2b6aa7bcdfe1c77d5bf87a7bd4fe1ebf0ddf870aef641e6bf0f987acfc392f2a3f0e13f6f7c38bfdadf0e2f56d7c384b5a5f0e2fd6e7c38f35a9f0ec31e5074e3e1c76850f8717a17de1d9f15778708616de1c774d3787083375e1c78cd57870bd365e1c30cd1787093379e1c78ad678716ab69e1c32ad27871ecb71e1ec70d47877f0f61e1f6fb507870c017ee1c21c57b877ebf6ee1f270d3b8795c376e1c55055b87176166e1c7d851b8708e17ae1c78256b8709096ae1d5cfd668595c3dce1b970e3bcea5c38b1bb170e166e85c3861bbe70fa49a0936dce1c21c5b387e9ad4ce1e9ef5d387160954e1c56d50379c9c38b73a270e15aef1c3f4d685adb6387087168e1c31b523870ca370e1c77d543879ac360e1c307503870a1d7f61c580d7d871e036f61c240d3d870ae37761c5b8d5d8716e76761c2b5d1d8716b77b61c33156d8778d56b61c5cfd2d8776297361d55fd4d870a6b6361c246d0d870d097d61c5f35758709516d61d674449b19ac3f961bab0e104eaac3840bb2b0e2bae8ac3bc6aaf443e587a7435961c779da58708b74961c58ddc5870b375161c30dd85871dc74161c78ddf9870ab75e61cb955b987dbed4e61c24ddd987d4c35661c785599871f454661c5d15e98717d75a61e3ae43fadd4c3a929a530ed32ae4c392f2a930e2dfac4c38f7ea130e14d6f8c384fdae30e2bf6d8c385fda630e3dd6e8c38aadaa30e2eb6c8c3869da230e2a8ef0c38463ac30e2f56d0c38435a430e2cd6e0c385cda830e17b6c0c3856da030fb7baff43d506afd0e2faedf438feba7d0f5e86ef438b0a961635e8708a367a1de0551e870be37ba1c2f356e8709636ba1c2a4d2e87094373a1c2c0c1845a7438600b1d0e10e287438662bed0ef1aabb43f4deb6d0f4f7a9b438aa0bad0e2ec2ab438fb0b2d0e11c28b438f04bcd0e1212) (ReplayFast.packedGroup 6 0x2e555bc97394e2ffe8e538fffbd94e2b92b653e2a1b594e137296538adcb994e3b72a653ccc9b194e3b9e86538627be94e3dfeba5384ffb694e3ece9a538babba94e181eaa53848fb294e2abe8a538edfbc94e2efeb2538fbfb494e12fe9253c429b894f78a6a253f629b094e155e82538fa2bf14e18c2b404de29c5ffdb8a743754e29f914c2bfdec538630ab14e2ffecc53da02a314e2e8af4538ab7ad14e2bead4538bc6a514ee706ddccf229c2b1548a7e6856229c768508a77a8b7c29c29ad70a7091b6c29cb03530a717ff7429c318550a70cb76429c2d351bf188538bffbc14e11bab053ddc9b414f130690538ff2b814e17caa053dbc9b014e2bfe80538562bfe4eb29abf93f342b7e4e3bf69f938630bbe4e14d6af93865bb3e4e10528f9385a6bde4f44f267f4dbc9c5ffdaf27abe34bc9c32ddcf27082953c9c33158f271e4d43c9feee5f727a27905ef6ee4e2ffedb938b8aa6e4e192aeb938f4aaae4e86eacb93f8dca2e4e3c8ef3938aa3ace4e168ed3938bd5a4e4e14d6e39384b5a8e4e2fd6c3938b8da0e4e1736fd938635af64e1636dd93e6c9a764e3b42ed93a83aab64f9372b404e6c9c5ffd1b27c5937ac9c31156b271e456ac9c55bd2b270aaf72c9c57a54b270c690b4c7164e2ffe8593da02be64e18c2b993865bb664e3c9ad878ccc9c7ffdd327fd6354c9e5d8d932715c944c9f150de32715b958c9c76e5a3270bb948c9c2055c3270ce550c9c279583270be540c9fca4dfd27167f5f49c79fdbd27157f4f49c75fddd2716675749c295d9d2709f74749c57dded2717ef5b49c7e7dad27085f4b49c22fdcd271ecf5349c5e3d8d27da934349d0dd5f52715f55d49c318597d9da938fffa6a4fc86aea9385bfaaa4fcfc6ca93bf65a2a4e2e8a442af949c2005652715d36949fd24d25270c817149c2a05452717c76149c5a9d052709677e49c559d792708e76e49c339d39270c277649c589d5927e4356649c7b9d192715f571dc7d24e18dab4938651b524fde2694938b01b924e3c06a493846bb124e2c1e8493858fbe24e16beb8938bdfb624e2f9e9893ff89ba24e17fea893841eb224e158a88938691bc24e188eb0938535b424e2d0e9093b828b824e3fbea09384fab024e18c2809392c6bccb3fe2715f55f89c3185be27abcd4f89c21342e7def138600abc4fd626cf138ea0a3c4e2e22f7138ff3adc4e3e2ed7138b4ba5c4e10aee7138eaba9c4f3626c7138f6ba1c4e2beafb138630aec4f579adb13842682e5b3627083d5eae7ac4fba26ab13f189b2c4e12ee8b138f7bbcc4e3feeb3138587b4c4e158a931392c69ace3c6270c6d5189ef44d86271fed4189c3185fa27258d73166f44e18c2f38cee89c30053a2708717689ec44d5a2709416689c55051a2717617a89c7d856a2709c76a89c7f1d2a271ea77289c759d4a270b676289c2b9d0a270a277c89c789d722715f56c89c31853227abe37489f4f35522708dd6489c769d1227b68d7889f1e34e0a1b1138400b444e10da9113dbf1b844e1452a1138b14b044e3c5281138694bf84e17cebe13853bb784e2cee9e138abbbb84e19eeae13857bb384e3bee8e1385fbbd84e141eb6138edbb584e136e9613c871b984f2426a613ad99b184e3e8a86138ba2be84e2f6eba13843bb684fffc69a138fd8ba84e18c2aa138bc6b284e867a8a138f78bc84e15a2b2138b58b484e56ca0d04c909c7ec5c42725e55109c27ed842715fb4109c77edf8270bfb5e09c57d5b8270c614e09c5e35d82717ab5609c21ad98270a6b4609c59ade8270b9b5a09c796da82716db4a09c78edc82708fb5209c5bad88270b5b4209c2f6df027091b5c09c551db0270adb4c09e038dd02717b75409d0cf590271f774409c2135e02756495809cfbbda02716fd4809ea835c02708775009d884d80270ad14009c7bc5ffc70a735ff1c59cdbfc715734ff1c2f4ddfc71fd357f1c24cd9fc70d0b47f1c7c2defc70aab23896df8f0fc6d7e38ebba5f8e2feea7e2f3f1c237557c5a7e38afab1f8e18c2db4cc3f1f4f8df7c70acf5df1c753db7c716174df1c273dd7c7174f45f16af8e2beacbe38630a07e317c715f579f1c318567c7ebed55e674f8e2bea93e3c1f1b8f8e147aa3e3852fb0f8e19fee3b8c1f1e378dfbc715955ef1c2a5dbbc708ef4ef1c2e7ddbc70c6156f1eaf359bc7084d04cf6378e18c2f5e38bc6ad78f09c6d5e3a81aa578f91c6e5e3c221a978f0bc6c5e38426857bb0bc708017cf1c21b573c7c4e36cf1c765533c70b9574f1c767d53c70c5f64f1c757d13c7090178f1c7c0563c7166d68f1c5a3d23c7af8d70f1c30d543c762ed60f1c2f4d03c7158b7f71c2e2d7dc70a736f71c33cd3dc7170b7771c7cad5dc71fd36771c58cd1dc716e97b71c23cd6dc70b0b6b71c21cd2dc70b2b7371c7ea54dc71eb16371c5ac50dc708d17d71fd38d75c752536d71c237535c725e57571c788d55c709fb6571c57ed15c71dfb7971c2fed65c717ab6971c21ad25c70a6b7171c59ad45c71e5b6171c5b6d05c71e3b7e71c2f6d79c7091b6e71c2b6d39c780e37671d7db559c7162f6671c2ebd19c708f923897d38e3f62b4e38fa2b538e2e8a94e38b17b938e175ea4e385c897d3389c75e5175f66138e1002f8e38fd8ae38e3d02d8e38f88a638e1122e8e38f2baa38e3eaef47ce471d40d511c7c0e37871c567d61c70abf6871c2efcc0e990e3844ab838e8f16a0e3fbf88b03381c7c44d55e66038e10e2ff638fa2afd8e501edf63d926a7d8e18d2ef638452abd8e3af2cf638ab2a3d8ef02af7638bfcadd8e1a12d7638edeb20d32ec71fff73b1c7cdd4ec70d3763b1c275d0ec708377db1c579d76c715c76db1c2add36c7173775b1c28dd56c715d365b1e3af516c715b979b1c76e566c70bb969b1c7f9526c7081571b1c339546c709e561b1c2f9506c7d3a346317f58e1262bd638b0cb758e3ffe9d63dcb1bb58f12c6ad638f63b358e2cae8d638ae9bd58f2686b5638adcb558e3b7295638ff2b958e102aa5638672b158e13ca856385f2be58fa746))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb7538fffb5d4e2fde97538f0fb9d4f3326a753c6a9b1d4e1372c542c3a9c5ffdf6a71fff5da9e954db6a709ff4da9c5d5dd6a70c0f55a9c247d96a7155f45a9c76fde6a71f7f59a9c25fda6a70cb749a9c20a5c6a7c35351a9c33156809c3538662a0d4f3aa6fd53eaa9af54e3fcadd5386089ac533aa7f1b976a9c551d5aa70a6b66a9de355f2c18d53ccc9bd54e2ba6b55384dca4d0baaa717ff4aa9e954dcaa7177f62a96954e2cf29992e2a9c5ffd0aa71eff7ca9c27fd72a7091f6ca9c76fd32a71f7f74a9c5ffd52a715f564a9d9f1512a71dd378a9c78cd62a70bd368a9c24cd22a708b370a9c7b2d42a7a54960a9c313d02a70c797f29fbef57ca715b96f29c773d3ca788537729ef14d5ca7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91f4a69c257dc9a7155f5269c56fd89a71dbf4269c5dfdf1a71f7f5c69c25fdb1a70cb74c69e1d4dd1a708295469c2e1591a70be54469c5ffde1a7a0d35869e434da1a716955d5e6434feea6e0d3cea9bbef341a717ff6069fdd4d01a7c5437fa9c26e57ea70be56fa9e664d3ea7176777a9c2d5d5ea7080f67a9c257d1ea715bf67297dd4e2ffe) (ReplayFast.packedGroup 1 0x5169e954d85a717ff4169c7ffdf9a7f7535e69e834db9a71eff4e69c27fdd9a717675669c7d9d99a70b574669c5d5de9a7080f5a69c303da9a7)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107)) (b6 : f 6 = false) (b7 : f 7 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b51 : f 51 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 14, 17, 65, 73, 77, 84, 86, 102, 169, 193, 200, 215] := by
    by_contra hno
    have : (pos 6 ||| pos 7 ||| neg 8 ||| neg 32 ||| neg 36 ||| neg 38 ||| pos 42 ||| pos 43 ||| pos 51 ||| neg 84 ||| neg 96 ||| pos 100 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 12 : Nat) ||| 2 ^ 14 ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 102 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 215).testBit k = false
      have h12 : (2 ^ 12 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h14 : (2 ^ 14 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h102 : (2 ^ 102 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h12, h14, h17, h65, h73, h77, h84, h86, h102, h169, h193, h200, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 14/2=7 by decide, show 14%2=0 by decide] at ek; simp [b7] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 102/2=51 by decide, show 102%2=0 by decide] at ek; simp [b51] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b7 : CertH5.Sinz.extAssign p w 7 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (7 : Nat) = CertH5.slot 6 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, true, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b51 : CertH5.Sinz.extAssign p w 51 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (51 : Nat) = CertH5.slot 50 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (50, true, false) (by decide)).mp ⟨i, (coord (q i) 50 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b6 b7 b8 b32 b36 b38 b42 b43 b51 b84 b96 b100 b107
