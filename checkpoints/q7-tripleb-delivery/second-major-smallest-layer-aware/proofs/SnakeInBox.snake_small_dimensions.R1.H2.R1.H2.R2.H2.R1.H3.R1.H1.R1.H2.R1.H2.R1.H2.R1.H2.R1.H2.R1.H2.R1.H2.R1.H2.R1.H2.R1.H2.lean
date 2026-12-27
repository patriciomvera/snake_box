import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x132834)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd45a1246)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13ae6e280)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4d62234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xed5d3254)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x104a07) (leaf 0x157ea8290)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c4f89b)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x111e1c436)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x12781e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689288)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13d8ca)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x165ec4586)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10d613266)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbdd742e6)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf4de2258)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14b866)) (leaf 0x2023fc7d8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac668cb)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1468dc)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x121892)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1706d929e)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x20230440841)) (.fork (leaf 0x1b22644a889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10a60d418)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13de74282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb8d6a236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12363f272)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xf0dda256)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14a8e4)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac578ab)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe3dc037e)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1458da)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x120810)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xff5f73ec)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14e8ec)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10fe18268)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x145683286)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13c848)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xf8dea25a)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11b62f26e)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe95cb252)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x15369f28e)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd0d9a244)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1318b2)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x176ee65ca)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10960b414)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd5da4346)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13be70280)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12163b272)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xeedd63aa)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x15a6ad292)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc578a7)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc758723e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfe5f525e)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x168eca592)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4d81f) (leaf 0x2b5))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10e615266)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x10416f) (leaf 0x142e7e284)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbfd782ee)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x128e4a276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x12d8aa)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13783e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc8250)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x150e9a28c)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xced96242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x136e6627e)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff3fc)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1736df2a0)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xde19c27847)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1338b6)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13f6774ec)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbbd702de)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12c828)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15e6b5294)) (leaf 0x1f63cc6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1be35c678c7)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13683c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1288a0)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xcad8e240)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x133e604be)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xda1742684b) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14f86e)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5788f)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdfdb824c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x146685286)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x18e19c23843) (leaf 0xfb5ef25c)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x164ec2582)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd259d338)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x140850)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x106605262)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622b41882d)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x108e0a264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13b66f280)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb5d64234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x139842)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee5d5254)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1498e2)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1358ba)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe25bd24e)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1686c929a)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10de14266)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x14267d284)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11d88a)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xf5de4258)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x160eba296)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe75c7250)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14fe9828c)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xcdd94242)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13f8ce)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x1508f0)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xda19426845)) (.fork (leaf 0x1b22844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10ae0e41a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb9d6c236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13a8c4)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf1ddc256)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15deb4294)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba354668c5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11562326a)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe45c1380)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc9d8c240)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x16c6d129c)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x110619430)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145e84286)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc2d7e23c)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x12e8ac)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x14c8e8)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb1d5c2b6)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11c63126e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea5cd252)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1546a128e)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd1d9c244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13866927e)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0x105e04262)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1422644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x109e0c416)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x141852)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xb7d68236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12263d272)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12b8a6)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15b6af292)) (leaf 0x1ee39c6b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c5b8a7)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe35bf37c)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xc7d8830e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13e84c)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1696cb594)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b9))) (.fork (.fork (leaf 0xba15429845) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdd5b324a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x108a0f) (leaf 0x143856)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x129e4c276)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf7de825a)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x161ebc576)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11a62d26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x129822)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1478de)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x122814)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x103e003fe)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x1518f2)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10ce12266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12589a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1428d4)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xbcd722e2)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf3de0258)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15eeb6294)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x116e2626c)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe65c5250)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14d693524)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xcbd9031e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x16f6d729e)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be35c4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11161b434)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x144858)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xfbdf025c)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3584)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11a804)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11e635270)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12a8a4)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x156ea6290)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x123816)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x107607262)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1328b4)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd4da2246)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13ae6e4da)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb5563234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeddd4254)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c5d89b)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f65727a)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xfcdf225c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d86a)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10d613424)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x141e7c4f6)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11d80a)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf55e3258)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14b8e6)) (leaf 0x2023f460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63ac6d8cb)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2826c)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14f69728c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xcd593242)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13f84e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x102dfe260)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x150870)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 45 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xba15426845)) (.fork (leaf 0x1722844c889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ae0e264)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb956b236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13a844)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xf15db256)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x114e22442)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe45c124e)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x120890)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c)) (leaf 0x1ca31452865))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x16224446889) (leaf 0x16bed029c)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3345688d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdedb624c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x145683504)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11e88c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x14c868)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11be3026e)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe9dcc252)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x108177) (leaf 0x153ea028e)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd159b244)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19e13c25847) (leaf 0x105603262)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x109e0c264)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd65a5348)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13be704de)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x11b806)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x121e3c272)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12b826)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x15aeae292)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c578a7)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe35bf24e)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xc758730c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13165b27a)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1696cb29a)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023c440871)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10e615428)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdcdb2362)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10716f) (leaf 0x142e7e4fa)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc05792f0)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12964b276)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xf75e725a)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x161ebc296)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c728e3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1378be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe7dc838e)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14785e)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xcf597242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x103e00260)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x173ee02a0)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10c611266)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x12581a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142854)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xbc5712e0)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12c8a8)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15e6b5568)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de39c678c7)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1368bc)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xcb58f240)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13466127c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14f8ee)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3545a895)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11161b268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x146685508)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1656c3298)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb355f2bc)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11de34270)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12a824)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1566a5290)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd2d9e33a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1408d0)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x106e06262)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x17a6ed2a4)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1622bc1882f)) (.fork (leaf 0x1422644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10960b264)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd5da4246)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1398c2)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee5d53a8)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x159eac292)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3945a8a5)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe2dbe24e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13065927a)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12f82e)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x168eca29a)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4d88f) (leaf 0x2b3))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10de14426)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x14267d4f8)) (leaf 0x1f63bc7586b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbf57723a)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128649276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12d82a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1616bb296)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x118e2a26c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe75c738c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15069928c)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xce595242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13666527e)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1035ff260)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x172ede2a0)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xea1942a845)) (.fork (leaf 0x1b22e44c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x133836)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13f677282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba56d236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xf25dd256)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15deb4566)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x115623444)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x128820)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14ce9228a)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xca58d240)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x10314b) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x16228448889) (leaf 0x16ced229c)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 1 (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c4f88f)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdf5b736c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x145e84506)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc357f23c)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xfadee25c)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2298)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb255d2b8)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1f636c6589b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeadce252)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x148860)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd1d9c336)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1386694d0)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x105e04406)) (leaf 0x1e234467851)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10a60d264)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1418d2)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb8569236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xf05d9256)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14a864)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x114621440)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe3dc024e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc8589310)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13e8cc)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xff5f725e)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14e86c)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023f44087d)) (.fork (leaf 0x13e26c4781f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1348b8)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdd5b3364)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x144e82286)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc157b2f4)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12a64d276)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xf85e925a)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd296)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63cc758e3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11ae2e26e)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1298a2)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x122894)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1376674cc)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x131832)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x176ee62a2)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ce12422)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b284)) (leaf 0x1f63bc768eb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbd5732e4)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15eeb656a)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c668cb)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762726c)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe65c5388)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14685c)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x121812)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x13625449883) (leaf 0x16fed829e)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x111e1c268)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe0dba24c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1448d8)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13d84a)) (leaf 0x1d239471865))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xfbdf03de)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x165ec4298)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11ee36270)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xecdd2254)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1576a7290)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x123896)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10760740c)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x348c2298491089d378e2be86409bc3058c406815c9bbf192442e86469bbb14cc29a87ce9bb7175c42d85da9bb3179c2f08d1c9baf1ed41bd813d01e605626eac7b90b6e1d3c2e94dd386b20d126e8c7b70762179c2e34dcf86d20d0a6e6c6890d1e1f3a6e5c36d0f1e1eca6e2c6511b893726340867b0f9d371e3e0877f0aee1c143764db19b6218cc6e2c6551a39370e0e68d169b831ecc1b4805d029d36fe1f68dad0f7536f6263884b098136ee1b4836b0a2536e61f787ad010236de04f80a11a3536d63be876d069536ce2ec87b89b631eec3178cfd0c6536be3d6825f00a201e26d6c7ad04be015403c4dab8452089c68b4da98416084468d4da7984a30d26b0cd61152136966b08a8e9b4735845464da19ac22a2a6cfcd61151135666ac89a49b3b35644d14d9b9ab226826cccd59133d365e6ac899c9a8f351c4cb4d959a8e26526c9cd47132536466a389909b1f351c4c74d4b9a9625e26c6cd4b12ed362e6a589749b13352c4b94d879a9625c26c2cd49122d360e6a489149b0335244894d7f9a9224426becd5511e9353e6a788e49af7353c4714d519aa2235a6a2cd5111a9356e4638d5b1a8a22e26bccd5b116935de3d280c29aeb1e9402b4d738d061ef26b8c1ab0ada1efa6b7c5810dd535b62638839098935ae23284c49ad3110c22287ce9acf1efc2b186fb0db5359604b87ae9ac72a8c2c28aa49ac32a146928a869abf146c28e851f0a42347430086050f9d35063d9818908de143a69dc051009934f63db81e118a207a26a5c96d1a4625ba6a3c98b131a350e23884730f6603443e04d3f92f61fe44be4d4d934e039c4d44d59933234ac4cd4d539282021c4a14d5d9aba254c4a089431aa635746ab8d4912a635644838917125235744aa89311275354e48d87f3123935664a1894111fa1fac47f4d5d9aba35646a489191aae242c6a988fb1a9e23ac6a68d3f1a86351c6a58d3d1a7630cc618887a9a7734ec4444d3d9a7a225a6a5cd4b1141351e6a388ae9a87350c45f4d3f9a7e233a6a6cd4d11b935666a48d571aaa353c6a8892d125e246c48e8917120e242447e88ff11ee239446b8d591a8a350445b88b91166229c65288a49ab3231c46088c3011e35626aec931127d356e6ad88a31a3e22926adcd41114d356621587ae9a932434694890e9aaf35546a988f89aab35546ab8d491a8a350446488cb118622dc45c88b3114e328c4524d579aa223626aacd4f11cd354e6a98d511a9a236a6a9cd4f11d135464688d2711a5353e46f8d2111c1353669f8d49119934fe6a18d3f1179350e6a38d431159351e6a58d47113d352e6a58d4d186230bc43c4d4d9a76221a6a5cd3d1129352669f8d45117534fe6a18d3f1155350e6a38d431139351e6a38d49185e30b443b4d499a7622126a3cd3d1125351669f8d41115134fe6a18d3f1135350e6a18d45185a30ac43a4d459a76220a6a1cd3d1121350669f88991a82350c6148c2710e1350e69d887e9a8334f44464d3f9a7e35046158c2910e5350669d88809a7f223c69ec7a9111534ee3d2887c9a730024418800a9a6f0024417800a9a6b0024416800a9a670024415800a9a630024411800a9a5f0024408800a9a5b00143ef80069a5700143ee80069a5300143ed80069a4f00143ec80069a4b00043eb80029a4700043ea80029a4300043e980029a3f00043e880029a3b1eac3d387ca9a371ea43d287c89a331e9c3d587c69a2f1e943d487c49a2b002c3d180089a271e840054d118f22002a687c761001534363af800a9a171a8c0054d098d42002a683c69f001534162cc80069a07165c0034d018b2a001a67fc593000d33f62c8800699f7163c0034cf98b1a001a67bc58b000d33d62c4800699e7161c0034cf18aa6000a677c551000533b62a6800a99d712140034ce98906001a673c481000d339623f800699c711f40034ce188f6001a66fc479000d337623b800699b711d40034cd9889a000a66bc417000d335620a800699a7104c0034cd18822001a667c40f000d333620680069997102c0034cc98812001a663c407000d3316202800699870f940014cc187c6000a65fc3e1000532f61ef800299770f6c0034cb987b2001a65bc3d7000d32d61ea800699670f4c0034cb187a2001a657c3cf000d32b61e6800699570f2c0034ca98792001a653c3a7000532961d2800299470e8c0014ca1800e0e840024c9f800e0e7c0024c9d800e0e740024c9b800e0e6c0024c99800e0e640024c97800e0e5c0024c9580060e540004c9380060e4c0004c9180060e440004c8f80060e3c0004c8d80060e340004c8b80060e2c0004c8980120e240054c87870e0022642c3850011320e1ba800899030ccc0044c7f8662002263ec32f001131ee136800898f3070c0024c778382001263ac1bf000931ce0de800498e3064c0004c6f83220002636c18f000131ae0c6800898d3062c0044c6781b20012632c0d70009318e06a800498c3034c0024c5f8172000262ec0630009316e030800498b3012c0004c57808e001262ac0450009314e021800498a301040024c4f807e0012626c0230001312e0028021000d3126002801f000d311e002801d000d3116002801b000d310e0028019000d31060028017000d30fe0008015000530f60008013000530ee0008011000530e6000800f000530de000800d0005) (ReplayFast.packedGroup 6 0x18ba79ec5c50f6d3ce65ec8bdb1e720c8c3e04f3b863e0c3c3e64f3997b21d4c5ed4f3795f2084c57d4f35945a148c5174f33967a195c59f4c758f6e078463a81e29e63137c0968d1d1e5f34b468d4f2d94d63c345344f2b947628f45168a2f1442203c50c4f2995f217a457d4f278a1a1eca792c1e50f6d3c8e3d680790fda01da790c31d0f721d6c18b87c09e3f1edc0f487e303c93b7e6ec8edf1a393c76329864f0f9d3c6e30786131b9f373c3e14f1987de1eb404087e300f93c5e3df81a706b20a6278ac31b01be0bc2789c5ab1e230ebc2e14f0f8922124c68c4f0d8a821ed40c081890f66151c3d74f0b8f6a05ac72f4f098f6a05ac0ad8f07827e04f468b4f0587fe10c2781c46f09793c063a88de69ab71edc6588cb90b81354e12986570f75352610287b89aaf1efc13b82f50531355615b87c09abb347c1d44d83893a125c68c4d858f6e167c39d85ca9a971ec428488470a09351e3d984670a3a14426acc6170c2a346269fcaf904362bea77ecefd1a7e35646a38d8d1312352c6c28d831aba35546ab8d4912d2255c4b5891b1262354c48d895711da01d43d64d5391ea24246a9891d123625644ab88fd11fe021421287ae9aa7245c4828915125624ec6a9894e9b07360c4928931127136164988d85127625446ae896a9a7f35344d94efd938a270c77e8d3f13693bf66c689851b2a36746a8cd4d136136366c68d511a9e254477e8d85127935464b38d4f129625044a1896512b21fd44ab4d4f9dfa24c449c4eff9b02248277ecd811b06249a6c0cd811dfa3bfc6a78d511df6356a77fcd6311e53bf677589029df73bec3d788c3078a230277dc8c11cf6230a77cca771a5e29e277bcab11a5a2aca77ac7bd157e16f45604ead8f7a2db43498b6a9afb35f475687bf17a21d145e74d7d8f6e2f3c1848bd09d5b2f3c7448bd09c2f385c5fc8ea717ed385e3df8e1717f23ab45fb4e179c2e1f0a779cc151a6e305a69ccc1d1a72307a6c2cd83125636147758d57120d360e6c18ef31ac635f2779ceeb1209358e47687b111de37b43d64d4d934e35343da84a113513bc67788aa51546358c0dd87c09de31ee4551858315493bbe3df826f1bd53bb63d9846f0a761452775c8fd1be623fa774caf3160a2c1c57c8afb15da207c5714ee78f8217442e786f29dcb34746948d1a9dc711942614ee18f7e33e467986d49dbf15842e54edd8f6e17142e583b119e6347276dcead0eca0d3276cc51f0a3a376276bc5f50f9d3b563dc85d30bba0ee47678d1d0bda1f3a767c5eb1d9d3b4e28387b09da32ecc16d8bb49d9f17c468e4ecd8e7a1cc2765cd431be6142c0a74ec98b3e1cec3984ec7844617a43db4ec58f721d5c6f38ec50af63b0a762cea30ba53b0e6f38d189d831ec43b685029d7f2ecc1668bb49d7b130466e8cbb1a393aee3df86db10ae1b7275cc7af199633542194eb78c5a1eea75ac4ff0f61337625e8cdd09813ace112821d1a353ac62a1846909793abe5168a2f0a5e1ec2756c35b1d4e1efa755c3490f853aa635686af1a31338e66d8ce3097d3a9e3bd87b09a7b1edc0f48d3d0f7e0a8414c8c7718ca346a752c5810c953a8e2d785b51a313a8616182c51a353a7e035806d1a2d3a7614482871a2d3a6e3dc820504121f9c34e87ae9d3317fc3048d1c9d2f1eec31988570c69331e3d78435198e10c274ac62f0f753a4e36b87be9bfb192c6fe86409d232ecc37f8bb49d1f19a43368d1c9d1b1ef442186789d1713643e74e89860a1d043db4dff817e37fa743c7bf058a02fc14e4e858f7e0b1405f829e9d071ed40c18e8181ba378273fc2bd0ff60ada73ec68b0d2a1f3a73dc03d078e1ee273cc4f709ea39de2d18d189c2f2fdc5fc8e170ede1eea73ac4c5106a130a739c6650cbe3472738c6b50d663462737c5a50b8539b64ef89f49cd7192c41e86449cd3026c3d74e678c6e1eea732c5810eb237ea731c2711c593986325883f0c91397e0ad87b49cbb0b743e64e5b9c0e171272cc46b0dd5395e5f18d3317c939566628ccd0875394e404815a9bfb332c6fe4e518f6a05ec7054e4f84ee0d32726c59d0cf1392e5d98bb50e161c3468e4e49813a1eba723cd1d0ac218da722c6911bbd390e2a185451ac9390613887be9c7f123c3984df39be610043d74e3d962e2ca270ec48f0eae167c70e4d3196ee34c45bc4e35980638d271dc821069538e628b87b29c6f09dc1a24e119c22303271ace111815388671087ba9c671be437b87ce9c63169c2e14e2f8a8614fc2a58e0b0f6538b61ac834c9c571bbc3e04e29886e20d421c4e278f66050471387b09c4b06b47124e278a3a145a712c56b0f7d388e3dc83130409383e3c58e0e9c43092c40b824c9c3f132c2624e1d90de1cc270dc4cb099e1f3a70ccbb3058e2ed270bcbf706be2fe270ac5dd1072176a709c6610f9d38466038d351811383e237850c9c1b1a343244e0b8f6a04dc6fb4e09897a213c25f4e078bc617943e74e058b0a1f02701ccd51a3938062bc85d29bff0a7440b829e9bfb341468e4dfb8f72175442f85d29bf305743da4db19b621eea6fbc1590f6937d63dc8df51032080a6fac2070f7137ce02f84030f6537c60b187b49bdf072c0e38d169bdb01541f787ba9bd71efc14c82a118ca0b0c68d4dc3839e370a67bc64119ee191a6f4c0cf0565379e23584bc9bcb)) (q (ReplayFast.packedGroup 6 0x27426cdcd4d139536864dc89ca9e5b3bc47968afe9de33bd47788aea9deb3bd46d08d9b1b3e2a6a77acef515a9368680e8da1203e298280ed01b203a292a80dd019203628d280cd0152032287a80ad015202e282280acd87202a27da6c3cd8f1b0e27826c7cd4d1b1e273261ecd21187a36ac69d4d4d9b2e35344dd5055987230dc68f80391bde009270bcd2100d6014409a804c9dcb08942f785f9043a3b92798c4d7024a3cc2779c32d065535f61c083289dd70e040984d959b2a251c7758d7d12bd365e6ca8d971de6252272bce571c2d409672b9024a0434084812505397622f02828cbaf1781413e5d88bbea09b2ebc5df504b971a2e7a824cb8d1739411e5ad8d44a08b2cec5a6504396722d32820cb3b169540fe59c8b4aa07b2c5c595503b96322ca281ccaf5161140de57b8b08a06b2bdc58550339b122b7a6b0ca551ac140c652b8d60a05f28ac51f502d945228fa815ca2b148136364fe8a129b1727fc50a4efd9dfa27b26c0cefd13d536566ca8d811245365648f89369b4f303c6d34d9d981e304a814d02913a9354681489d29dfb40a477e89d69b3336644de5029a05235446ce8d951b1636344c350299b322702813cd99137d369e6088da69c2330147084e1797ea385a812cbf31c2d3d0e5f88f42a0472fbc7a14e57979a395a810cbcb1cad3bee5e48efa9d5b2f1c77d4d79978a35e26a2cb691a8935ee5b38d7a9a632d946988ead16e134c66988b7c9e5b2b9c778cef515a136265508d889b232a7c6c84d93953a364a77bca991b353bd66cf8ef51dee2a5c7788aa69def3bdc55a4ef59dea2b0a6b0ca671ac136965328da49b47298c6d14ef994be36826cfd01f1b3e3be452e8f2d14d93be677c8a7aa03f291c80eca312037286c80cca05202f27cc80ac9dd1b0f27246c7cd4d136d365e4ae8eea9a9b35f46a68d971b1e25fc4ad8d869a9b35344d54d7d928a3bce48f89329aff22cc6bf4d39916235fa6d3cda71a723bcc60d4d399a72308a6d3cda71afa3bcc60c4d7d9a72308272bce5717c235f45eb4e579cae2faa77dcefb17be35f45ea4efb9cae2fa26bccd7917ba35f45e94d799cae2f9a6a2cd451d5a2dd26a2cd31170135ee6bd8ead16e535ee6988b7e9ac7358c7568b6e9ac734c45bd4d899b12358c7788aae9ac73bdc55e4d899dea2b2a6c8cd911b123bc45564d899dee2aea6c8cef51591364e6c98d911de22aaa6c8cef71571364e77a8ac69b37366c6c98ef11551364e77b8ab69b373bd45624d619ac2366c7968a749b373be45414da59b4a366c7968a729b373be45404da39b46366c7968a709b373be453f4da19b42366c7968a6e9b373be453e4d999b32366c6c589831b2536666a689ae9dd73bac6cc8d911b122602775cd4d135935fe6bf8eeb1ac635ec6a28d791df5404e22f87b0a0232d845af901116be09845b050119ae61eea76bc69d0f5e09ac34d87b89dab146c3dc851f0a42147476a85751a3a0ee42eb8ecf1dad3a2e329864f1d163712807c36906da3a943e0500d9a4a16b42bd8554a0171ed40728f0aa013097c3dd82690f7a182c3194ee389923b8a803cd2304ea02f405d4e4f8f860d647274dff8f7e0b146ff50059a4a066c13981949ccb39943dc4e27826e389a801c7370e8e1cc26a0c17d1a81400626b812512b2255c2208f31015a1eb27ffc7b51cbe20040af4ffd8f62142441d85069ff71f0c1a6880d068d385670a87b89ff30d2c3e14ff786861f0a7fac34d0f853fce15987c09fe314543d94fef8a221eca7f6c5050f613fae28187b09fd314243d84fe78a261eca7f2c50f0f653f8e697854e9fc3091c3dd4fdf9a4a15527eecd330ec53f6e36c87be9fb31bb43e04fd78de61f027eac6eb0f813f4e37887c09fa3174c3dc4d379a6e0e0a7e7c07d0f593f3669484189f9718d43dd4fc98c621eea7e3cd2503293f1631987ba9f87349c1ee4fc18b961eda7dfc5c90f6d376e6ed87b89f7b17743dc4fbb8bae1ee27dcc2990f7d3ede69180ba9f6b09243dd4fb3849e1eea7d8cd2b090d3ebe690804c9f5b01dc3d64fab81021eb27d4c0790f593e9e03d87ac9f4b01fc3d64fa383c21eda7d0cd1f00493e7e0ef87b69f3b19e43de4f9b9a5a07127ccc2a10f7d3e5e14b87be9f2b0a743df4f9385361efa7c8c2b50f813e3e15e87c09f1b0aec3e04f8b85721f027c4cd3306693e1e69380489f0b348c2274f8383d21eda7c0c1e70f6d3dfe0f187b69efb1b6c3df4f7b8dba1efa7bcc6df0f7d3dde2e187b69eeb171c3db4f7384121ee27b8c7690f853dbe28087b09edb1b543df4f6b812a1eba7b4c0930f5d3d9e1a287c29ecb057c3da4f6382c21ed26f0cde10f693d8621b87ae9ebf34841f34f5d88621eba7adc4390f5d3d6621987ae9eaf10d43d74f5585920b3c3e64eff9a4613cc09b844f08d21eca6a7c7bf0e863a9c7494d8b9b16353c4b0896312b2255c49887ad014e1ebc4a08947126a3bfc7a9c91b123a3d0620f87bc9a9f353c4a08f410f5a24c449a8eff123601a448e4f51967a39cc59f4f4f83a2074c68b4f4d93b213444ed4f4b81321eba7a4cd1f0b420f041d44d6b899235aa7a3cdbd19ba133468e4f458cce19ac3e74efb9df623126a7cd4f1295385e70b8bfc9e87385c5fd4f419a9e25326b1cd6311e13bae775890098af1edc0188c5703c53cfe3dd85670d0e) (ReplayFast.packedGroup 6 0x3f4a8e6c7bf0f6e158c7e08d031ed9472e68c84571b061ec468c8ea91dfd472665e8ca51a31471e3d791c58836107468c51378f7644dc3db51c39a0233d4321510f8f6644ec237910f1b05470668c8e7108da3792871d0e30f6546fe01c8cb6a37b1e1c3c78ff4a377340467a864aa3733f1c8d181b90f721d5c7e84cb7804e3e82656ccad196e3d628dbd0731f3946d66528ca31eb932ae7b08cab1eb943a667c90e89ef71efc3db8d1d1ef6158c6818fc09ee31f0c3c38f70a1cf1ecc1f990e6a3671edc2fe87351f8146c63dc87570786360c84f51af862a0bc2848c7b10a3a42428d6c7b10a3a116c76951ab8b021bd2744c7451d121efa8d4c19d2345469e3dc875707863f428d2cf3d19f63dda8d1c1b51f8d468639d87bea33f31e412b8d1aa33b33e47ea519b887e10f43e75131999a44c28ccc7b502d603946fc51978992118c6b651958f6e376468e85631f8144d689a8fc0a327085468d4faf80b63eba669cccd19a645fa88fc7b502f6447a669ccc919a63d628c8c4c91a39332e32091170c96332c68e518f899613028c6c3ff0c81462e5d69053220e2eec5de8e1917422e9a662c5571fbd33366668cc51eb146265d38bb6a30f28b42928a2ea30b1ec428f83ed22fd460e3d885330a363ff28c0c35d1a6d45fe3d88feb108a3fb26cac9311b2945f62208fa69aff00d47d44d399a7200d46bf517b960245e656b8aeca2ef276427189daa2eb2ecc38e8bb4a2e7276409089daa0ff346c83f802d215545c66578fd0a21344243dc516f8f72179c879516d88ca3f4c67484c4a2d71f046aa88191f1945a632a83f50c8d459e5ca8ba6a2cb15dc68e51639b3a369a89ccf0308de44e28b0c9d909be276a8afca031415339e3d98463098a339c71c515d8f66118c7f88ce70989456e6648d1ca2b3179c8784ccf945a149c5174e8f967a3a3c59f4cd799ae333c7e24cdf9fce337c79351579cce334474a51558ab63f7a8a9c179030e44128a8c133026a345a8a7c1791bf145363dc8fbb10b236ca8a5c3b91f7545263da816b01ba37e270ec73f1c39451e4ec84d713b545163e08ba31c3241345d58bbb220d450e5498e25152941de5af907716c145065498d71152944161609104a27f28b42958a2ea27b05bc0b487cc9ee321bc7b8513b88de1d447819139995a1312894c51b225144de2b08fc11a02399a89ac8331f7d44ce1e187aea2633ae47e250af8f661474857512f9bda3ea2896c95912ae02b40598d1aa2573aa476451298a421f3a893cb35168d3ebe0278faea24b2d1c5ab51239936325c6578ebca2432a4c8598a94a23f03bc6fb511d836e3f1a88dccb119523d6288ccce10989445e3dc85730c9634047de5115a1c237143234e0b82fa382a889c7b91bb23474888c5731f79438641f83f721c143ce87987b8a21f0ff4793510d9732442e5d58bbaa21316043a78fbc9aa7354c68d5107a0423ab470890231b3a38d46d34e839d061ed2882c2bf0f99440e6578cb91eb13a0e0b58e82a20304dc3d990d9107e42f287fc5790aba1ab47ef50fd8a3e347287dc51f1f9943e60c287cca1ef12242468d18a1eb282c51050f3a1da216487950f18f6e0ec487850f38f720eec3ab8db2a1e31cfc877cf3d10aa3dd2876c7b907761d5c7dd50eb87d63d7a874cd050c9139961e18e649c071ebc1ff864719ee380c7b050e78a3e3f9a6c2c7b71bb234742b18d84a1cb0fb431c50e38a3e0fdc7f350df8f5e1a6486f50e19b8a34742b9864aa1bf1ebc1ff83c31eb933967498ce51ef143763da8df70ffe3d9286dc3ad1ab943663d984630a3a3fc286bcceb19c23fc286ac7b70e76434e2b38cb59eee32d47e04e478f7636c46e283ed1c8d43466e28d1d0ac23f2a85ec137217a1eca867c2f71e2943363dd85670ef23a52865c3fb1ebd432618682f0a18f127c78550c5876e130465b8f56a1870fac7f550c18f6a05a40bb8de0a17f1ed40b481751ec942f62318e26a1771eec68e8dc507da3f2a85cc7b308de0ffc3c58f269d4f1df475387baa16f1eec1f6906ea16b17dc2f987cea11b42343d94f3f8f761de479f50b39ae206a43dd50b18f6e0bec0198fa2a15f119c7f850ad8f5a00b40598fa6a157041c3fb810ca15302dc05a87cca14f1d6478150a58932125468c50a38e9a133c26050a1998e3d5c65c9086a13f3f447dd8cf51d7942761d78d5ca1371ae43e182850d6e1f0284ccf7f102a3e0284bc7bb07d61de4837c7bb0ace41ba84acd1d1bb215d47de4f7b8f7e3de47bd856308b63472849cf7b19fe3a4a848c45b1fd5423e35386a91a313b7e76f87b6a11b0fcc28f908b9c7221347f350898ab64032842c6a72109421e37d86fd1a3942162af900c9cc7398c3e15083833a3f1a840c2830502345a83fc11d023e346a83ec7b7034e41ee1818fa2a0f30d641a74e7f9cfe1f02753cea706be1efa83bc2650d0e1eea83ac5791fbd41ce839868304c21eea839c6850f6d35c66b885690f6d41c658d8b20a0df1eec33f8e94a0db1eb47d587e91f4d41ae0298fcea0d32e4c5d4506797262e926b1cb8716c6358a832cb4116a5418e58f8b32a0c32c7c597505f95fa2c4282ecef515d1416e5698ae89def2b4c5774ef99df23bda82cca331491415e5198a4e9a77405450e5017940e287280fca071445361e6c389f49a9b35344e84d9f9372))) (q (q (ReplayFast.packedGroup 6 0x4afe22b8f84a57b323c306857d253944663df845b1d263f6c38f8ce9223146c63dc91a70af246c295dc4cd09854ae62bb913b1a394ad63c592b50f814ade8e08d189edf09e413d8d169d6b1ec475a8f6ea50f4a1c3df52b58f1e1e1c7fd82710f854ace1f59270a383324464684e923814ac603880731a2d3d067a087aca55f3bd491952ad9d221f02955d29b1d8e1f32954cd8f246a39b48b989c69c930bec9028c54a54b4a9479987ba9e971ebc7a587e71c9134c65a1922fa45e2d5469852a78e262ed28c8c4cd23214a9659e8257167d4a8e6248c47225a1eb2892cb35224a48c2950ce191c961f0294fcae503fa2b8a763caf91d8e2bea94ecea90abe3f7a94dcafb15f2085c11092998f723ca43db4d6395f2207c57d4ec79d8e08643dc5065a0ca358a73bc5a91ced4a5e3dc8697252b0f0c7dd51118f721a34888529386fa1ed43cf87bca5231ebc34b8f5ca51f04343f2810aa51b3f9c4248fee9d4f3a9c3d8528b8f820b14064916a9b2f1eb44988f41123a365a6b7c74f1add4a2607080e31a2d3e967d287aca50f117439e8e929d6b214c75a5285a20a02ac0588ea0a5071ecc50b8f352503288451b527f8f5a24c46cb510d9c4a443293ecee9240549ee34b87aea4f3132423184c4a4ef1ec428e917ea4eb1ecc6558cdf1c05383e70787b2a4e7186430d8d18a4e3186c1fe8f5ea4df089c936c199038e468a935c7ad00ce0234836526981ea30dc0e78029199d3d5605180a51eaa36da795ca3d1e56285c51052679ec61fbc6fb5265a10e3f4a714ce290f5d333e68b8e9f1f41461e8c38ccf1a39397616987cc9e9312347a44ed197662ed47688e5c9f5b28b49118a2e9c0b05ac083518ba316381262ac7b71e4a204c7bf4c5198a231547d65263824e04ac3e6524f858e0b7c3e08d1b0e16493a62bc25b0f9931d663a8c571a3549867128b989f6b42cc7da525fa3aa421c3e080cd22d549763e083151fe5496e16a86ff0f81496621184211a31495e3dd81a51f69404e3df90131ed935c63468640a16742cc6b887b69f6b1eec7d987e91f6937b66f687aca4ab0bec9285253a3aa349c68d525180660412927cd271a3949362be8fdea49315f4924524b8f6e097c85852498afe3fca923cdf31cd13a963468ea4a48b15f42bf8f8ea48741cc33f8fe0a483168c7ef523f9e1a3fc28ebc0bf058a0a8a6bdc0c120261efa7a0c0691e821eba8a2cae30f722c045818f29159e416a680cfc1196a3402824c7b70ace1cec7e090d51a03340468e50cb8836432a8fdd1fb02721eca62dcfa918b63e9a8c7c539231d432617990c8a08f27644ed8125025a346a83bc7b7034e0bd47d14d87820a318c0834d9b9a8611bc6aa4d3987863d5a883c0a3014a1f3263ccc791a3538de3e183591c6d462e2c181bb0f71365e6ca8d97239e25026a7c7bf0aba353a79ccd2b1a3943ee87d8d1ca41b483479c918aa41b1efc79c8bad20a648348835143a286271c3d68d391262366c73691e11b0d404679c901120ee2bcc81a8e3d207e411c824914517322e2c6bd8b57168e2cd45928b15160e3ba48eb523d9e72451291dcf39220d3bd680890469ac741dc8088d629af33ce46bc4d31a02234c2813d143204d3be68a08ef8a243450c8a091211dea2bba6c9d1411b25406e8a191212036293a6c8d1411b2140ce8a090329aa3450c6a84d99a28636626a6d12122863532814d14320513bc68a1914122423bc282ed1212286450482e4d3ba286448469d5019a286448480c4f2da242450c8a08f2d162148e689091431b3540768a19121203948de89091432036292291ad1432242361a6c7d1432242363a6cbd1432242365a6cad1432242365280ad143224240545114d8d9b0236326c5cd811b15408679c90209caf3ce472b50259e72409277dcf391df53ab679c8eaca09741dc8255233a0ee4122918d0111af535168088b5d1a8948be83b8b889c4b41dc5c54d719ae238943dd522d819a3eda627c105189e042a915c0eb01da345a914c0f301ea345a913cf2b1402282a912c7330e721f3a911c52d0a563472910c5b10f71487e0b580e502093e967d287e11f9d45562bd9154a43b3f2442a8fc4a4372be47728afaa4331ee41e187591fa1485e3a887c09bdb37b43d8521587ee1912909c7b501c23c2a908c7b501de483e0bd8f62a41b2eec5de8e9117462e9a905cbb323aa2ed2904c7b502fa019c7b25207a0e63e72902c20d041e1f326aec3b307563572901cae50f722c1458392019e6e2bb45668ad6a3ff2c045818f37159a416a8fecfe510a63c9a8fdc4ef0f6147e62cf8730a3ef1bfc16b87c0a3eb107c8364efd8abe3a4a6c0d1431b023bf48b989c69dfb354477e50779706426c5c2514392f6450c4bd80c112f9450e3df901312f93ce679c87b90eae2f6a890cd390f5945068a087bb2242450c3db50118f5a404483b87b6a1a343443dd51f388360fe47af51f18f6a019c0c19148a3df019c07191bea3db1edc1d78f1319f63cf28f5c0e523d30c4c17851e78f721a5c8d851e5883a0ef484e51e38f5a01b40b580271f5147867a689b4a3bf0c4c7f951dd8f2e1ef28edc0e3196d476611b822f1f5133ce67a8d010c9133f667e8cf30c91475e5728aeca3ab1c7438d8d1c9d071ed40338e82a3a734646c191d1883a0ef46ae51cf92b2029c4ab519da33a) (ReplayFast.packedGroup 6 0x2e9c5a1937ca76f49845d553b58b5a16cc68c53b39b92399a71fc73f1c7d4ec63df86fb1ef1355e3df81a71aad4ebe2479388a75b416477c53a98f7e069c9d453ab8f6a05f495890dca7530d647cc53a7945a054451753a582a628045178a0b25013e963d6805304be3e929d1c17d01ca05ac033837b02c94e864ac8957089611243e7539fa7361ebc4a191cf1b1d4e5e2d893969fbf34649398fdea73b49fc9cdc91b1e822472984ca0d14424d5a8fdd1fb26121ed29ccc3c30d32177a9cbc6970bbd4e569758af0a7270d6413b8e3710163fd2920c61924814e462d285ab1a314e3e3df873b1ef14e364128eaa9d6f1eec75b88671f914e2e3dd867f1ccd47962d491e4a713218c39853878ea21a9439853858f723b9470a53839c5621747e94f018f5e0edc7808dbd1a320fec65650b98f66150c85c53818f5a02849b24eb395f23acc57d4ee9960a3ba457c8afb26b22b5c2f78fad26ff368c51b8a4c9e732be479c8afaa6fb48bc5ca537b8f7e09c478b537988de1bd2981c0bd1f7131767f08c5d1f65369606690069b4740a46d14d61a05240bc5138d61147640cc52890391b4a38f4975903f15e24abc582904d162a4c0c91d4ef9a0523be29bbd0291b4940c68149030a6eb40a46b04ef1a0523bc282ed02920b93cb68148f2ca6e71efc1ac82711f313a2674483090f6d4dc617a82f0a6df2e843e09141175648348298b9524762e447488bbaa6db1ee434b909ea6d700b40968e049a6f0d5c69b53698f6a0dec90853678f66150c23783f323f94d963d6802d20d939e62d48e78a21b1ee46ed83bb212940ee56b8af324fa40d458a903b164a40fc59a92af168e4134968910d247549f6579927c9923325464883c325f14afe35792bea2bf28ec7958f3522bd48fe6fc8e53247d4d8e3db8dd91dbe0ec48775361a4b647dc68d52bb87764aea911d2230f614d7e3c583fd260d447e23284d3098948463da92110fde447a673c7b319ce20fc8ae52c18b664b029aec9d909ca276a9adc5730ca2398289fd13f0f614d6657c85f915f54d5e51c8a01202d4d565c78b94a4a747dc92950dfa1be150c3d753538b660f047e853518f823f544358fd8a69f1ef433f859d1d194d365d082a917454d2e3489348a327150c2378518a67b4cf499d531997662ed438693189a7f2be457d8d3f23254d263de91c51a3216a47ce53479af63ee29a2cc9b193e43429a1c7bd0cfe4cca9a0c3bb099a130299fd0730cfe42c299ec4cb099e3732929d25b24a531866308f8ea677371497883f71bbd4ce603387aea66f31947cc533582d640aa781c3bd1e05477e8ef87c0a6671ef43468e4ca6633d048634d4986061efa7b9c7b91ee61f9c6a4532f9e1a3d92996caf91d322bea995c4590a3a13247d85329a24643ca993c26718ad4c962368f84a6471e5c3de4de99bd21f02990c7970f7937a61908de8a63f1e5c3e1531d8a423fba814ca5b238e2962825d04b20524c6c4e75029a052279a98dc9d913b6201c4e353199766493c5da53179eda21ac74953158882111c68e53138bd208543dc531187fe32aa987c1b11f8d37a63e083691bd1436e2d490daa61b03a48df530b8f5a097c0198f22a61313c43d853078c822194321530593c63d3497f5303964a2eec59a8bab26032d1c9689260a5ff26d46cf89e313ca45cc4e38da0a5fb2e843738ba29ca71ed47298df89f8b1eec6b98fc49c17382c3da52fb8ab635647ef52f99b0612f297bc3c31e054bd6786817b1fcd384e32d8e129cf70f1473d87aea5e71f0423787511fa94bc66e28d1d0aee192a781c5431e0540ae3da8e5f0fe23d8a817d02f205628b45178a251432203c50b52ef9ede0d647fd4d89826e48226c9d2930f8534467498d111ef93d4e3d789411ea63652712caf915f63cdc30387b69deb3bd47124d459a8a3892919cd452465368e6d18d929aa335444f3504ba05227a2712ce25209545067128b9a9b2336448a08d8915c14bb66c88adca5d7364456d523196b248c2974d2c50ea21f02973c78f06de1eca962c3230eba1ee28e3c1730f59496692c87b500de37e40c191c6a12b42543dc52c79d524b1a61fcc3f25894a76649929ca2db45b43e05101a3f64402865c60b07d6432a95ecc93257935be6b787c0a3cb12348f24c4d81223134044906ca37f01948df51558b3645528d4c273235146860cc87b7033e06748d08fc0a1ff169487f50c78936431a844c615211138b635887c30d4a1adc71687be9e273c4c3db4c3d986e30f2969c1d125a5470664a91c0a4df0a049374e5d8c36432a79cc5ef1d6617e479c4f49875e3d2275fcbb3176a3afc72e524f85c2493a933d2670f69487690e87baa3b701b48ed52e589d60fa41f88f5ea1df43bc3db5099a1321eda842c615210935d66f68d749b3f409c6cf52e39e1a14f46f0506ba0d61eb2959c4eb25654b86786817d23fb47f43d952df8b7616e468c52dd9ede1e5c3e14f6b8f5e39a43f88f6aa397472c3d852db827e3dc43d84c7f98fe1f3274ece9d1f8d4b662b387790c714b5e2b387b6a5ab3e747468df900de1eb2969c27f23454b465ab9230a59f0f0c25e52cda1361ac47b352cb8ea233727d0c03b1f414b261838d36a58f34646c1846909d24afa962d08123454b0e3df82fd057e3e627b8cf710f854b061e0909e9ee3183c3b684ed1ee1)) (q (ReplayFast.packedGroup 6 0x3fb418a89c7139e4c149f48a11205e0c4c571831112620bac17387b5148a4dd481987bd1dae4f6c858933f249600cc0b5825b04ce2c6c6c38e2f0f5e250c8e78067229e40ac6c487b1140250348cc8ebf0f66285c50590171e1a3cd49e1928320ae41645288da31df24ddc9768af1206a38f458d8b4f0f7216c4346932122024e149ad8bed1dca16048798ba31b8a347463d83ed1d2e2e42717c7b90b620bac17392e907864a5ca0a8ee50e5e38bc66e5423a0ca2e5a888c5ef22214f6e7f68315091e3b5c18987b90f7a16c43da87ad05c60ba478f87b705ca0bac17392e90d1a4f6c0338e0b0f66508c87053dba5d20b9c1758313062a1ee42d8848f0d1a1ec43d783c3252e469c8c782210af24f6c7a091c508a61ed418987b906220c2c17582e70e561e4c3ca90b51a6a44f477f8e5ea7b71ee43d783c30f6a437c3d9813727b543863da80671c1643843da806723f63c2a870d0e11e1a4662870c7b106261ee43d9935b21fa1ed403387b7062a0c448cb91151a3a371487092e71a520fb48c28e611c72352c75387792316366c8e387bf1dde34f46f082c1005e099c0bc8f24a7b7499c78693da9daf4c843e151558d664552887c5670e7650d28b8c4591ff93fb67f6879b0f7945fea199060a86336dc7a550db876a436aa1cc7770eea1f3aa0ec3b7085610b4a0e51f18f7e159c39d87791d25484679b8acca86f20ec7234fed9fda1f043d682e7286e0c6c90891f10f721ecc95487aea82b3d04a0a5437a86e1f0423782e90f5a1ef499f87b502d63fb417282e305d60b9c974878b287250c48fd90b90f621ebc0338de1247e3c34970851d0a3e37cc1fe917f22e21efc8f78f071a4a443c97c90fd267639ec696941f1dae3e54a1d8e68a8630bac1738e5f205650c2a1dc0bf1b6d50e63da816b05d60b9c09b8e53274650c67a087af0d2250c2a1bc2e90f5a1ef499f87b502d63fb417582e70f6604dc72993a31e821ebc3489430a86b116c3705433a0b6417aa18c72d1f3950be2ad924ca2ff1ecc3e08e0f07fa1e2c23786a526a250b42be8d82a4231ed409b9210a2e31ee42d8878b0d1a1604884917125e150b63d9942d0f81335e3d883ed19ae45faa16ce0f07ee50ae3e0878b25724bcaa14c4e909d63462a13cc971b8a0fd472254258caa48727f6c7c30f2e1ef2751cea31fd94efe51693bf145d508e24787b925762124a08542190921302a0fc7c10aee507a6fbd1fb1bed31ee5968f3318f533162b88cc49f0b11a47c24f479ad634741db8f46a83f1c2c7ec541d9b8a377aa0dc5290f9d485632a9214a8331f04232870d2705505e7869266a81b271ca0654158f7a16c434b8f9ca827405c82c517b95ca1ee43db8acf1e6e45eaa08d12321d943ee9ad90e11b8a43eaa00d4010f814afe24b8469257d4d1e2c09346a81b48e4a06540fa58e0f0497c515b8c16445283ac55f0d5a41d2776c55f20e931ee81f8c7b255e41328aed15d1dda46748ad8f26a81b39b48f093bca3ff2b943dc8ad915da47fa63dcae315b249f457693e7228a2c9463d540ba2ae37629d8c7bf0aca4ec2a04c55f1d29501e1db8d1ca80b135c26f8d1c98f72cd49f68b47164231eaa01ca2d146d50063c58d6ea7ff34a468e53fd8f6a059c0ba8f62a0bb417482f4eb187863ac29fdd3470f8144366ec910c9b671ee46d988371f794fe67538db5054e3e629fbc6890c7e44a47f753f58bde34729f9c7bd0c161a347ce514f8f6a059c8a752a98b024aa29f8c7c306a20d847fa52a98d324d561ff878b260d31fe1e091ca98f72cc49688b4324c248bc5d58b9517762e9c8128bb71c223bec8b19023a04638d2792cfa31e4a31ec63f523d8f860d441b18ff8a0770d441aa87cca78f3a9c3bc8fb8a4ff1a447ce539ba73649fa9e2d3c5278e40ea9b7d3c726dd48369e39141241a48f49aa53bda77a4e6c9544d61a78a4f1c6b053efa78e4832808d3c5278e40428a1d39b277a450a890d3c7247948ee9e3923aa0bf4f1482f5029a77a4e6c8149120a0374e6c9de901aa07b4f1481e4e3da78a38f26a6d39b1a9941769cd93bd20b934ee9cd93bd1a7540669cd93bd203148e69cd9238a03b4e6c9de901ca46f4e6c9de9236a46b4e6c9de92349b1f4e6c6c74d95a7363652736d3bd1cd940569de939b202936369de8d8c9b034ef46c089fd142938469e38e109c6b4f1c71a53eda78a2c4a9f5d3bd13f54fa69de89f8a7cf4f1458a4fed8f721a641df8fd09a97352c7f653e59f320a9c7fa53e38f863fd44058f66a7c31f0423286fd270543f628e90fca02700ac82a4fb7817a3eda9a3c78b25e53fb67f68ffd1d4e4d1a796c699234d3bc69de93c527363bc482f93c91e5947569b08d2923a934be69787cc9fb735ec7ed886d20254f7e51c8a03202d494639d87b71d121cf492853dd87864f6e663909ea7b30f0c3ab84c0a7af415c6d153d380664f4a9eac81b1f3d4f4e05e93d1860604129e7c7af0d2e34e284cc7b7038e4262633cc6718ca04329e6c56727154f2e3db83031f3d4f265718d6315c94f1e9e387c117fe1e3460053c797fe4b9c60053c5961a1ef430e8b0e9b174ef44fd8d8aa787289c79553c19a864b9c373916aa77f148c0a987b29ab71edc6ad8cb910c23efa9dec9ef23f627c2913c7b314322894913538d8f864e347fb53bb98a6346a9dccb3126fb) (ReplayFast.packedGroup 6 0x431c7ea4d498f864ba43d794b7a96e1ed409b87c10f7a19fc2d38691285e52b4a5c92931e824cc423590dd1a924e0aa63d391285e3462a58c497272250bc6c1517b9ede4f8aa61c7bd0f6e1eb401987b502d61f04a6186a50f7e0c0c35986b50f8629145a7917b29624a4c3e154b19b121ebca5894b89e8739b480f517b8f6e00cc56789b51b32412c6c593eb0f861f045008a0f205e4dd481986a50f7e0c0c3d88b9117da2cb479992e917861ecc50b94a71e6a28944a18a3b1b2a294497f937727d24bac5059283149a368c56b927d15e64f9c81a903d207e4abc9d88dd51d7645ec12f929327da2c6c5938b21166a2cc45a38f42a7631ee42c0868d26a64d7c7384ed1a02e3b947364f538d1a4d4aa61c7bd0f861ed43e094c308de1ecc3d6816b1ea64a4c6c44f53969e1f0c3da87c1298611bc3d98137143211ac3db87ad00662b3c5f68b2d138e29145d08f33136a366482593eb1b164ba45e187af12823d4c97f8da112624fa4a2d8a11244e4c24817903114a2293481993771b464bac94988630f2a1e4ca5494811da21f043da846f0f6604dc7a093b10f613b4685f90c721ba4e246438e891d7635cc12f825b29722c6c95e87bf17223b449e254c38f7a1ec4a6187b50f5a05ac56787b717da1f0c5968a450f823ccc4da8d9920964fac6c58bc3169e531c8e78d890f66285ca5394011e6a250c3dc8ae5205a365479b937525fe40cc9f49039142228948af8a5126ee4bac5788b0527ce40f481f914327be29346d1917b27da2c9c59a8b4725a235149b7922f16862cc4591941328c9531ea6192e90f824e0c3d687c30f6a1ebca53813710c61e543c993b11e82431c6a490dca98b4a2478454139df22804a094d499e1a12f42628ce928394ec63e087af29521a443db8033240e4ec475d92bd1a914ec63e087af29521a443db80330f6a05ac97494ad240e19ec75d8e8906064e249d883fb1b05530e94987c2a84f3274a134fd59faa1f0478692e1227645b41fb863f25e153063da817d026e4372a5fca01246d52f63cb87bca9773c3497083fd28f952e63de8691238a52b2a5bc7c1294e1ec2a5ac7b90b6252a2a59c5b9257952c68398ebb1f465114a5453b18f7e1a4471487c10ef21a949f093892762127c7b18f0d1eba32ac2598d1d270610f471954ada95a1ef2a57c7c10f1615f435992f2a95b218c7ce54ab87f638a2a54c7b90b023cb2a53c7b30f160ffc2a194a588de47f2a51d47f06a2441aa50c10b0fc20422a4fd2ff27d1527677b944aa9372c0c9f65499a4c24482a45d1052915525e50087b120be3bc457c8afb26b217bc7d65495814a52529e9c16b01c24f4aa4ac7bf04e240ec6f55493a8f228daa48c49f2711523e4a18d94a2c7016477983249caf48bc5dd8b951d5a2e9c72b8bb71c22458aa46c7b90d2e469a648c5431921522e81d947e9fcf43f47f354898f6a0a0414192891f854e967368d2d274a411aa43cbb3176a482c8ea9381216d516e736945b13b552164ec89db228e049490d4ce392b2255c671912ca90716ec2dc92c6a9031edc0198267060e3aeaa3fc7bf1f321fdc7c9501380e6404aa3ecd19194e4be2a3dcd2b1a7d51e679a8a18a8ef1cec3529388a8b726d4a2d4f979f2e3be2a3ac73b270d51ce6969314a8e342ac0868d7b1d2551be3da92671bc201b478353cf8f6a05ac90487af0d2e218c3db80330f7e1a947b18f0b1e1a05ec7a09207279d518e50c8a3726ae518c7d6546d945a28bc7d6815302a23cbaa35d141175551a62f7821d28cf3be47728f979af2416271ac6a51c6a4e227cacf95104a3e5aa32cacf0f6e1ee45728f372865486690c87b8a7eb2be457d935927e948666c1857b2431518e8b08e6ca28b349478453d182d64f427e1c7b51d3e3c2a656ccad1f85358e9f68d6322895186576944a992311a464853d180664f42a2fc11b138d51760579284a8b739b49de900113b151665a38b2125a22cc46a28d312419515e5289376a26319cc898536197664d845da545593c64fa275dcebb1f45514e0708da4a8a33cc44ed544fa58e51361f591f2a8972c049f6544980663812671cd2b26294c8e99187c29d7707b47cf50a19ad2421a6eac1f103f63c7aa20ca37288131ee9758da327894f3e2d887af0d2e4ba41e193cf198e31ec0fd8dd5252e4db42ba90a119721c8475d4c7b878616c434b92e91f063e8c0f88c7b1d124a5c84385ef1d773aec6718d1ca88f00d40198f76a88b16f43de4c578f6e481462b544396422cc262bcc571f0547ce27591f2a8832bb45268da315ad50fe58d93c49e874b445a18f42a87b119c37e845b0a3a3ec2885cb47255e4b44885543b9cda283271ac6cf0d9a3a527a1d22f26dd35e673690169c4b2be457d8e250c061f3a8b1d1631af23d0c71a4d3da0b63ce482f4eef95b22bb2761cd831d8534d680b93aca16b48bc56b8b4315da438659890f396024fb45904ee593b2276c8238d2928094f7e50693dea2bb45743e053df942e4a0c51093dea70b2e9c5908b9520af2cc46984e2f949a368a925ce6d141a2882858ce8927113e0e3db8f830fca3e02885d04d24c2442c91d53db8d4a3b2276bd09b1d921efa982cbb323aa2ed263dc7b90bf243b29cdd39b0f361ef2888d1110f71407680e8ef918f54e6e3d682e305d23c7c56787b72736409c8258d8b27d6)))) (q (q (q (ReplayFast.packedGroup 6 0x4ba43da8d8b06420a0c94982811f86127c9c483091d7635cca56841d04e21efc39c87331d3e05ac7b28f0d291236bc690944f29061e543df87790abe4a7488c8e670ade3a2c85d4c7b959e29144da8d992096360419089c7139e4e746d093e9142240bc6ce87b517da09c45c782a517660ab43db8dc11282516c5968c7a9d173a2c6cbc3b7098137063d9817d202637048404ef99df21ef282acd1d1b8a3f3277ccd8b05620abc190830f063e4ba43db8ef920aa1e5c3c9886325261e546cb87ad1baa00cc5728ebb04be35cc12d947d0f6e0c846cb80331d76096c6b987b502d60abc77c82b1061e0c7c97481371b123fe43d78691240e106c7a0841d217e4374738903b1e1a4e243df8733257a52e4761846b283a10ac26284d3279d51f63d88b1b169e1edc01987b502d6365c5f689b51b32271c4e78f3317863cdc5678a45209636043d98a17294e3cd481687af1286367403390131b2a40e46d08e3d27d22844512915f28ae4bac5788b0527d64104a3e813f027a3c1c6f78a0123462cb478f8a0b06722cd41059283168e38bc9688ad71dea2bb4a258b2116622d0c917914127de2e545c78e3523ae36e2a3ec46f0f161ed47fc90dd1e1a05e4970913b20760fdc1fe87bf210e1a9495f92bd0dea51f431f94aca79f3c747224d9786063a249c387bea0ab362c1578ef9056226d46cc8321138e273c7998bc30f6e3cdc5678a450f6a412c6c0849f0f5a12740b580330f2e218c9498bed20aa04dc6e78d891ca63fe411a8b4f0f5e25046cb8f4116361a446d0920712624fa4a2d8ebb14222834181902f144e3cac3df8b8f279e3674a2b92bd15ca4bac81c8af11c7a2c149f59041255e1ec457287b71e6e2b3ca278a19261238bc56b8aed28962c8459b8b4725a249849f78b95245e2d0c5968b30a0ab4a4c3d887b308de1e2c01987b502d6127ca5387af00ce41548a28c7ca5f7168c64a92fa987330ec61c9268a06340c46c85375a6ea3642819d031206536769ba90329c2338446ce53e7a7ce40f2a0dd3e7164d4fae9f38b249aa335449f5504ba0964faa9bbca5326ed4fa64f293e8a5834b043dc53e3a7c61f0a66bccd70f75356e33f87bca5df4bbc3e151d3a5be474a776c60d1dd94e8e09b93a29e5b3cb43dc5393a7261f0a9a9d3530f7136266c487b4a53b323c94e4c3f987630faa22d44503a9513630b944ca57f13a495f4fdb9fb61efa9c1d3830f8132c66588d5a9aef35ec6bb4e35971e38d45c853259ce24c9277cc7970f85404e0719012a64b34649638f9509d235ec99254bfa97e3be2a0ed41d1bcd531e73894c6a68b3dbc9f14f959f2a1efaa00c7b309ee0ff429d8e0e98f72864913930914a229349bb8c7aa3ff0edc7ab547392b2255ca39912ca8571f043c5942a9c972cb48924fc7835e3f1a9f6c79b0f79362e6c5879b0f7943ae1fe90eaa6471e6c3de500f9b8a403a765c7c127063f5c3c68ecaa46f48dc77c536f8e062ed2a1fcb2d287d52963d9878b0a7652929a3d3470f81524ea499308a9872d0c6d1cb2d1661406e80d8da29b17362ca6187ad26de4c8c3da817b02d603747418e2d1bc14c8e3e187970f794dbe9b793229c5b1ebc7a08c84a6df1f043da87ad02d6530c6c580dd1d061ebc9b78e2ca0a71efc39d85671d254dbe3d983ff0f161ef420e8f41083639c49719293298e3ffc23691fb1e4d38b63d68d8b1d061ebca618c858f7a19fc82cc69129594f8e1ac8dab27c552ee753947e9fdf1ecc23684e91fdd4bfe7b78f66a2172c8c8208b372215352634691089d471ee42c08ea2a9871ef4a6187ad0f6a362c6a4817b01ba04dc9499266a9871e5c3e14d498f7a1e5c3e187b30f7a1edc3da8d8b01ba1f04974811b022a1eb40b580331d06378485581070f5e3d043df8e890d22150c1ff86a5271212d47ae542ba2da50aa6c5cd8b0f2e1ef26c5c7b1148a26d46cc904b1b164fac3e08d490d6a1acca6187bd0cfe52e44a18d9525fe4fa4508902f26ea1eb43d791cf0b4e2d3c3da816b0d4a2e445f687c3165a2e8479992e9178652ec94987c2a97736243d98a170f1611bc79a8a25147629449bb8d91297604f45008a0b250629346d192ed2286405c82c8ef915b249f457993e7206a40f481f92af190a38b458d8b25166a2d1c968936f24c248bc5d58b4320a62cc491d8b2117764fb45da8e4b23fe1b943468ef2a9771f043da816b0d6a1acc3de867f29721ebc6c487b308de1e2c0339213218e3c2c86e80e31e1a52ec979913b295a50046509436a8031f043d9846f0f1647f426283f70c7e500468e4ef38bce0eec2ef4e2d8f821a943df909b25d238b2642c7b502d636243d9878b1a3e30ec0718e71190a51ba63ec7b5093e320e6c18de1190b0ff49704e2d86b236ac716947f190a320c1b88c7d06e63bcc1935437a86e4d12757ca2d145e3abca0d4e4b976a392c3729214a5e71a943df83591b564b32a00cce91fb135263d887c10f6a1eb40b587c3298635249498d890f6611bca0087b925d24e0c3c592f30f7a1e4c3ca94b700ce504c8fd813f296251dc9c48fd50f7e1cd46f080e325124b749fb942d0a6e3c743238df307ee3d2c04f8f69223a0ce4a3f9419249d50b68fd910128593da60fa81f91ed14fde9fb87b2a96311bc3c587b5093e52c46fc92b319824b82a09c7c108de1e2c3da806721ba) (ReplayFast.packedGroup 6 0x1e5c5f68863169e2b3c7998bc31b32412c6c08dcf0f5e1a3443190750f361ed40b587b700664ba41ff94b701ba3d8c7868111251e38146bd8e891ffe42ac3d88f41282a1de4a26929119560efc68c8ea909d251c4849862924d1373e3d98a1906d2373c7fc88211636483c4e38f2d295236842b993e928b628449139309205e515c8198e2f25d62b5c578927d15da40d49f393eb20821ec45009017228a2c8459b8b4725a23514906922f16862cb459852c18f7a1ee43468779258e4b0464e8c9f07da147c32a83f720aa40240538fa6a41f1ed406e920ea96f52dc3d74f2b8f7a1ee4346886320ea2b8c4da939d1b3e1e6c3da816b0f6e00cc5228797169e2b3c79992e9178636648258d811d06473c0338d89138e1ecc50b8da127d228448178a251b3a457ca2b92eb15e240d479587b114021de479a8a0b250628847178ee915ae4f9c5768e8b0f721a3497c83c307fe51342a191b1240e45f421d4e8b92863a2c15886a508de1e2c2c091ab1b8231f49a98fd10dfa4e1c8e583bb1b8a1b149598cbd1d6d3a2e4988a01138e2fb45679143202e4eb482d949b28363a2c8208b4725a23514906922f1686521459194969e571ef43cd87b502d6362450b87b31d06019c8e787b90d1a218c83a8ae30f6e00cc5228797169e2b3c79992e917863d948638f0d28222cb49ad8f2b1286450c9ef8e2f15ae49f49f3903f18f62c6c9f58b35168e4b446a294430d4a11bc3c591ab0dfa4ceaa21caed17da2b3c90687b1140248bc80b8b43228a510aa4bcb2d1661521656787b7136a417ca42949698f7476498582451ecd3cae04692f9240e3e9a62bc7bd0f361ed43d6816b10c61edc6c587b10ef2315c3d786911e560a041418c7b1e0e3a7c09b8d1f01c6072c8ed87b3289e4b8c73d81ef07fe157c94e8f5d22023e0c7ac856f0ce6097c98a8f191d293cae56787bd0f3629144da8d99209636046c58321138e273c9ce8da127d228448178d9d0f6e3cdc62b87af128224c4a2d8a0d144e3caca2b92eb206e1a4477c87ad0f6a218c5a78f3325d22f0c9499413159e1ef43cd8a45136a36648258d811b160c844e389cf273a36849f48a11205e36743db8f3718ae1ebc4a0893128b628345138f2b28ae4bac81b87b11df21ed43cb8863169e3ccc5e19293257e3cd46b28ae515e22c149f38c89026e280450b93df202e38bc9d68ad71dee5194a25941b20824852644cacf0f7a1e6c52289b51b32412c6c08d8b0642271c4e7939d1b424fa4508902f1b3a1edc79b8c570f5e2504498945b141a289c795945725d640dc43187b1257e35945728af1160a4f9c2a1944d07fe3cd434887791df21ed43d6816b00661e5c5a78f3317864a4c500901f146e38bc56b8aed2896506c8208c8900d63d0403692071eba485475d83bd28ca3a24a278ea9275a34942af90171a2e4a24a388a17020248b2a09c7b3143204dc9848e2f15ae504c6ea81fb03e241d47448f831ae6481ca5c93310d5e4e22a09c79b0f6a04dc3cb8dcf06d23fe44108b1b0f6e2b9479b879717da2cb4a2c4c899e6e1e6c3da816b00661e5c5f68e5f2426038c9d58b2d163651626b2c7af20ea471486f4c57959e1ef43cd8a45136a36648258d811b160c844e389cf273a36849f48a11205e36743d88ef917461edc79b831f0f5a52043da816b0f2e2fb45a78f3317864a4c0338d892026315c3d98a17027e04f478392bf1e6a28945008def1a4a49bc51d8a0b165a2c6ca2b928325d638bc81b8ad728b22b946ea81f1040207fc1818f83171e35cc12d93c529723afc05181791ac9315e56787bd0f36291494987ad0f6a05ac6c48a17136a36648258d810f621ecc79a902d1b3a1edc79b8d8b0f2e28045078a251476515c97590372026019c19089c7139e3be45d1830f063e52040198bed169e3ccc5e18f65242605e459693ab273a2c6c6d093e914164a0c7178ad728b22b946ea81fb0606315c5c78c891d7e4f12a2ccaf1160a4f9c81f9458a96f41d486f8c91238948565f68b23166e2d1c9688d45241a48bc5a18b2d166140f680993aa9b231ebc98a90fd07723d62934d0fd1fd542a64ac90a912ad442ea0d910aa28b512ca4d935920b63eb49d6545995da4faca258b3528b138d63d88a011e6a34d29a7d34f0f793bd65c790669e3f2b3495e4f3f9f563e9c8368ded1e7d4d3e346934ea3471f043c5858126a1522ea4587bea79f2cdc5a3541d93b204a44ed52bd9dee512ca4d8f2928fb2b9482d5495813e028c0509494a71719fc9c5935790763f2a9d2c6550c91518e50c87b328c64e949ab4e8b965a2cd2a28d45113b14df69be8bb6a2334a246f052f98a8610bc20d91c508d24be2929cbb324a62ed29d5d26f1b5e345aa02c9d9280a276a6e0c7ad04be47647d482451ff531ee3de8797159e29144da8d99209636046c58321138e273c63d89431b2a36849f48a11205e36743db8f370f6a0ab43d78dc105022fb494982832756285c512915f28ae4bac81b92b1169e09c45c782a51766426c77c8ba31e664ba45e1911927120c243d680331baa3aec572825f15e22c6c5828e3d27d64104957904d24762eec5d5926125a22d1c5968b34a87f36aca1f5119a18e1eb263dd293169e362c14082831df22e8c7998bc30f6e1ed43d6893102d600cca448e9f1b5e2c6c63d87b10d221edc3d680332136)) (q (ReplayFast.packedGroup 6 0x442ca0094a51d19442e3d9948718ae1ec43d68f212526442c8d18d0ea2171ec479185672716315ca4387c10f5a3c84949910b294e1eba687c7b30f8211bc79087b9103a343ca5387ae9a1f1ed407287c1237e019c7848287044e44743c59350a2171ed40b580e50f661f042378067205646648fd8f0d0f16383c31e9350a90f3c8c62b94872215443688687b8a90f0c4c3dc80e5269e1ed2885cf2318ae0c4c3dc934f1e46315c18987b90b3a1ecc3d887790f5a19fc2b38f2125261ed488587b502d61ec43bc85672056019c8cc8f0d290d442e3d785430d2e3e747a0900b290f1ee42ce867f0d1a4404a4290e58caa4392a42c7b91bb2444c1dd914ca2bb20fc71c50a58776391aa00c5a928021f0273cc46f22721314a278d1ca11f2b943dc8ad9257a2bb45668f37289532ee65d84c2a803500484787c10b461ecca008e790a7611bc3c590a522b949ee7a0927aa96f115c749527ba4f63e72791d39b18ad471e80f9492a35b46b484891c71bda3c8a6fac7b9077617e48a654599b0e346aa52c7c10f6652943c5846f0c7e4d42866c55f2499457689c915c9b4f11bc8ce4e119c22369a8d1c7c108de468a7ecc4651fb1500e2bb9350a8d32b3c3db944b29362be457d946920b5315e62b879b0f79518ea3194029e7738e441f90d8a923256498a8956a89f134c26a87ce98af315c949944f0f661ed409b92e929221ed4a6080670f5952463d794910f5940f62a191009b830fb41fb8fcca16f0ac41578ff698f7209c7b354719a424a22a27c7b518ae159c39d92e91b164a4c3de88630cfe1eb40b587b1289e4a4c62b87bd10c61eb43d887790f6a05ac39d85670cfe511c9749471136a36648258d812526362c62b87bd0f2e218c3d68a01141e40bc3d887790f6a05ac39d85670cfe511c9ce8d9f0f2a1e4c52292e91d06473c0338d89138e285c6d08a2527d2457c5059457250640c471792ed18f604f479f80a5014642dc24f849d1bf23c348808dc11b5a18e46e2903d22dd37063da806702d637e47869101212e391c8e5916f1a4a404c78450b78f6a47ec3d892bf1e6a1de4500816b0e76159c3de867f288e2fb452292e9178651d49c4909b0d5a52e44a19143202e4eb456c8af3206a42dc12f8dc11b5a0d8419b863921224b246e28f3b22dd42de3bc87bd0cfe2d3c2b3873b1e662c6c84b90b72716433475486510ca644bc0ee8af928b21ef433f9343078232946c885cca8b32b94a2c4c7b9d061ed40b580670f621de439d85670f7a19fca238f65218e3c349c4909b18f63cfc84b90b72716433404580891d52194489781db03ba37d49a183c1194a3af42e654718f5e32141ff8691292251347a0841d027e04f479f8ea92712127c6fc947125c60444a5b92bf239644043dc8fdf1a4a37bc2b79485199d513e86a944f136a36648258d810f7a1e5c43187ad1402283c8178a45159a367439d85670cfe3f0486a8f770f623cd43da816b288e4e746cf87950f264ba474180671b12271c50b92bf1b4228949f48a3b1416515c94192eb1c5e2b5c579927d206a4f9ca4391fb1e7e0294051910b07d60fb46878729093e12746c18fdf1bf215bc78691011a39343e89792bf0f7a19fc39d92e92712426c3568d0f23b24724131823f26663fd43dc83611e75343e8fd87790cfe159c84b938b1c8e472c6738463194614dc68784c2a90f1ed40b58d89142e3a0c03391cf0f623cd43bc8a010e76159c3de867f288e2fb45a78a451e662f0ca4890c7128651d49c48ba32136521c8a19017165a4eb481f92bd28362cd45a392d11a8a4834826922f24762d0c5dd8b3117562c849308b1b171e47646e9544f8f5e3214a48944d1e8210748fd8ea922164e241f6849f25c64afca2791011fbe15bc68e510b8f621de431c90912215343e6878f1ca21719548245485a62a39ec7ac5459965a51626c8ce070a6e3af2a2fd01324de3c1aa37ce2f287d52463de873b190a3d0420e841b1e163aa4a484eed8d5a3bb2a44cd951b4138368c58e0c9e572bc483acb0527d5519e5969060a6b32b8c3dc8acf0f6e515c9758af1206a38f481f92af1c5e2b5c93e8aed27d62cd45a392d124c24fbc5ca922f16862cc4590944b29362be457d935920b617bc10e918728cd315e56787b725d2362c5e19293136a366482587bd169e1e5c3cd886317da1ed452287ad006605ac9ce8c571b3e1ee457190750d1a3cac84d8281055e09c415282831d3e2e8c5c78bb3291247ec09b813f1e0e1ec450087b3142e4a2468f87791e6a283c512946f14763c34a2f94571b424bac9f48af1141628849418ee91c5e2b5c5768d91159e29144da8d99209628045078a250f623cd451d945725d636048168d9d15e240d49f38f331d06473ca2789431262450c80b93ad20b6526ca42910a9b231ebca5b83ff289a044408c8d191c0a333c22b8e8903b2424c7d3912f212236447f554898f7a1e6c3da828305023a7c3dc868d10c641d40b587b7006652247e18fff1eca348424f8f0d1b9e3c343de87b90d1a504469090750f6e36243d992c10f61373e3d791e7078636bc1fa8ccd0caa4a443398e969e571ef462b87b90f361ed43d6886325d2362c9498f2b1b9e04dc3d994b7251e3d0486f528f823645226e7d2931b161eb462b8f2b0f5e24c44a087bd0f722b8c4da939d1b3e1e6c3da816b148a) (ReplayFast.packedGroup 6 0x43469f78b21211e4eb480b8e6d13b2276c8a3812d1c8e3a9c41d8deb1a5243429f7cbed17222cdc5a392d124c24fbc5ca94c3245d491e3d985810f16529c92386409d1b2c6c9cd93ed0f6a38b43d98c570f7e362c13887b11e6a285c4da8d99209628045078a251476271c4e7939d1b424fa4505928326ee291471792ed02d61ef433f934f1b0240b48188b4f1e662f0c5c892931d1a5094a5e929318ae1efc9cd8d8b04e21ec47468b1b27da1ed471687b31e6a285c4da8d99209628045078a251476271c4e7939d1b424fa4505928326ee291471792ed02d61ef433f934f061e0c7c6c0902d20622d3c7998bc3172207ec0fa81f903da2b9457c8af120722c1471e93eb20824abc99194951c861e5c65d54bd987e52f461f8a450f6a2d3c3de8a170f663ccc100868d2642476c5f68f07165a4d6c85b9011280a343aa5ecae515e240d49018e3d27d64104957932323de3c1c7b28f0d297a32ee58d87b51e662fb463e8e47220232ec725926098fb29143d98f35142e3ccc8b08e6d202e4eb48478b21166e2d1c9689261224244ec3c5846f093a125c63e8c93298d4c8e5a787b31e6a285c79987af12824774a538bed12624484a2d9261202e4b449d68b47211e2c8459b4e2d80ce38b29a7c7b318ae4e6c6c587b11e6a285c4da8d99209628045078a251476360481689c7139e4e746d093e914164a0c9bb9031169e3ccc5e18b9125264d3c3db803326462914889939b0f661ee462b8d8b0f624a4c4e389b5273a36845008d99139e4fa450592831e6a285c8258a0f144a28ec9bb8d81205a40c49a787b700664c8c3da8fff17222d3c7998acf25d62b8c57890351442291477493e71c5e2b5c576946928364104957816b2952442c8ec8b1aa21731c43da816b148a2d3c50b87b30f7e09c49748bc317222c8459b8b4725a249848858f0b1eca038c6439445165a075c9ac8d7d17da0c9419d92c2a9534e6c3d987bd0f724ba462b87bf1b1609c43d89293138e26d49ce8da1140236644e793e914164a0c79a8a172096283c5128a3b26ee36048169031269e1edc01993230f6a3ffc0b585b11d1a52a412f90791e2e3e7c89791fb1af637d48889268a9534a4c62b939b1b161ec43d989c7136a4e746d08a011b32273c9f48a0b25063cd450b904b141e289451d93771b0240b4818934f26462e445a78f33148a2f0c58d94a926422fb2a54ca170f662cb49ac51139f46097c9908b1b17da2cb49ac510b8f7e09c41a0910a99772fb485b9120a1db1ee487683bb19753b0669384df025d4d3e3de87b90d1a16c45718b4f0f7e1ec43d98f3325d22f0c5c8934f26863ca4a5e87b5148a3d0481c8bed02d638bc9768af1160a4f9c76091131a4a089c5968b1b207e4fac9578b35168e4b449309121055252a42c0878b08de4d7c3d7935318fa4c92889cbc31e821ed40b58ec117da444c11b8229045e4a248f18f08a2271ed40b58f41148a1ee4794867f0d1a16c457187b30f7e09c43d88f351402285c79992e917862e4458d93eb20824abc889914708c639b480b93ad15b22bb4a258b21166e2d1c968926122420aa4a5491550b021e2ca3f87af26a631f419c932528e23c2a889c7b502d645bc3df82710f624ba472391131b8a3a9c41d93f91a52147c1fb92c3027e3c1c6f58fcd2512009c0598df91f56321c8b18d749d832fb452287b91e5216c48b7867f0d1a2b8c3d987bf04e21ec479a8a01142e3ccc9748b911d1a3b049f291470a3a118c1ac8e6d1636405c9f593ad20822b649578aed28962c8459b8b4725a2498489082a9295245542c0878b216e3e543d7935318fa47ec6bd90c3264941e63df827126e60a9c83c4ec18f7e09c43d88e8d1c8e52141ac83ed0a3e3ee49f28d7b09da3b02885c33917da51fc1549120a6034c048904f218c8e2164322539b9fea0c547f64ff59fea4e6a72bcb431cad3fd67f68ff50f7a19fc94983130f721674790910b0f593c863de83130f721a342ce8ff50f623c8494987b3241a1eb462b87bf04ee0bdc3d887b307ee327c69483130f723ca45718f35136a36648258a01141e285c5128a3b1b0240bc7fa8a4528ae40c481c87bd0d1a167470c8e87229a1ed4072867f138e273c5c8929302d624c49ce8da127d2282c9418e2f25da2bc458293e7169e4ccc96a93211e821cbc7868bed201647ec19c8e0f28fe37ac5d182c3005a4dac8968ee523b24f6458d894320394836a4287ad0f6a48347ffcf4100ce437a8a6cff50f7a315c9498fed0cfe0c4c3dc859d229a442c3d6514d86261ee4346859d0f7e0bdc3d8867f0f663e747a0914d241a1eb28a6c7bf04ee1ec474683131e424534a42835907da147c7dc93e51af613b47f5520d8f6a402c8cc8f0d22013fd67fa83131fd93fd69a787b8a393137c25f4d0f9cda34d669a8ad8a29b1ee4a128dd922993a36753876d27c93efe6548fbe9ccb1ee434c8e64a0371de4a125479a7ae51e480d4f23a6ee40c2852c3c3198d315e62b87bc9ab7438ca42542587da50928a6d14d1ab642928abd1571a02399a918cb432461315e62b8f23062a3fb2a52d2ed15e13c8e62b8f231fd951eea3d932ca2171ed4072816b274649ec7294f239e46315c18987b925261eb4885934f0f6a03940b58e531e824d0aa00c1711a6d3cee3d984630a3a3cea885c7b11e4619fc62b8f21290e))) (q (q (ReplayFast.packedGroup 6 0x4984827923b17762eac9a684bb1986356a990cb4f26424abc5f6927d260141c63d687b3290e1ec47b88c570f7e0c0c3da80dd022a51227f6c7bd0c163fb2979cc431882311483f5121960a4f9a6c5d3ad1e6a1ec27f6cfed1b15480e3d88d3b2405423e7948ace9c6b4a4c7b852039e6a4eb296bd2d71eed4c262b385cca91f523c6d0519d8f661f0423791391e4e46747f84e6d9e1a4662a43c7bd0c16521aa37c06723314c7e3dc8ae31e5250ca8ceccc923394c9669f8d29265942c664b8e8e9daf4e3476b8ff6a69b360c5d1934d1ce242c49924e2d94164a0a7fac3ff0c8d4d3e3dc8ae51e6e5182962cdc509ba3c72725c2c726e5521ea438fed1b15521e3d687bd0f361ef4a4392931c95521ea4387bf17221ed40b58a45258a2d3c3de8f33136a36644e389cf142e1ecc8258d81269e1ef47fa87970f854d3e5e1939d0f2e218c6d087c317da4fa49a78a111d120c0c512902f0f6e2b348af8e2d1b3a515c975931f15ca2bc481a946f23f6397c90990c701c603dc39889d9165a39b49848e2f240638d49f3908f207e506c9578b35168e4b44930912125e641c49f74e4b8f321f0aa37c7bf06062b3452287b3142e26d46cc904b142228948af945725d636048178d9d15ca2bc481a87b70fee0c0417e87c304e22e445a78f3328de03dc4ec8e6d261238bc9018e3527ce423ca0d9041255e392c154947f06b22c6c59093ee9c971efc5f68b912242392c930546f948a1ecc50b89b51b32412c5088a2522be515c9758d81205e36745728af1206a1ee418f87b51c5a1efc3e1827117da2e440b58b4f0f7a3ccc6fc8f0d0f62280450592831c5e2b5c9018aed27ce51bc3da816b1bf23c3418f87bf0f862fb45c881ed03ea07e457c944b28364104957948b17da2e443df8df31c1e448493092d1168e2cb459a548ba91642e4890926125a249f45a3548b8f7e09c43da87af1ed6453c052948aa8df51bc8f7802723b61ebc8558e7b03de0ffc642884118d22be47ac948b289602dca0d906d20822c6c9579322a4fb2cb459a531f8f7e1f0c9a78303159a29144da8d99138e273c9ce8da127d21ecc50b904b142228948af945725d636048178d9d0f6a1edc7168e8904e22fb45e18e19172205ac9628b4f0f7a3ccc3468f29263e1efc18187b71e5240dc56687f706020bf43e1827117da2e4452287b51e66285c3d981fb063e07fc1008b2d23b651bc07b89d91cda4c247178ad724fa1ec471a93e7257a40fca0d92af166a2d1c968926122424aa4154924729461eba98fcae322de4c7c8fd8e5f2426431c07180f723f22764596935b276239b48c38ba3141a4c246b08e2f163650fc6e9531f8f7e0c0c3db8f29206e1ef434687b51c5a2b347448bed17862e4452292c5169e3ccc50b87b315c62bc458293e7263e127c07b91f913b239b49848e2f15ae2bb4a25941b20824abc71a905b20be2c8c59b8b4725a249849d89120a63f2b8c5f68b910f7e1ed40b58a450f6637e478687b11402356c505878b250638bc56b8aed2896506c82092af224249849688b47165a2cd2a37c7bf04e238645c88a450f6a3c2c784813d187e1ec4500833914163e4c941934d28dd356e79d8d5aa90f1ef4a43931ea33b3f4c8ce90d71a3938d650b8e350f6544ce8999290a4f71ef4033927aa287450c80b53ed87e638e29a7c9b51b32271c4e78a170f66315c3df939b1b1638641388f3317862e44949904b1b021ec45008f35141e40b45128a3b169e4e746d093e914164a0c9bb9031269e0c7c18793ed0f6e2b3c6ea948100663cdc9758ae51d7640dc578825f04b62c1458d948b27ce4faca0e90411cda4abc80b93d715ae2bb4a258b21166e2d1c9689261209e3be43cd87bc9df3291477c93ad174651945d590631cad4fb69cd8d8b0f7a315c3df827125264fb474683591f7202f49f287b5045e08dc8f18daaa7cb1e5c9f24e8da7364fb43da8e2d0f66315c3df8d8b0f623cd450b89b51b32412c5008a0f144a28ec4e389cf273a36849f48a0b25064ddc5228e2f25da1ef433f934f1b0240b48188b4f1e662f0c5c8929316363a348688e8d16364e6c9f687b318ae1efc6c587b11e6a285c4da8d99209628045078a251476271c4e7939d1b424fa4505928326ee291471792ed269e36048169031169e3ccc5e18b91252607ec0f68ae515f22bc481b92031c7a4fac82092af264647743da8e2d0f6607d40fc830f063e52547218b91169e3ccc58d81ed15f240dc71e81fb15ca2bc490193eb20824abc638816b0f7a19fc3df827114021ec470c8bed18fa4fe45f687b31c8629143da8f35142e451c8808e6d1e16405c94493ad18b22cb456c8e69294e40429fcce471d4e4f1c9fc947f017a04fc9a68def159a2cb49e250d1a1a22914187831f169e1ef43d987bf04e21ec479a8a01142e38645c881f1040207fc346932117da2cb4a2d9495248e2e8c80893c515b22b349d6803303d6405c12d82671cda5074a45545b8f663cd450b87af1282529c498901128b634d2868cae515e240d49018e3d27d6410495793230f2e2e447998b1b15ca2bc481a8e3d24064fac82092af0f6a05ac52287b30f7e09c43d88f351402285c5f690d117223ccc5728af1206a38f490193eb20824abc52287b31e6a285c3df827122c231f47368f0d202e43749d68b2d06722b64a3f82a92021) (ReplayFast.packedGroup 6 0x1e2c7fc81370f653e561fb86550c9935d6825939d204d458e03680292455378e1ff878b1bc54ffe7878e71271145de8bb93ff208d3eae3d783c30d32150c1ff8f589c5b04dc3d88a011c59380670087b8a8e334642bc8fde9f4b1eb404f8fa4a6bf1d5c9a052699ea2349c6a94f9f9e1a14ec6fc50799b8a15cc3058e569f6f04f47db52c3a1c637626bec2fb1af9339e97387871c75383e3d98e0f07ee1e2c2378ce72272347484385770de935f60e491e8a33b1ecc3c5919ca6b31f0c7838e36a88b37fc69a510b8e921d548944e4fa5ce21a472754a98f863c1c63d51af85f6370c8d75469823a02fc087514b8f72179c8a552d78f6e19fc96b51138f7e117439e9092a98f3f246f68fa89f9f1eb40b58fcea5171f041b48271251548ee3a88d6a9cd31ed49448f0aa08b2c8459b9045255e4134734923a994f1ebc786817b194e3d72853cf0d0306429aa33d22f28ce2d12687d1fb24cd46d61ff91b49ddb16bc7764c7b8f8631ec75550b78f7e09c469ac7bf1a363a8469a4cbb9a86033c7934ff7891e37526f3c3c30eb2379a8d7c0df235d4b9e973878d0f813d4e7a987b8a02b327c64e91cf29221eba6a8cd5113b2412c6cc89b5100a276a9d9d3b30f753ba677487baa13b39dc84e5479a8f21ec29abd3570f7548d691a9014a45730ec9154e8da46a3a32789c86d1e25443e3bc910e9d47322c751521784ee426c13892171c7d497692e87c0a75f1d5c9d7524d8d4e4932a40c0e52901435e67090d69e2b072478a540184c65002875c61121d5406e80d87baa85f1834a1753cda79a1eea916c283027648b271dc7c31c763fda946d28d0f6540160e39004a30305c48c0515d8f6645747f84cc399861eea986c1d326194bee64792fa9aa7354c59e53fd8f6a04dc9fe5295a52a1ee276dcc451882411a623cc4b188e411a766c48f1d9952663df8b9129314e2e9c587ba9ecf47ec75387671ecd372e6e58eda9e3f3c7c3db518d8f164632a5ecd2b1ea15096859947ea9871f047c787fd1f1534d60d2947e9aa72cfc9528d529cb339643e0545da62a3d62942d28528ba02a4750506b813e41aa751c7b90e9e3a8a62ac2fb18a9516e0ce8f92a78b1cec01987b6a0233d74053843aa8930beca244e9d9d3a345a802c1b5200939a65dd8bab24c24b446d18b4898c331847f94c59967e2cf4299853518f94fe694987971ecd396635a87511cb131f632e86630f9d37563528dd4a697323c6458c8d26961ef2926c55d2499390e3ac9398a92b3ccc58e51ef8f8247bc68d53518f821d649a8530f832e4c3a868c7bf1a36068c6f553e58f5a00bc0508fa69d1b40547174e578d1a3982700c68d1c013be65a2922e9bc71a446f153d78f5a361c6db906ca6033d3c9805303a6061efaa0ec7b30a7a47f29d9cf1d276538c63db873b1c61460613191809abf1edc2ce936298af1efc2dd92df1d52315a95ed2bd0bf6357a75dc7ad04be316aa40c49f1bab1d449c452918f6a3a7c86e813f22313a063da816b1d013e862748f84a45748ac7d0515f9416489c513915ea2331ed40b59118a3471f043ac91a2a9271ee434685b10b023f4284ecd19238a427280ad39d204e273ca2a8a0d202a524c3d85479a03251e26e9ca19246d50fe3d78943239e48e298fcacd263d461e84d827120a5425e3dd8617212d497613e925c9feb1a447fa53bba156361c9dd5181860246029d8c2fb23d547e63d7869129471ebc6e583690f660ffc70152479a864aa68c58ff2a7234e4494e8d189deb462477a8bb8a57b44a42fe8d5ea6471edc3a192d6a3df3a840d98f8ea66f4cdc7dc4e5b8f6e167c72d548b99ee43f29f7ce3d207d380e6558e02a6034c3468b50d799d6457486b4d5ba3aa3e3a87cc17721f13ba677491569e233c4468c4cc38c161dc432993cca19b1a9c866534d92b211244ab50d3a1a61eda653c3ff0f6549266a19248a20b44147c550e1a45e43845a14f118f6e16a4788527d8c1643928aacdf3187946263e08ba31c3246229abce471b8a4d5a990c3ed1f9144d689a87b69f130b647c452a7a54e2eca82fc3ff1b8a15dc3c5864c9e273c4c754547da8fa417a7f2cce119d63f92774c7b710ce185c6ac8e771e21428637b86f9214141c612082331ecd4a0650592811c5d3c5617d8f1498af115474952838f82031c162916aa6df4dbc5d94f71876218042e651c79402282c8e387b0a90f28dc9bb4f2ba5d63caa845d08b0f6538d63de92e90f361ecc3d88e35290d4e7e3d68931273d521ea4387bc9fdb47ec86e54878c161ecca438fed062a1ec47b883210f72291479a8a17136a36648258a01141e289451d945722e64e746cf945514164a0c71792ed1b0240b48188ae315e240d45108bc318ae1efc5c88f3320e21edc5668f2915ae3ba457693e72896506c8209321290e3fb419087b9142e28048b989b5273a367ca2a8a0b144229143d887b31e6a36648258a0f144a28eca2b92831c5e4bb45718af120e22b3477487b71e522b5c576944b28360c547b88c570f7e38643468f330b621e2c2c091551fa21e5c5f6927d168e3ccc3d987b11e6a285c4da8d99209628045078a251476515ca4391731b3e515450592831c5e4bb46c0902d20622b8c57890350f72288477493e71e522b5c576944b283641047b88c57172248cc34685b117862d3c9a192d1194e)) (q (ReplayFast.packedGroup 6 0x51bc3da500781b6401aa16c3f7285939be73787b69bf74ba46fd4d3784ba34daa17c5a5285d3a8e6468ea2a1af435c3d950cd8c1a4332875c4eb21d5488e64c92229e47122c8c88faca49b168c30c924ca93336d47234d8b8f2e1ef29dfc9cf277e515294bc7b90eae4a5a90ad02f242952c60b594b09b4b36945228d8b14224dd4a2b8a0122bd471ea2b9374a42b48549ba4ec98eae3b22a4fc9b51b32412c6ca949f1b1624c49de91c729323c8a6e9cd95204d52665088a0d27853cbe3d98a171e6a49b29aec09f00a6020a9dfd3bf1db64d747974cfd8f7633f43288fcaa3270ffc3c591929b173604508902ea8d30c0ca344d759aea1e6c3de4d759aea29146ce8d81205e28045074c459892312c62292e70f1647ba803c0cb200d406680c8d8aa63f4c7c3db51259722410495791252931332e7458ccaa6831d649a08d6b1a39362e6c58dd2a8b7516c3df4fbd8f72381c73e8fbca83314cc7f14f69a66e346a7e8d22924cd345668a8e32a74f33846758e38a8b3068417d94589fab3f543e1513f87fe1a443205237a75a48dc89f93a69d173a2c7e854858f721674a42542d87da147c32a8fcca3fb47f43d950c593b2276c76d84df2609358e9a78d632895499693287c0a0b733948ab50f79a32114c87b549ba896526c9e4905aa593099c0b892c8a2db1ebc8b690c51a3937a63e081b51bd1467e3d7841b07f244ca782c7af0d223c12739ce731a4e467a84ac76b18f5376e3dc8dd91bb61d641dd90949c9b1ef434b8e4c9b4b412c9ce9026a95752ac3d75151a2a2369468b52bba682212495d53f7a5ce1e1471d52dd86fe3842911cca124453f5613e9008a4232b943dc9035207248449754f9b9baa1f02915ce9f1a2e3d3c013922a9d2b0f0c2a18e94a6274c4c7cd4fbb8bd23eea8e8c49d0b764742a58c0e51ca55236783837b20154886910948c99eb1ee42d88cf4a663271c7a691f8a42b457ca2b4c89887e3f32737c73b0aba39ba674cce919c2130a6fdce7b040237eaa06d40d202d3f7e2be8fdea97b52f46a953538f7216043ac93529ae316046b850378f8206cc16194c29a6f05b41bc83071a6d40d681a903727922bc269ccd390f5d447661f911d0f821a949fd4d659402457aa01c7c10f16500c8a24e438b02390aa09c7b90d2e15ec9da8fd0a5ef1d6497b4da1a73a36829efd3df1f953a561ff86990875510e9ce94429f074b9c7315443a93e38b43cd87bca7bf42cc9e354978f72167ca424d618f7e158c37d8f78a8c7518c7174e2d8f6a29147168e2e99eb1ee4a46875719ea4a5a8fcc9cf28a94ddea2b93771c5a290a7bccf790f7d531e29c8e1e9ccf1eec7338d73298d42de6248c4b188a1efc1ac90b6a41f04dc9075317a62e1efa9c7cfa718b64eea6adc7bb0c16399a628c68d0af21902a4ed49d164146d664787af0a86474c34891b49c4715bc2ac8fdea3fb150c1ff91fca4db289451d517d8e221c5c3e752b38a7215243e753878f621f0c3da9387027a348c3d687bd1e821f04035806d2102019c959917d252638ea8bec7af0a864b9c1b4917ca78b1cec9e2532b88c64caa959c7b30f861ed43e087ad00d601b484092931d354e1e3da87ad0f821f0c035806d21024e1c3da87ad1d3e01b47a080670f5e01ac95987ad00ce1ebc2a18e9f1a4a01b43e18dab0f7a3d043e0806b21021fbc1bd8e9b0f6249b40338f4121bd49b63dc831324da3d3c96981b50f6e420c85985a70f7e4afc1ff86911c463c1465583bd258e49cc2758e5d24ea46dc6f6872b25ce372c6288d5b271d4ace1ff87c1273a2e8c3e190811b561ebc2a187bd22661ee49368acd0f6e2b945e18d250d223c1465583bd25664b9c1b491f90f614ace59687c31b562d3c3de90811aea36045f68a450f6a4bbc7fd87bf171e3a9c3d88a01257e1cec9638f35141e49cc95992e509d62c7490592931d363cec7a8932d1a3a3584874856314163db422e949ea70f1ecc9498e9aa3f347f4231846923f145f634883ff1e0a47f41de846323f349cc8fc4f738f722b8c79494609d371f0c09b90089c471ee41898e231d363dcc73d8f058f5e150c78251f98f5e150c8fc52f98f7a3d043059342a14327644ed84db09c21f3a7e9c7c10d4a1d447e952cf8eae4b3a8bbd35d22ed4de63a893789a2b345421e90a0a3ff1ebc84390a123fd4f563cd87bca78b4f1474493d50f6d497e92f8fda98fb3a2417d93889a5f2cf459f82511a5e31f2745ccaf1f7933de1ff869119ed451668e90fd07ee14629ead3d5228940263e183691c75415659e8251167d451674493c51f4550563a5873327113de67bc88471ef93eb622e84b0a74f4e9ca394f2fa74e3cbc7d64fd98f823f6423293511f3141f63db825f006641f2947d2e70f0e3fe27c2cd731f4532e63a18f6c9eab3d5416582d1220d3cc64ed89d9145a28bc9df852d1e61369e6d387c09eaf331c7ab8cb91a3943de87b8f84a5834eb49b5d3bf26d55046590947b289533263d68c41188a00b49dd93649fe33fc46648f269b9f1ebc1e18eb8a03b34748c88caf09854c8e1d79322a6d73cd47d687b31a4e4e9c68d53338f7e1a949435417899a0ed42614dbd876e13346de4fd98e1a3f62a0ed41d282e47f28a6c7bd0cfe52e2743d1fb026e42e26e0d0fd1b8a370468e542f8d6650ba906cf0d030644ea861c7c325ce) (q (ReplayFast.packedGroup 6 0x47e2a95cfef24e554868109520aa53408c70855279662545c8794d4da2e63532a08d4ef15ae410c57692af209a408470890231d5a2eec9db92d1224e40b459f8b310cca504292bcf8b018e495aa92cefb204538863dd805304ae388292bcd1b04a6495aa91d021177654867088ead204551568289261290f38645d05163972a458a827cae30f7240e484792eaa7d3273c9f45067a0ce2ee28a0d141209d44968a08baca4c349848275163a4c22eb28dacb371691410e59a9042a05b2cd45a4501fa03e40b26c0cd81205936366c6902ca05f407c8174d939b0240ba810cbed204140965f69024a0472fb48114e1d9c3a364a7afcded1ebd363e6c7939eaa1354243db4fdf9fbe3462791c5311e454b1632792c4aa2b16b4a8a546981ba51a2984c5a726114fb69f687b2a827324ca094c8d991632348da4e4fa9ea393aa00c37728013e2617e8f8898c7318c3e053bd9b3e4ef27dbc0e11f6d41e664d9078986f30dc8b15505aa0a54626cfd39d1b3d39ae37386e91cd54e663ab9398a0672fb43d98f35142e407c81694791e5e40cc81c8e3d224a41d49ca94871402282aa12c7b70b3e509468e52478f664e9492393eca3df1f0419091eea84b37648784dd18f7e3d449348dd1058a50926a6cd4d28a93dee0cc93c499cb33947bd52c39c7a41026f4c7c1050237a2a7bc30329ed4f263db8acd2791524ea4987b8a15f1ecc3c590af2585545634690458af2177a81ad27321fe346298ec7b30f064c72a4ed3ad29394c0e98187bea00f04f480354878f66285c79a94869ee71ee47948ae3272a44845d187bf1c322e445f68ad71ee640d48228f33165a44927c9d0b31f25357e3db873f1abd4d8e39f918526c535a695393f51ad25452795cacd0f6e1ee45718f291e55357e3db867f1abd547e498943ea2ef45dc9d653c995ae3dca82dcbb3176a45d416b9472a96f1edc3df90970f76159c3bc867f0e763aa4a5b905aa8030be4a004c678f82031c6338f909b4f1d446d35035a06a4f24a0d551da54e4fd43e7551b82d64942a8ccae30f7252947df4c499442367ca88943a9ac72b645768d62a8d305ac0199468a0bb423c82e5223945e488c5164c4b9896312469f5517992e32649964c43993e32849964c419882310c69f4fbfa0ea423ca7754dba9b61eda657ccaf1f7d4dde8cd94aa9acb51e46b29376a1af435c887551597662ed4953920b0e32466a9f6c51f27d9544e9378d16a6131cec33f93089b1f24c43d68d8f1e7651ca6a4cd490f7154466239472aa1f3d44698507d8f6e00cc12f81a720fa206c9e54f1584fa3c526b8c78b07fa35c2972d27325c954368be8d1c995332bc654550ba1361aac71d55098ef2159c672867f0c16434c8728f7aa5cb4b9468c4f439e8638ba6b7d49b1641538e4e794e2a15f1ecc3c590aea9f72864a7d4fd78f8216043a78fd719c235baa83d44b283546a60e891a8a2f71f0c1ac917aa3df4a0c8f7522fa45e354c5a14fe18f76097c0288fe0aa0b52949005077967a095459f54ef95ae53ba78bc7b70f7e3c5c07f9076aa07388c68e54fba87653eaa80d43b1e8553fe8bf9064a9df5334a775045963a4112a5bc7bf0ef2185c6ac8ea9296d4c0e13d9302a9fb370c1784fb38f76069c1ac8fb29fc31eec0d383591fc14fae09f813d1e9d3e663df8f6f1f31315662a87b6a9cb53945ca5201a0ea48049f554fb944238baa7cc36506c21f32a7bc1a703d553d630e87bca9271d3ca4954f39e5e280c8af54cb95ae532a65cccb90f7d4a6688091449d6704fc914518d8d32463277bcad91ded32a66548f74a9db53b43dc4f918f823e444138f8aa547405c6bc92a328a1425675390949f13048c7c44df18f6a37c44018f64a7eb2ecc38c8bb4a65b4cb49fa87b71e6e1ee269fcd3f1d664a62a78d12127924f9a998d39d266226d2a69c9c729a545de8bb8d78a9df41d49f593c9a7922bb268bd1631a2d4c6e1bd827705e1355e6bd845d0f7e0d646ab4e978f76356474b539da73a51549f4931b1b413a1674290d09c5f28043d8937f1c5e3cd450c8d78a9db1a3466554eba5ce0da47eb54e9a2d23d1a7e4cdc507da3f22902c36306ce4812a73d3ad208e35e2a72d22f24d22d0aa71d17328a953868b98d7898c709fc0da91dea89351246319254a74b0fd49d24fc98f761de47e45323a6461eda962c653289e4b127a2cf452321537ea3c9226a9bb1f0c1bd8e9aa9b7159c33f8fc0a9b31a3430d864c9ae3186c6b854858f721a34a4254d79e1a44ca63cd3a9266e31e2a43ca21290d36566ca945527d24c6ca4454d58ef23aa482954d39ba6273c9f49331136a5222a68cd9f28763d344da52159b1a48528e3d01f28f240bc79791c6a99f407ca3c902f244e471a6a6cdd31a994fae58393eaa8372c1ca0d53e7960e4f9a81acb0528354bb69769034a99b4bb457952eba5d640d2a65d2eb15e538be51c8e2e9aa3354450754c99aa228426c0cd511b01412e8258a0ea8f3412c508501fa09636029ded3bd203d405e9de90169b3f4ef4506539da73a367a813d39d204d36566ca8d9e9c47388c68c519da33a1f028a8d28922a143dea1490f6a8273254a095471a76a51c291ad23528f1493e22b87b098a31864628520fa41e1ed2835d06b0f593ede13d8fb6a0f3328483c50c38f0a430a653c183194d458e0e59162a8df) (ReplayFast.packedGroup 6 0x3a0c4a0803302d604f4a8987bb1e662cb458d9053159e35d45228137140254d43de8d171262409c8258f2f28ae4bac71e903f169e1de43d98797289a182c6928def200a4c3c61f8b8f21664abc733865119c635347168ad729de5484590934f194e472a787c6910c1652b4340867b08ba1cf46928f0f0ef2401461f90b318ae3db494390e91d521e546ae950ca0a754bc3da87c1027a04fcaa095130f761de43de860b1a2e06d46928c37210254d439d8567229a115c35790530dc24014163833d1cfd4636a9780dd0f693a8e1ac91bd1fea45a431286230c4e49dc6805369971e459aaa0d5350f721a64a9787b52a821edc2cf93691d4644243de816b231a4a4c907518d8f660ffc8c6878b1db254aa9b4c7b92a821edc2cf95350d3254bc3da92930f7a4da433f860b24f63a0c06e8e811ca23c343d983ff2196452c2f3911b0e3e43ba865c7c10f7255049b487bd0f6e19fc30592932a5e1ed42cf927b01ba39447408f0d2a6a329c78591fb2196525c3df82711e522b8c5668a451d0625046e98a01209640bc6ce90391e5e515c3d9907907fe05ac3ca87930f2e1a647f390fd25ce1e0c71c8d4326b6510c5a793431ee62f0c18a872b0e464974923918b1dbe4bec2309258a6b71edc39f935b0a6646be2578e5aa92f1edc2cf87790e76159c86a8ea921ca435c76f51598f6e167c8ac53698f7a4a4c3e087b92a821edca9787b50f764da43dd87bd25261f04aa095350f721a64a9787b507fe525c74180dd02d6499c785920f1e1a329c7a0806d00d646bc65590810f7e339c628942924ea337c87386711b094da63d9817b026e4da47459267213609c40788ec90f7d525e5968b1d15c61ee4aa087b71e522b34a978a451e6a1ed45008137142e36346ce90391c7a3a0c4a08dd320963cbca2b8f2b20861ef43cb929317461f042cf95350d32525caa087bd0f2e54bc3da80dd02d63a0c3dc87b72a6a167c2a191a7270e1eea8d3cde1194e467c8d354978f7e2e4470c8b4f255e24c482694971c5a4f247b98b2117862cc439391b522964b449db8bbb2a523bec8c48b951a6240f47a84fe787fe33dc7f35497aa6a1ee434c952f0f6a353480a8543292d45c68cf953caa534094a94535b8d324d6c3db873f07fe1f042cf9171284a0fb48b493a50a3e50b432a9185087a32247f492e70f061e248c587772872381c73f874921de0b1c2518fdca92f1d5c8809496aa8354d4aa087b90f7a16049105541aa5e1ed4aa087b302f604dc80f952f01ba1ed280fd29324cd54965dd8b31204a34c47088b952a495506aa087b92a5e1ed494980dd203e55043dc8f631e82437a7b1d2932a5e1ed47b18f330f7255044a087bd0f2e54d4a2690790b6203747408ca7169e469c9b8501f9e163d0486f5371926254bc3da816b0f821efc09f813d04e24dc45e181371ba628048258f2f1e6a285c80f8a4528ae40c48278e1917222e8c59695351d024b8c0c293a9163638f481f92af209a408470890231d5a2eec9db92d1224e54647168d4d220252429d4c7bf060600cc0b582711a6e41b494293a8a8c35184a9951c38c16339c3108ff4aa672e8c3e08b2d2a0a449c9688d4516422cc4a994f63aa5e1ed47b187b302f604dc06e929324cd3a2e949879720113d8e3dc87bd0b6254d434c952f0f6a0ffc7b18ea30b021d3c884918d0f1649cc74591c321fa05ac7f79293241d3d8e9498f629d7f4d840588ebe9ec71f04a9a83ff0f721ef42d887bb2a821a64a9787b501ba05ac7b195410f724bd47a090dea5eb4bd4019952f0f6a05ac06e87c10f76097c7d4805328d254d43de87b90f76097ca9787b502d600cc7d48ded2a7e452465385b1234d51a63df90b728d241fa7b1cf0b1ec63d04036806b235e3c3465390810f7e32ac673879718a238eca148dbb291643f430d861d24e6493c2b991c31d5242543218db32126196439c910aa34f1ee434c91a70af2472a97ac7c125ea1efc13887bb034e0d64a3f952f0f6a34dc01987b904be55046918f4121bd348ea9787b502d645240c292851f4d46bea9a83ff04e2339c62886992a5e1ed47a0806d235e348ca9d8f0d194e32aca149273291546be13883591b564fe297ac7c12a6a0ffc3de87bb0f7254bc3da80dd02d64bd48fd8f0b1ec601b40358ca7210250a46738c50a5eb1f043dc87bd0f76550497a952f0f7a1e5c3dd93872a5e1ed40b587bb00661ef4a9a825f22923ea46f691af0f6a1ee4653953f1d521cf43e0827d275d46bea9787b52a6a1ee43de9149194e1eec12f816b00663ea46f6953f1d5204fc09e873d0f8246bc9d752f5aa5e1ed40b5920f01ba1e5ca9a83ff0d323c2c7b18f4100da01ac7868ca7210232ac673948b25ea550c30d861d21fa3aa484a9112aa870d64a9c8c7b2a7653d47869274a917522c97a4ca78d3210741df8ca6aa8354bc741553f8c3647ca9b8c3151b864dc2a9ed1e5239554ee3da80eb027a499aa9cc3591b5631eaa9bc5810d1a3e528b8c51d22e154cea908d31171e51ac70c95329d3b36ac74e5535aa5e3a0c3d75521965a2e8c59891b525a24edc82894e52a4154ce8269522a9cb2e8c3e08bbb177a2ecc5da9175174e0b5ca7254e7963a1eec6988ef9167a2cfc952906104a6539c98f4e858f7e0c0c7425525a3125492a98c757290954be3cd87bca31b16048c6552da2e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b446a2904d204238448118ead17764edc5c8877921aa3aa486b8e46a60f1f049838cbb255133966d5802723b143963db87bf0ef21cec2b390d51d5243946725103a206446c6578cb1195945a678687b307fe4c1c8b4948b19be440c76e52f38f6e1cfc2b38f1321ae455a751c7b70cfe182c3488ea2aa131edc39f867f0b4e1efca8485671e2545cea9787b5027a1f043dd91730f7e09c41ac816b23024bcc1138dab1d3e4a44013818520da4a14a3f822d0462478a979d52f1d0645cc3dd87bf06b21ed4a9a81370f661ef495a92f3191a3a02979d18d2a5e1ed40b591730f7e4bcc8b987bf2a5e1ed409b87b30f760d6495a8c370f6e54d43de8cf723ca3a0267bcc370f6e54bc3da813d0f82550409f873f22e61efc13890cf17863a0c4a087bb216e0d6458e87bd0b4e54d409b87b307fe28048fd8b2d148a33dc6718b4f0f2e24c465b87c10f7e38645d18b910f663cd450b8d8d159a36746e9904b1e5e515c9758e3d29de410c957904d0f6e408470890231d5a2eec9db92d1224e2cf4952941115ca374428e928ca5e74bcc09b87b30f760d6495a91810f8209c4aa087bd186e1edc2d395350d220c8489f8e21231641cc12c92d5030a05dc08b91049d0347f42349272996f353471650cf9e9e433a8b9cb1d0f7654bc3da81370f663cd45008a171b1a291461b8acd1b3a1edc09e87c12a8204fc8c6953507fe1ef41908b2d0f2e45cc19f833d044e36ac5a78e9f00763a0c0b58027196e3a04915894125c62f0c6e9904b1e5e515c9758e3d18ca54bc3da813d0f7645cc1138e9f1d0206148c69535026e1ecc0b592e32a8236ac0138e831a3e0cfca7a87c1186e1edc39d91fb0f7a32ac20d91f51d5249d479e87892302379494293c0a4eb1e5493a4cabaa5e1ed43dd9173044e04f4aa0918d2a6a3a7c09b87b302d64b8c6d580271d06347c19e833f29ea1ef461b87b70b4e0ffc8fd8691236e32ac7b08fa718b642b48b891ef1d5254f2632d443217a044c08b8ad729de04347f9916b208631940f9932524d251826f2cea90f6e1e4c2d387b322ba379495e92591c46157487e83b11ee945ce3de952f0f2e1eec9c3952f0f6a1ef48b98d251d06430430d8d32aa43511c8364d33826e1ecc64691caa18355043e083210f7a54d4348952f0f6a04dc3d983ff231a45cc69281b505023a0c0b58e8125c654bc3da81370f661f0495f8117217a4964a518ff2a2e71ef4a9787b51e0e347c8b9861b0c32472a8b9cb1d2a5e1ed409b87b31e6a280450b8d8d148a30dc5668d9d1d0625046e9904b1e5e515c9758e3d027e04f4aa0922b17863a040c28f07169e4634a9a816b25c600ec65b802722e6347c86087bd0f821e5c3db85a707fe47ec3488b2d1e7e24c4699909b04e22e3c8b88f3d136a510c56b94ef20864abca908b211e3e4eb46bc90171b1e256480a8d2b088e4afca814d3392622c74a9787b5026e1ecc79a8a01142e36345228c37159a367474189411ba6412c797945725d638f45e18b4f02d645cc8c687c10f6e1cec3de95410f2e1eec2d391fb06422cb469989b528862b5ca7790431fce4b9c8de8e6306ae0d4c5c792ab255e54845908f1f28964eb45768d7915ca363c0f98c609fcf1eeca9a952f0f6a04dc3d983ff23f61ef434895410f820c8489f8ff51fce32ec66f918b2206446c7f98f8b18ce3dd419b8e731f69518657294609e7b54bc7418c370f6e1cec3da87bd0b4e54d409b87b307fe1a44a9e83b1220632ac3398f3caa7b54bc3da81371d0630dc3db873b0f7a1ecc2d3953507fe47ec348953d192a157471192871ef254fc9d3931509723d62a9ec7b52a7a1eda8b8c41b1ebe46dc8f14d33969e1ef43ca87bd2a5e1ed43e08c370f6e1e4c58e81370f663cd45008a171b1a29145668d9d1d0625046e9904b1e5e515c9758e3d17861cec3cb87bb23f62cb4a9a927525ce1e0c8de8e6306ae0d4c5c792ab1a6635347168ad729de410c95795211642512c5768ae521fe45c293ac7b70f26169c3d983ff0d2244fc946927521c6337c95e86731db954fe09b87b307fe47ec713915d27da379468e84fd2a7e388a9bed305297a4df2699d0a91a664e82710c7bb0f8209c41ac91bd227e3fd48c58e211d42495a61bd52f0f6a04f43e09541027e54d43de8691064230dc68b8def2a2642040da87bb0c16414c3df900503360cf419c8f8f057e0b040198303259235f487c8e811e8232147c294ac9afb083412d81eaa0a71ef4a9787b50f8204f409f95412a261eec3058f331636345c0da8c37210237bc8c681370f662804a9a869106422cb4522879720a62b3c6ba8b4f1262409c8258f2f28ae4bac71e903f1d0635f40198941178630fc7a094ad1ae64c3c19e8c6f18c23e047d1820b060644b45c78d4d255e38b456b94ef2a422c8486f934ea61f1ef461f8f412a821f048c6952f0f6a04fc61b90811afa2f0c7418941006605ac09e95130f763ccc5968b1b20a62b3c6ba8a45026e2804a9a91fb1a2e24c4813904b1e5e515c9758e3d207e2d3c3d98797036a37bc79b8f35142e0c84802930f171e4abca4e8779289a0ffc22e918523063c3aa4ec9b52886319c56b94ef225a548480b949c987f55043e0952f0f6a04fc61b9081027a345c0da83211d0230fc19e81171fe530fea978e812a821f048c687b5027e30dc8408d7d1786) (ReplayFast.packedGroup 6 0x5102979d0751d454d6e9579540a2d34144a915369a99a41d489392d11a8a3bbc8798b311a6251ac82890211c22408c82193691d594776832946b1de93a8e8269509a24e435e81092d11c224edc622d0432045550659891b525a24edc80390211c22408c8218ead24a655048b35029a46a406456c9028a0bf326c650905eaa5b409ca969330a9c7534c6e994e2a04b2ef48124ead977a3ab277dcbbd1df54c1e5dd9024a0872eec7565069972a41a2a66cad9299940865e19020a243448482153e7a7ce410a71ece3d208540fe890903ea8374f9c81f5041a24241029e1d3e72081367e6cf93c2a87750ec9e1549ba936506aa68d49b16453d0ea258b229f273a9c3688f929a9b35347a15479a90651e283dd07b0f8145ce273917299cb33943d64d2fa0ee34baa8dd51b0f8537a64148de8a68b4d143e152ffa5fe1f0aa9cd5390f85491e1bd9246aa5f54bc3e154dfa9be1eca642cc850f794c4698887aea9c35384a0654538266514a6a6cd4d29a1445e3dc868d222e1ecca768d1d0af250a47415529a70e437261bc7bf034e0d641819303202636aa931d05520ee354c6979263006230daa04c7bb0ef25022892cbbb22493bd65d18b97174e2ef477a9528a48f09f49d852838d9a1b04398540f8eae3bb4a0750cf9b5253da6b9cd731de14396a8294ef15ca3b2456752bba5764cac68e4f458996133c7a24d4d9a9a4cc29d8c1c9276137fe3df83031bfd52ee85994baa5ab119c3c586fd0e9e1a948d555258f822e8c70c904d276e2cb4a9253638f6e167c9b154f185ee0a5408250af8f6614dc8575541a54a34c278acf4f23d54bbe3df827106b204f409f8f071b564bbc0ce8f14a8f34afca3c4f15855651faa3ccea91c4547ae17b826f23d54da695693689ae735cca19539da04e4e74a3c8d9f2786515ca7790751e2a3a32a4ccd9f144141163ab83c30d3241126cbcd971b895256698949528cd3cc679893ac9b4f369c3e04f1b8f7609c41b48f1b29313d0e7a18f4d1e6226d4aa04e838f660fdc28f928ca2e71e2c237853b228941ee3ac858127c2119484d93f726a135ce6258ee4a21f1bf4887551ba10240227edd2ad171d519e83194669b47368c8da4e0b830e1f32958c7b52562382a66dd2a526313d861088f60a097360c7814f61806253da768cc4b1da1470e5de9528a9cb34c4a728b952a522e9c9be9067188253fa78acc4b18863b926b1cd63164150763ab848f257544969be9528a8474184a119124a9cb2eec74894e4a0bb2b8c3dc905d1de14f763dc93dd0f5d401e93090511d222e8a956ce19255934f66988ef9254a34f48304e0988de1d641e185431c1147261dd91c8a663409c9984e498f6e00cc7245535aa6a1f0c3cb87bca31b37bc7d151779aa23cba9b5d36b22ed3e5e59e8b3f254a094c32f90471f2d4f263d78943239e4ef26b1cd6327913e5e9b58f969bd30a1c1448de8aa6f182ca9b4de99bd21ed261bc2ff020d54ee9db95239786548a6f4ce9f1e1136368e292e4a6231a449884f958afa3e52907cc4121c1417e348860b20bd54de3c595369fef1cf47fb5541a77a4dfaa97c37906ae3aaa936c67d1bb932163058c84a50b4a147d34ead97863ab29dfcbbb1df5537e50c94df277e49b26f1c6191bc54bfe1ac92feaa6b54d4a9787b52a824a4c0b5920f294d4fe61ac827927f1550694995412a5e1ed46c687b302f637a4a9d92909b1b54bc3da8d8d186e499c0c1817b1e1a54d41ff87bd231a182c34890070f7e1de47858f41295a5074aa087c12a6a1ef48c6860b186e3634a978f0b1e8232143db8f1517861ed4036806b21021a44a5691c316362b3c6ba8f370d020ffc9338f0d03063d8480387bf0f2e2e3c5a7817b1e662e8c52287891ad22804825541da83a3fd4701861f19c2336c7ed951b1ed9412e4a08dd3165a412c797945725d638f481f92af209a408470890231d5a2eec9db92d1224e41d49ca90df15c93bf677e87bea00f30dc3de918d0c163634a9a86910f825504a9787b51e16401c7a0806b1d3e3214a5687b71ae600cc6f7819b20f53bf63568efc986f54bc06e87b4a31b54bc6c6918d0f761ef43cb93871e1554a677d9528a31b54bc06e87b49b1b54d43de86912a821f041908ba3165a54bc52287b523f604dc09e813f0f66285c5008f3507fe36348c68c370f6e2b342d38d9d22e63ccc305944d0cfe3a0c0b589411ba6412c797945725d653c41a0833f067a2d3c642934b25aa24c47a090e51e1a38648679283248e2f0c6728b1b1c7a40fc9838c45225a353471694ef224e4b446a2904d204238448118ead17764edc5c887791d524f3486b9048a9e354bc3da81370f663cd45008a171b1a291461b8acd1b3a3a0c4a08dd320963cbca2b92eb02d61ef43db91730cfe54d4a26860b1e6604f43e09541027e46342d391fb0d222e8c59694f12a5e3a0c4a08dd30f6a05ac3de8c370f6e45cc33f81370f6654d4a26860b1e6604f43e09541027e46342d38acd23f61a441908b2d0e7e542413890cf1d462f0c58d8b4f23ba4b5449887930f2a4fc4786818502ee45a497387831b9646f4622928326b64bcc1aa912d15ca4aac6a69032a9e3510c56b94cd29e240fc5a791dd26964b5478690e504e238648678bc321aa3e0c78687b70cfe182c2d383ff0d223fd4a4586232205435658d94ef224e)) (q (ReplayFast.packedGroup 6 0x3674a7194d329e6515c975846f0ea21efc3dd87970f860d643ce87b70b4e2c745a7878b165a350407180e11b564b344da948925fe47ec09f92ef1e0e3a0c7b78ba1033a51fca0f940514022e443df8acd0f6e43d49bf94ef299638f49578d79275a3bdc6b78da316624b447ad8cdb1a624a94a3d4d418f7a1efc84194a70f5e250c59687b30f1605ac566879b148a54d44e38f35142e36046ce94e329a653cca2b92eb00ce11bc3a887970f861e543c9879d0f6e169c58e87bb17222d3c7858d411f3e378450091fb1c5a4364793923f29de4cb46f983fd0a424af471e92af290e1d443db85a7091e1cfc71f84c5253239c470d867d23d9521e4da9489290e2b9434685810bbe3bcc73d83c1228a39c4696934725de009c8df90ab0f2a1edc3c9878b2a6a11bc3ce879b0f5e019c91f92bd1f3e1d442d3868d0b0207dc8d591c91ed637f48a2809f277619c467f8e891f81521e8bc90f31f062cc496894871eb53e5e3e08ba327aa3864596816b216e45548fd813d1402516c3d789431f2e34ac28e8f3b1b6e3c347a592911be6089c95a928c9f2f29144e387b31e6a285c6c08d9d1aa23cbca2b92eb0f86534c71694ef1c7a4abc82690211c22408c82193b725a2449c6d18f511ade545c7cb912129122b94a0e89b4a8b72b345229535138e1ecc79a8a171b0236743e18a011aa23cbca2b92eb027e2e443df82711c322cb41ac8b4f07fe150c85e945b0f864cc4716545ba9de38f4957904d204238448119043276e4b448938b3d24d20b1405f947f28b608f411c928923c63c228aac7970f860d643cd879d18f64fe472f822925114bfe03387c321ba4bfc8aa92e0a59b03840718dab0ea21efc1ac8e3f242e03e407e92cd1f72067478350838f761efc3de90831cdb0dfc3cd87970f864e4c1ac8277026e089c1148ff92452499c0a28fb71f853bee87992c11add420e8418ae30f6e1ee47948acd2a6a271c3d98f35142e36043de879b148a367481c872b0f2a1e4c39787270b3a3bec3e1837f163a1eec5c887bf169e45bc5968e6d270e05ac0728f0b1f3e28048808d511ea23cbc9f79457255e3cac89392d12a4a43cc8bc8e2d2886534c4a18f2d8f721674796854323ca0f0c75885791b1a4db2736c7b90d1a16743d9878b1cca376c3d791fb00ce402a841c7bf1df61f0c13b87bb06b21ecc1bf87bd0f361c9c397872b21064ad467390c3045204f478a87c0a1071ecc3dd87bf2a6a420c3e187bb0f7e46a473687bf0f7646a43e194a70f5e019c98692ef1e1539b69ea91eb03a6074478450838f824feca53918b0f5e019c8418d411cda50aa841c7c304ee03d407982ef1b56420c9ac4d41a94e1ebc3d9851f07ee3a0c6a08d0ea3531f0c07a80f31b5646a49ac4efb8f2e1ef2857d46f0f5d376e74187b90f6611bc3ac85811bb646ac70a8707215e381a624c0a11e9549fe3de80671e8249fc3d74d959282365462487aeaa2325043d78d792a225382a43d4671a623e5ca1952dda75a50cca4a5025858a0b1c99592689fb347147264e378f7209dc1ac8e37199618747ec94ec9cb347ec7414fd79fae39649395069a0d2409496e9023290e3bea881d3ad2205312e6b190f31896310c9b54ed19ac643cc76893aca5630a1c14482ed25613f6e7ed8b909b2754b46c94edda992364aa96d52d2991538ea7194c89c5f34c48b45281945a4a02a80d5011c5d412e3a8904aaa774394a9d5169a5a251ac8b44f83a24e368c7998f82aa772e3c961953a9c971efc23787510f164d1c72591aa99bf2b9489053538f721a349a9508f95c61ee4777908e995b49bca544d3da4c2458c69e5523a5a22cc46a28d31209a51aca914c45a09a4b446224cb1965a4482765d37f224154ee957953a988b4edc69ed0212086408c9efc79d1c21332e13890089faf160474d93f71fae332a9fcc22727f1336e5c88f5b21ae336c6985057a9a2415a6b7cef71add419e57293ad26d14f0e79993c2aa77449c968953aa1632c6c6b18b31205a4b448588f5aa90f2edca4390669b6336c43dd500fa01e36d26d8cdb11b8a4f7a94cc1370f661e2c23791fb1e1a483494c50b5a6fe42d2858d0b1193a34f298cd31918894286850866b2809358e5718d629eb71efc5c88f5aa1632c6c3dd8d31216234f65718d3d0f7138ce2288fa09eb7458ca2a90211c22408c8218ead1c322e848b34e2b8ea21a946ea86c71c55446e216911a9ad73b8c41a8d6aaa771efc5c78e912a7534e62c083c30d3234e47ad8f0d0a9214e47198eca995f12ac262511b8856377a720c7791c8236d2954c7b52a1243740bd84c0a583312c62192c09a1b343478e53d5a7aa4e1a9ced3ef273a4abc89392d1276e41448108e112046410c75690c522ce52fc65dcd3122073bdc6b78b30a41f4b449db90512042384481190431d5a4c149079166aa133c3429f90dca70b4eb477b90d6a89745e4a259384a2434e548bc95072242435c9578b1d209a3ccca8450d7a1e640cc6d190d6a11f541c847949aa9173d0c84794d0a2d335148b44fbfa99a3efc81992af209a4084708902320864edc9688da321e6423c6b74f83963a43ca86acb1d26d140ce59693e69d472cb47515231a7de4da286bd2af21ad54ee826953aa1af413486b5233a72a41d48939233209a4084708902320864edc968923116a22cc43cd90f3148a) (ReplayFast.packedGroup 6 0x3ccc99894c929e6515c62184631df21f045d1827128f63be45d187c10f7e310c64e8c99254254d43d984630a3a34ac56689c71e6a285c6c087bd26721e6c5228d9d0f6e169c841860b26625324a79945725d619fc93f816b0f721e5c3e187950f261e745c88b4f216e45545969101263a3c342a18df328621ebaa3dcb1b28f6368491d89b525d22144392932b1c6624c4163943f23fa4534973924525f551ee64e8c99254254d48a39395138e36045228d9d25d6492c9bf917929de4f0c957904d204238448119043276e4b445969126a477271c6d089b5091e271c26489311cea50fa8a1c94122853be6a9a87b31886118c8a38c9d159a271c79a8a171b021ef499c879b148a36743db85a72106182c99894c929e6515c975867f24fe3ccc0b587970f861e745c88b4f294e1e2ca1787af1286473c6418b2d1df22cb4a9a87b326721ef43cd87970f8605ac3db90830cfe169c305927f1886118c3c5942f294e1ebc64191cf12861d448a38ae5159a29144e39331299253cca2b93951e6a285c6c08d9d25d63ccc3ce8b91169e48ec4da947b24964dfc8bc941b255e28048a38ca10f7a1e5c3cd8a450f3a3cd45a78d79275a526c89392d11eb634c459894d1126235ca77ccb1b27de4abc77c8751148a28049f34ef9936a51ec925937f29de3be44988d3a98872b34a9a89c70f663cd450b8d810f7a4ce43cd8a451b3a1edc2d390830c164cc4a6494f328ae4bac33f927f02d6310c3a887bd0f6e420c33f93390b4e182c93f8f3302d62b945669535138e1ecc79a8a171b021e6c5228d9d0f2e1f0c3ce8b91169e11bca53878b285e1ebc4a194d329c653cca2b92eb272a3fb49968c83165a40fc95791ed17222d3c5728acd0f7a4ce43cd8a452a6a271ca53894329c6534ca799457272a420c799879d0f6e19fc2d3860b24fe3fb499687b31e6a285c6c08d9d25d61e5c3e1816b08de1e2ca1787af19062cb481f92af288211bc3db873f259a40747cf8caf234951064da94410f361e5c3e1816b08de1e2c3db942f1906182c3c9879d0b4e19fc3df915523f64b6c9778c3b01c6446491f9299241a146c290856123663732a20cba1140243d4a209454a3db2c6c8f6943720ea26d4893948925a2492c85a8f5a98872b9456693951e661ef430587b90f2e1f0c3ce87b70cfe2e443df8b4f0f822e8c1388e19165a310c3df8e190f7a1e5c3e1827115ca1ee43ca87930f361e743d98b91159a1edc5a7915523f638b48908afb265a4c9495e83f71d060b149e0931c98872c6c9f792af209a4084708902320864edc968912720ea545c62193252176391c05f82c51f2537366e6933a9907127c6415437a2c250dca0251ed88de1edc39f91c123d93fb6a5387af0f661e2c23783f71d064b847f653e795ca2b349ca89c71b0236749759147193a2e4426489311cea4cc4a1f95011af245e4a778ef927ce4abaa3dc9c71b413be65668ae522f21ee43db93ad1df62cc481692d11eb634c477c92a528f645fa91dd2cd24754bce5c887bf265a4a849794f43a89a3c0c738545597221efc4e3932d2a0e449c9688f5b276e34c4a2a8b3120423d0c708943320464eb482192a122c244e46bc8543291d46766b7919ca63b1ecc8fd931d0a6e457298ecae50f721f0c56687b723f638b498e8e252241467659893cf1c5d4ce63d987bd0f6e420c33f87bf06fe169c3cd87270f2e1cbc39187930f2a1cac3e1827702d6039417b93390f7e0bdc0b587bd0f2e1f0c13b87950f261c8c39787270f361edc2d3837f0f66420c33f9535233a50748578d5f07da147c305927f201647ec09e93631d061dd46e58ce526ae36c48598d7b1a96460c8d7519d81ca05ac3de87970f861cac39787270f361edc2d3837f0f66420c33f87bf2a6a46743dc5339a6721ee4305927f268e45bc8058f9f23f64404a4290891b8a34a428f83f722ba36ec6a18e57231635547f98ea11c6a0a34627508981ca05ac3db85a70f6619fca9a846f25ee42243d7806728de483481590a71f3e3b7c8fd83c11ada147c7f8908b0f020fc468c8eff1af6487ca50803509b6396a99cc0e502d61f0c3db87bd0b4e1ecc33f9535233942be23184c9232e39d478690aea33b182c93f900b1f3e47ec96d813d1e2a46728f6c7b70b4e19fc80e856123da3564680501d9a3a40748784d018f6e34049c55069972241a43df523baa6a05ac91d8d6b26723e7a70fc5371c3d3e5e8808e5e9f6f351c6e250838f7e1ef43dd879d0f361e5c3e18359210604dc9fc917b00d601b474f8f6f25123edc7fc814524cd420e3de90830f2e1f0c3cd8a450f3a2c743dd8b910f7e2b343db8b4f2a6a271c3d98a171e6a36046ce8f970f722b8c794903928b63e5c3de87bf2a6a1edc2d387930f2a3b543d7806702d61ee43d987bb0f164d4c3468d711ce24d1c6ed91fb22a9516e3e08ba3270e3864596816b22aa516c4a18dd329a635947169120a2f71f0c86e8e69187a08a40a3938ca3271f0c0b58d890f5e1a4409b8ccb0f8252bc3c583ff0a863234a1491930a3a38e40358f4100da380c30e917a9c734374734814918793b563d9846f0f721d5c2a192f70d2e3b5490c83f909d638e27cbc7b30f7e1eec3de90830f2e1f0c1ac879b0f3a2c745c88acd169e54d47cb94a70f5e250c56687bd21061e6c5229535138e1ecc79a8a171b02))) (q (q (ReplayFast.packedGroup 6 0x3d44a10947c993b1ecc275851f07d23faa788c7b70e86159c7885421a9a629149bf8a0121e9505e2669417076a5082a3ecb4f159a1ef43db85a70e864b5c58e89c71286538ca6994f328ae53bc50b8d811b3a4bac96192af02d61ebc03386a517464e04982904d204238448119043276e4b445969126a85f1ef484187972a6a1ecc95f86a50d822cb436192ad159a1e6c52289c71e6a285c6c08d9d1286538ca6994f328ae4bac5d186ad0e563d346c58b4f285e186c498943f24964dfca3e87b70e8635faa3ecb1d29de38f46ee8d6f1b462cc48b48d31292a3d44a8b941d28f950be3de90830f6e1e5ca9a87b30d4a2cb436192ad159a1e6c52289c71e6a285c6c08d9d1286538ca6994f328ae4bac5d186ad0e56123c7a68d8b169e4b1c789867f0ce624c458e8f4921b650fc5728f5124964fbc9bf94ef22f2449c8b48d3116623bec5008d789bbb1e6c52293ad140235e26bfce771e2133ce3db85630d22169c3a18cf31eea05ac6bf528f806a3cfa689c16b01ca402c7cf9100a17b1ecc23191fd0a860ffc85e8ce69e471d0c68e83b11e46402c0338f410f5e150c9884e778f6e19fc869867721d639da788c7b70cfe371478891738cfe0fac31c4c9f8f660fdc64f8c97294e11bc3c591730f5e4b84a374f219c5a402a6e7c3c30a861a4428f83f71b16437c6e78fab199a19d4790843f1a261e0c9478ddd23f63fa299ccd4323f949f63bc867f0ace49f270dc7831c3545de5229457140245da841cd8b159a1edc5a787bd2a6a271c3df90830cfe4ce4a178c99193a34ac8a392a10c163ccc72990831e661ef430587bf1b1650bc64c8c9d254254d48a38d2b26721edc33f8b91159a2d3c4e384c90b4e1e6c3cb848f24fe4cc452287c3126205aca648edd026e485c6c48d9d217e3d9491e87af12823c340bf923527b21f045d187b915ca3a6c1b48a0116363fe48af835528ae4aac85492eb272a41d491c90412a024abc8bc904d21e64f3c96893b7260e384481193b9277d394e4da816b19ae36648fc85a70f361e5c3c987951b42532476e927f148a1f0ca1d8d9d2982394c09b94570f5e250424f8f6525d61a44642950902fe24c420d91b125961f045d182711d360da4500923d16363fe4596950129de0d5489393ef215245a480c8cbaa597182c2328751259639d488f842b258a39129dccbb7165a4ee27e8c543232d42a63e0912d21520c3c81b5235891e1d446b54d8ba526362c3e1542fa1063ccc3de860b26721edc33f87bf159a2d3ca9a89c7285e420c3de860b26721edc33f85a70f361e5c93f87c3246a1edc3de8fd10b4e54d43df87970f86485c99c8137159a271c841860b26623b743cd8a451b3a532433f927f0f2a1e4c7998b912696321420d8f1b0f2e1f0c09b879b27f245ea78dcb1b27fe1f041b48f1b140236d4878915f18861814300945714323abc87a91590f8238645d187c3159a1edc3dc8ae525164c9481c9395165a40fc9195235a9821ebaa17c9b502d6335c2d3879b0f2e49fc9988a450f86394ca648edd026e362424f8d9d1eca1ebc4a08f0d26963214498942f0f822e8c6658e1914022c6c78d915f193645845969457292248d4975901929de4fbc8ce542f8f5e106c348860b285e1d447808ec31b8a446a66bc7bd0c1619fc66b879b0f79335ea5885a724fd4ffe39f942f0ea24ffa7e8d0830f7a182c99c87b70cfe169c3cd927f29614b06a8392c12935403e8078e46a7271f0c09b8277272638ec114822702963f42621c7b70cfe169c39f91371886123ca2691e521ee50a468c872519ae11a480e4fd99fb21ef2621c7b70cfe168c2ad9156a6731ef43db908317221efc5668b4f2a6a271c3d98a171e6a360499c879d0f361e5c5228d9d18863ca43ab8ef9193232748a3846325423ccc91d9331299253cc925945726fe4baca658cc10f6e1ef499c8c43210654d43d98ef9228e1e6c52287931e6a285c56689c7294e3b8c3d78943136a473c49893c314023bc29e1cb91169e420c5669535138e1ecc79a8a171b021ef499c879b148a36743db9331299253cca2b92eb1df2451c2318c430eae48ec925937f29963ca4a5389430f263b8c4da87af239e1e5c49892031dee541c9e192af1e661e74a6893cf25a23d6c6988b2d166133065d18b2d207e4abc82690211c22408c82193b725a2449ca838ef7275a28046bc4ee38f66118c3ab87bd0b4e19fc2478e3f23824cac7718e1f0d661c1c38086e3078239f495b94291ab23e746608d469df3310c5669535138e1ecc79a8a171b021ef499c879b148a36743cb879d21062e443df8b4f1e664cc4a6494f328ae4bac77c87c1174638645968d5f0f66310c84187bd142e4ce43ce87970f362914a9a89c70f6e169c3059331299253cca2b867f24fe3be43e08ba320f22cb40b587bf1c322b3479a8d811b3a4bac7998f290f862e445a790b722aa3b947168a01299640fc957904d204238448119043276e4b4489395071dee4eb49f98d79136a36826afcb1b27de4abc82690211c22408c82193b725a2449ca77937f140243d29f9c7b70f7a169c33f93f3138e3d346af8d79202a50b48a184292a3d3be6346860b0eae1edc2d387b30f161604779933aa9773f2ca5d921c98871ef499c87970f861e6c522879d0f6e1ecc79a8a1721062e443df8acd169e54d44e38ae50c16) (ReplayFast.packedGroup 6 0x324c3db874308ba15747378d1124d9324e87b943f24964dfc8bc90f3165a55027afc7b71afe420c22e8f1123e22c745c795350f7a169c66f8ecd091e3b2457287970f664afc7748ff727aa2e8ca0a8acd0f3629144e38f35142e36046ce87950f263d346c58b4f1ea23d7c7a887b7210611748f88b1d171e54d42478ec915ca1ef47fb8ba3282a169c76687b3159a1e6c52289c71e6a285c6c08d9d0f2e1d0c7a68d8b169e324c64786190aba4904a3c933112624a1c7be8d111a3a43f4a6494f328ae4bac87287b307ee462c97487c10f2e1f0c3ca87930f6e169c3a185430d22466c8fe8d43096e3e447ac843b02d6496c16b86731b6e4a3c7bb51fd8f66150c1fb91fd27da18ec27d8fcca1cb50fc925937f22f2439496192af165a483a7afd0f71286534ca7194f328ae4bac498943f24964dfc87292c3255e2cb47ced17921ca483a87bc7b30f7a47942a1869107fe471493990f728523e748db8f5f0cfa3f3c8949011096e4572907d127241d3c46a9a848f21061edc6bf8cdf1d922b943de87970b4e1ecc95f8ee91fee4f545d187c1282a2b343cd8a45138e3cd450b8d811b3a1f0c3ca87431b162d3c9568b2d1e22545c1d884cd1cee40e40b58fad22aa2c7462c902726624fbc6b28e2d22f243948798f832a453c4684195350f7a337c7fb87970f6e169c3d992bf1dd22cb4956848f1afe3b2457293d517462b343cd8a45138e3cd450b8d811b3a3d346c58b4f1ea23c443de90830f6e169ca9a87b3257e3ba47a88cdf1fee1f043cb8b2d0f86485c9568d7f1d9a123c9ea8ba3159a1e6c52289c71e6a285c6c08d9d1e9a362c5a78c93191e51e499889311a3a5324a79927d28ae2c7497593ef249250fc925937f21ca449c8b48d31166237746b74f1199e61ebc4a191cf29a6538ca79945725d64e547888acd0f7a1e6c5229535138e1ecc79a8a171b023674a7194d329e6515c97590831fee1f043cb87b70b4e4afc7748b2d0f860d64956848f1d922b945d187431b162d3c68f83af25ae05ac58e942127de43948bc912722d234c459890f3265a45548fd813d1d0636ac95a4f11a4e643dc498943f24964dfc8bc941b1e221de458e90e5224e45a46988b311df62804a064f119ea2420ca9a87bd1fee1e5c3d992bf165a2b343cd8a45138e3cd450b8d811b3a538ca6994f328ae4bac9ca8f4d24964dfc8bc941b174611746c58b4f193a3c446ee932d21a949263d990fd1a3a15749208d2525d21d0c22e85432a3a49247b390e904524a22874d4a70f821ecc2a18d1d21fa49248fd8f0a99bf1ef484187b70b4e54d43d992bf1dd235fc3cb87c3091e1e6c3a18d8b0e4e337c3d7806721d251f43e0827d200e325c64d8f2302d60394986813d027e3c1c7cf8f4f1b56501c859911ca00f2b343db8d7f2106117487491f1163a1ef43cd8a452a6a271c66f894329c6534ca7994570f663cd450b87af1b161e5c2d392bf1dd251f450090f526fe53bc5d18b8f1b0236749758067239e2d3c7a892c3255e24c4a0693ad1ade368c96893b7200e2cb45988d3102d64e048b3937d238551f603387b3091e1d0c22e8c9f1ace51f468e50e98f7a1e6ca9a87b319be250c3d78067239e1c9c84187b70b4e4afc7748d7f0f2e362c5968a0121d229144e394e329a653cca2b8acd0f663cd450b90f526fe532c3e187b70f7a169c90b92ad1b02367497592bf1dd2123c3a1845d169e324c6478619295e493487f855d248251e418991a917462b944989179281a4b0481993ad248a409414582c7051e0a4416291270dc24f1c99292d1163a50cc6a28efb28ce4772922d18b248a3e449738d431bee464468e8ca9098543a687487b32a6a123ca0b93350f824fec64f9164a1d343dc69083fd21d21ecc3c5846f25c251ba874c7c10f2e1f0c6c5816b22aa04f478a53358f8646a499a819d239b089c96951dda0c241348ee4df78f660fdc74192e11bed337e39387bd21061edc2d395350f664afc7748d7f0f2e1f0c247879b0e86362ca5391e50a861f049ea827d062633cc649855d248251e4a038d1d21fa49248fd900aa80f1edc1d891231ee949263d983ff27da36ec9244cf38f6e1ef42d392bf23ca49cc1ff86910a86471487b942925ca46dc7af8fcf19e6501c808551da94e1f042ae92410dc2462c16392451f224ce697393389dd31edc3a187bb0ef219fc2b38ee8a8fb48348cc53359a3e3c1c99a4d7f8f7a1ecc84192bf0f6e1d0c3568d7f21061a9435687bd0f664afc3cb87b70b4e47942a191c51d5250a484b83f927aa1a4493992e5236e3d7c7e79011076e33cc68e4d7fa85e1eec3bc85670c1635faa17d42f171e2b343de879b148a54d44e387b31e6a285c6c08d9d1286538ca6994f328ae4bac84186a517461cac3cb8f4d1b162d3ca3e8931287e492c9bf951d0ef21aec5968b1d176a53bc71e92af209a4084708902320864edc96891271ea2545ca0e8cdeaa3b2b34a6587bd0c361ecc1fe8b8f0f3629144e38f35142e36046ce92eb0d4a2e8c39592bf091e1e543c987970f6e169c3a1845d1b162d3c64e932d2a3a1edc3a1845d0ac647347b6866f21d1547668e91910762507473b8fad15ca2c74299917929de435c5da951d0d7a19f47b8547da85e2e3c4a190830d5a1cac39287b31e6a285c3de879b148a54d424787970f6e362c96383af282e)) (q (ReplayFast.packedGroup 6 0x964a7c82fd27ad478e58e94ef1c7a478c3cb87c31b1605ac3cd8e0f0f8209c41ac93871cbe04fc09e91fb0f663e7c3938f1505ee1ee4a42868d1a520fdc28f90e319923a846dd915d237a350c6cd8dab1f1a462c1748dfb23b5478e8f18acd138e1ecc79a8a171b0229146ce8d8b0f8645dc9758e5f288653bc71e9181255a28048fd8f9f136a2d3c3de92e71d064cb48ca90730ce219cc33794a31b42453c83594511af24eb477b8d6f1f062cc48b48d3120aa49a4a7c80bf05fa52828f1ce631b56009c8f18c97202a3d4489391691a622cc46b795112759478e68f8acd1b021ef43cd8a451b3a4baca778e3d0f2e1edc39d85a71b162d3c996919520e619cc8f18c5b1bda08aca288da124e22cf46bc903520cd54460b589b5138e24c46d09511281a49ac4a154a1824652828cad32d159a32d48ca8f5115ca449c8bc90e122d14b7659687c3255a04f48fd87b31e6a285c56687b7169e1ef4a0a8ec915ca45e496e87c304e20d6497383651d064cb48798f83166245a469892691a5e0bf48eb52dd9cc636ac68f91cb193a4cb4a028da121e63e0c6bc8b3125ba45a2707c7b32a6a1d44352846f294e49343c587af00ce40ac6418f9f23f6383a887c6a5221d440e6988d79220554863db867f0ace54826bfd0831b161edc3de953508ba1d0c2d3879b0f2e1e4c3ca848f0f8635fc264816b287a36243d791e519c250f43de87970f8654d46bf87b7091e05ac6c5879b1b121ebc91a87c106d22e8c09b8acd148a271c6c98d9d2a5a4cc4813908322ea488c64c845d169e3f5474d8ccb2a163b241408b8f23e21ee45728b1d29be1f0c91a93871c71537e50c94df28ae4bac596920126fe280487a5201a72a4802670c7bb212e1de42b394db1d521b843058ce10e2e33ac38893cd1a1245f49599419098e109c642543daa6a35fc26487bd0f2e1f0c24787950f261edc2d390830e8611743d9846326564afca1e871d0f824c8c3de90831afe1ecc789953526561c4438b84c9287a118c3db848f02d61e5c3e187950f261e6c2d387431b164e1c7de95351afe132484187b3287a1ef43cb879b270e3c4c5668a45138e1edc4988d931b3a54b499894f328ae4bac5d18a17091e45d49118c990f861e543c985a708ba3d346c58b4f1c623b247668ae5272a381ca9a8b4f1b16420c22e87bd0f2e123c3cd8a451afe488c3db89312662285c4e3952d29e6515c26487b3287a1f045d18acd1b2636749758f130f8605ac9c38e311d922b949ca85a726561c4438b91750f2a1e4c7a692170d9242f459687af128650fc8e7924b26fe45e48aa851d24461f0c56687b723f64404769853714023164712940d2836541c9d691272866415c8b44e07971e47c458e8b2d1c0e13243d9943d270e1f049958711257e118c3e187bd0b4e117485e83ff0a8643dc1408e271a9e31ec1148e689c0f50fc925937f24013ef63dc8757232e4ebc70f8f0d1f3e45f47de8e071be2375c07a82ef1d6619f48c591a1027e3a72991c7bb212e1de433f94db264635649c89187279a462c684917d1c3e14dc9748f8f25ce18f47f25201a2f24804890903318824abca5e8f9c9c63362c6894f13aa6a4cac23184c9091e1e543c987b70b4e1c9435e86bb1c3e39d48be87af0cfa3c4c718913509d600d46839277235a32f465f91b69aff1ef43cb87b70b4e420c3a18d8b1afe3ca466f91570f721ef43a193af0f2e1f0c09b87570f36169c6c58fd50f82359c34693530b021ebc95893f71fad3ca6a9a8d7f0f721d5c3db8f2915c61ef43cb87c30f36291424785a721061d0c7a68d8b159a2d3c4e387b3142e3cd495f941d1b023ba46ce9039285e4ebca428f2d1ea2405493e8c9f1262250ca1f8b1d17464e1c998952d1e4250ec500917928ae50348798f2b275a368c961931f25a2519c6a2946b20a23bd48328b2d20c13c86a698f20a85f1ef484187b70b4e54d43d992bf1dd235fc3dc8757091e3cb4a174d7f8f7a1edc2d390830e86455c3de8d8b21061e5c6bf8cdf0f861e6c3db8f111fee4f54a5587b721061ef43cd87971afe362c66f8f111fee1f049ea87c3026e3a6c140869119e6326c1db816b29823c2c734950901f630f48368df328b933ce3de8d8b0f2e1f0c3cd8cf329822502679cf51165a1edc3de8d8b21061e5c66f845d0f8604dca9a8ff70f82332c8f88b1d171e3a6c1408369091e3b245728ba30f3629145668b4f138e374ca6994e31dba367467987b70f86353c75582291cd133ce6798a1929be515c97593ef255e3e7486e8e69187a28040a19280a95753043d751578f761de433f85670c16455a788c7bd0f2e1f0c6b393a30f5d359e22e87432a6a1ef47368d8b0f2e1f0c09b8fd50f82359c393848f0f363c443de86911b161e5c3e181371faa1f04a9a8727091e1e543c9879b07ea52ac2359383298e1bdc37c8e132336377c33a93a31c5152ae1fa87bd0d2247943e181371faa1f0492691c524e634646ef8cd5295605ac6c44f119e8e3c34072926699bf1edc2d3909b0d4a1abc3e08e9b1dd135fe3de87970f362914a9a848f0f2a1e4c3db85a721061d0c22e8f4d1b162b345a789c70f66285c79a92bf1b0236746bf8ee919be3fdc7648ecd282a2e8c9ea8ae51e222e3c8f88b1d1ebe325ca8b83b1099a40e47d6893118b24cc4a9694f328ae4e5483a92c3255e) (ReplayFast.packedGroup 6 0x11243d74f979f3e3e5a64bc73b02d61a94a408e0ea5bb1f0c3d9816b01ca344c70793869cbf54d44e38d7f136a36643db90830f6639649f48acd1e6a285c6c087bd0f3629146ce87970e76362c5a78e5f093e039407080e31baa1f045d18a011aa23cbca2b92eb25ba325c93e8f51163a54e45c78b2d27de4abc9f84e59938e3682a9cc7c31b561ecc1ac9539256a39629f8d0f526fe53bc88152dd8f7a1e6c5229535138e1e5c6bf8e5f2106127c3db873b01ca37545008d511e5e515c9c38ba30f663cd450b816b136a4b749f88b8f27324fc45c7932d159a54d44e387b31e6a285c6c087bd0f3629146ce8d8b0f2e35fc72f9083093e1edc39d80e51baa28046a88f2f28ae4bac5d185a7136a36645a7867f1b42434c76f93e924162b9459690f51d954e6658e939926fe4cc487a53f1a5ba2b34a9a89c70f663cd450b8d810f7a1e6c5228d9d1b161e5c6bf8e5f01c21f0c0718dab2106127c3db873b01ca37543e08a011aa23cbca2b92eb270e2e8c95f85a702d626d45a792ad06b209c4a9c93f11cc652a459691fb28860d94692819d232a362c8c087b70e761ef42d387790cfe434ca6d95210c16453471a9049288e18e468e8e990f5e34b47c48db8a32b2c74a778e3d232a41cc339924318ba37b4a2892711ea634646d18b3121b6543c8b44f899f12441a96ecacd2a6a271c3d98f35142e36043de879b148a36746c587971afe397c841849f0f6e1cec0728dd514023544797945725d62e8c4da8d99169e158c2b392dd280a2c745c791f921ea2cb49bf94ef1ea64d6a96ecacd2a6a271c3d98f35142e36043de879b148a367497590830f6e159c58e855d0ac642cc72f849f0e7635fc0728dd517461f0407087970f86038c3ca8793136a362c8c095390d861b4c3688b2d28862804a778e3d25b9397e5669535138e1ecc79a8a171b021ef43cd8a451b3a1e5c3e190831afe05ac4da8d8b0f6e2d3c7078ba3270e45dc72f92eb288628048f18b8f1962325c93e8f51163a53bc96192af1b4232a43de90830f661e6c3cb87c31b1635fca9a87b702d6383c9c38e5f23f646e465891e3171e2d3c64b8f5124fa2c7456689c71e6a285c6c08a451b3a45dc975944329de4b0c9578f9f0a3e45746a187c107ee36ec80a8a01027e04f46fc8ba30e76169c3958f792a221e5c3e187c104fa1c9c6a18c970f364e1c95f8d8b004e00b4a238dab1e1247543398d251b364b9463692d2aa232cb489392d1276e41443e187c104fa3d445d19511275a35bc59894e515c63d3c63191df253e333a654cb2d220532c68dc91e3171e1ef43cd87970f86362c6bf95350f6e420c0b58e0f270e280472f9443159a271c3d98f35142e36045228d9d22ee4bac7cf8ba30e76169c4da8b4f265a32c43db873b0b4e1c9c397872b1ef232a46818cf91a0a3f04338866f1cc132a668e8ca9224613046598f7499634e6458e867f21a63b7c9058ae519614e669968acd2996271c6c087bd0f3629146ce92eb0f2e1edc39d85a71b162d3ca77939922c232d465490730ce63c148358da124a635e49c25399a65a1edc3de85a7159a2d3c68e920b21ae45e477b8ae5275a37642b993991262250c9cf92a2a373478c5c787bd0f361e5c3e18d8b1afe54d43db908302d6383c9c38a011cbe510c56689c70f663cd450b8d81148a36748bb92eb174626d45a785630ace2c74a7791b9159a1ef43cb87c31afe362c3cd816b2a6a1edc8418e0f270e397ca2189c722ee159c58e94ef0aba478c5c7813d23f637e43d98f9f17461f0495f85a7169e1c9ca00827d165a473464b83f70a3e3d448ae8dbb224e350c96893b721c636ac68f802723964b9420d906d0f5e02240c391db1eaa3e32871cba3169e54d44e387b31e6a285c6c087bd0f3629146ce8d8b0f2e1f0c9c3917725d653bc71e92af20a205ac72f91fb1f3e147c8ae8d430f820fdc6dd90e3202a09f439390b314024afc6e592d325ca19cc4988c970f861ecc95f8f35142e2d3c3de9273239652e464e87af12861b2c9c0940d176a4eb49838d6f1c222cc4811937d277d47362ae856321663474a4291cd027e04f478393011a3e1ebc988841b239546e68dc8c971ea24b0c9578b2d1b42440a8dccb1d169e271ca028f53165a4d6a881d12725a24edc82890211c22408c8218ead218a440c8b3535b9c7a4d6a7a9cacd1ade4eb46d08d789f1b0ba47c652d38f8209f468f8f0925a61ee47a9868d0782462c8dc82e91fe5478e3de879b0f2e1f0c6c58d7f2a6a1edc841816b1c1e4e1c5008e5f288604f48fd8acd138e1ecc79a8a171b0229146ce917725d637e45d187c1257e1cec2d389b5169e4ab48c08b2d23c61ef43cb8b2d0f8609c41ac92ad0f36362c5008e5f28862b343d98f35142e36045228d9d22ee4bac6fc8f9f0f2a1e4c4da87b7169e42cc2b186c30ace157436986d1163a53bc71e8f830da21b4c3cb87c304e2362c3cd8e5f027e04f48fd87b31f3e1c9c78a82f70f72521469483f70a3e438c6648dbb22ba3fac7278ea11b3633447064f83a5ba360c64e932d280a36846bc93ad1dee35bc7c18b3122d234c4a4a905520ee49a4a1991d715ca0bf48cf914f1c15478e8f187970f8609c46c5918106b205ac3cd8df90f6e1cec2d387790cfe434ca90927d0c164124a238c6b1a3a45cc96c91d91a5a51e48978ffb191a)))) (q (q (q (ReplayFast.packedGroup 6 0x428c26084cb095212947fe851f0a4239f484f510d8f7a169c3e1837b2106039488692470f82335c14382891bd23f0c809930c99af420c66b910d0f86491c3e081c90f7634dc072803304be0dec3de8e0f026e4ff471d920529ee3f543df530d9d0e1eba707c0e502d60dec707930d0f7d443666b87bb0f864434a6e93a30f8239943d7510da21a1efc3dc8c4d21060bec07280331c0a05aca248cd70f76097c3e1837b0f7a1ecc8d1827d192e1d5c96e9387290a316c7d38daf20163e7c1fb851f18a647ec09e915d1b76346ca2c8dc303d631dc6398d9aa21b1ee462690830066335c3dd825f0f860dec3de8e3727a61d5c3d9868d221a1f049c3900b2a6204fca9c8dc3187253dc73d8fba989b335c3dd8c4d29ba39b43df87c10d4a3c42736ce6d0f7938dea6e87c10f721d643e1813706f60bd413b81a71c764b9c2c08e36989b1f0c841837b189a35248418c4d0392335c3dd87c305ea46a43e087bb261a1ef26a4cd490f7e1f0c3de837b192d35263e0827d27613136a9a89c70f663cd450b8d810f86420c66b87bb04be2c741bd8a45169e1ef43dc8ae3189a1efc5c7848f283a1d5c6a48ba3270e28046a88f2f28ae4dd48278f2d0f5e250c49891cf1e4250fca7094a52a324eb47778d632066368c95792d1276e41445968b31260a05ac9f25305a60a44926a4c7b321061ef43dc91c11ae235249a992731ce24adc2df900c989b1ee4a9a8757091e335c3dd87c321061ecc1bd87bd02d631340729083006605aca9a848f0f721ecc1bd87bd211a51bc81590a7027a04fc73d83c11b86333c6928d71256d31363e093872016466409e8f2d2a621ebca9c8c4d1871335e66b921f19ae1efc22e87790ace1d0c3958e92a43f420c17d8033243e35ec39591f099af1f0c1bd8cd70f7a182c80d87bd0cfe1f0c9fd927f294e47ac3e053fba0361ebc39580670f8647ac03387c30f66420c71a848f0f824fec2bb929980ce0dec80592992331406e3de860b0f721ecc3de867f210654d480d944d1c9a10743ab92970e5e1cac75885bf28e1406e3de867f0f7249ec3d7872b20361ee43e187b3268e0d6484181a704ee0bd43de816b2a623e949c091d724fa34d280dc72b0f721ecc9a387af0f7a19fc93d87c304ee1ef433f837b210605ac01980e52a6251bc8a7901b07da1954a1681872976029c15f82c1264e3e9a8d4c7c304ee0dec8d491e89c6b072413b82f506f60394a4682f1033638d2a46d013291940b658d94ef22f22c6c3dd9127205a549c7475203a40635baa22c0a1013e5112a98c37b23d6344ca9887b8a4271f0c09b9193242630ec13c93e2a21b529c3d780670f660dec6898fed22194c360b595350ea2529c3d780670f661e2c237835906f647ac986946f05ee402c6898c97295e523478691fb027e320c0ce913b228a507c7cc5499a662271c91c9498a7d740447d351eb86f647ac9f5900aa5ef3654a315473a876367c623914728e553763e1827d29b942363dc87b30f5e423497b869709d64862846c7b90eae1ecc3d78543211a0f0ca09919f23cd47864a194d3138e50fca4cd49923c2492a80ac9c72912503480a92a29b2b36548a3924aa2ef54d44e39176a1072b343db8b4f0f7a54d44e38d8b210635fc4da816b257a169c39d879b0f2e1e4c3ca8a450f8604dc6c487af1282534ca7194891dba36748698acd0f7a1e6c5229535138e35fc0b58d8b257a1e5c3e18d891282534c76e8d9d136a5224a7181370f2a1e4c84187b7169e3f5492687c117464e1ca94900919960da414090c7217e05fc84d8b8f1c7239a47648a011432489c1148faf15ca43d4a2b8b2d2a5e31eca3192eb06a64aac89093611d7e4d92869c7bb1636425c3bc867f0ace434c5968cc31e66182c6ad9357126249fc9a591370c9e428488794b1218e42fc7b294b71d5250ec3e08ba302fe09c4a0a8ec928ae0da45008ff9247a4e8457292eb1a9a40641aa92ab246149360b587c31b121ebc3de8691026e1cec2d387510d4a4934a3a94811b06125c86392671a42186c1fd841b00da3c34a5c8e291eba546c33e84b31a2a4e0a7eac16b1b161e6c3cb87c31b121ebc34881370f2a1e4c39d95350e4e1cbc3958e6d01ca52c47ea92671e8201b49c38f0d1bd235849fb916d07ea331c71483bd19aa10fc6ef8d1524e611ac7e94fd58f8604dc7ea50a58f5e1a5c85252bd82d6420c3db87bd0f66169c39d87930f2a4af43de87b71b16420c6bf879b0f2e1f0c64b8ba3159a54d44e387b31e6a285c6c08a451b3a26d46cc8e5927d25324a79945725d62d3c72f9175228e492c9bf94cb25ba28046bc93ad1dee526c8198d01159a54d44e387b31e6a285c6c087bd0f3629146ce8d7f136a36643db90831cb24fa4a6494f328ae4bac72f914724964dfca658d8b0f2e1f0c64b87c102d64e1c7cb80e101c636ac5008d79275a3bdca4d903325ba14748ba8d2b17461cec2d38b4f06b209c48aa92b529522cb485e91fb02aa1ebc9468df329ce067469587b70ef219fc2b394db2122511c8978db904760b0c0d89312a9cf2c746b78da3166245a469894e71892354a680cb8f255e41348108e112046410c9db92d11b4635bc58e8f33165a449a95ec7bb19861de433f856729b649f43058d5b288e4af48378d0124fe193c79f845b08c6513c7d8917d0a6e3cec27c8fe3014e) (ReplayFast.packedGroup 6 0x19b498c93de997311743dd87790eae123c33f8567212e32e48958f49075e0f0433a930919d2502aa62c0672026531294ad535091e1eec3de87b90b621d5c94a8d811b161f0c03394c0a52b1ebc2a18c91244233d434b83c31fa24a547ab936d199a3ae48e2861519de19cc7e54c5b80ce05ac0198fa718b6029ca168f389b03362c6c04c45a55e31126c0d535142e4cc479a8a451b024dfc50090f49b031eec3de860b1e662914a9a89c71e6a285c6c0910d091e4cc4a648f2f28ae4dd4827953717461f043dc8757283a16c45718b1b169e54149618b2d224e4b446a291751c32312c826917920422b3c708867f1c7e408c82193b717224a0c35f932b1c8d312e59687bb1e6654d48868a45169e38648b48d3118962cc28bac7bb0f7e2e3c7668779276e41448108e112046410c5da917524161af46e29320989728043de87b90eae1eec2478b1b138e312c498943f0a863244a26922127b215e425591d2a137426c1388ecd0f7d54dea9a87bd2a6e1eea886c7c306f6443414382891d3e4294a5887b2a14b1f0c886827d0f820a1c1448e9f06f6420c85282ed1f8652c4a4691fb21721eba852c7c3221a09f413b87bf23461ee2886d10d0f860dec84190a50066039469b93fd0f7a420c3e1910d214a491c072816b28920bec0198e0518ea1ebc348825f06f6150c1ff92e703924ec478b87c10ea252bc64692bf0d4a1e2c93991c527c2380a973d0830f864434852924701ca05aca2482fb0066381463a87af06f61ef43dc92e71f56437c85e91f519ea4c529fec7b3026e4b9c9fe8e3b0392481462a5247a14a420c88687c306f6491c3d981371c760d9c1b192e703920dec0728d3727fa3922973d0a50f860dec09b8e3b25ce537484187bd0f7241ec3df85b11c6d41ee3e087b90eb216043469353026e0dec83d935108d649cca768641276a0fec3d7816b2411491e3e1908306f6491c3e093b10f7a54d4247910d214a491c9c387c30f7216c43ab941d2106355c12f837b0f7a54d40b5803305f603948058d131f3e47ec09e813f1b863e8c62a81992222333c68e90fd1cf636fc7f484a90981491e3e19083214a0dec923813729ba4e4c71d87bf029605348d192670f7203d407981c91b56385c91481992239491e85290830f860deca5387af091e491c88b87bf0d4a4ec43c587c31b4e4a6288bd10d214a41f4923d1c10ea21e2c3de87b926a616042d89273248e47043de953526a649cc3dc941d0b621d443c587c321060bd40d391171ae24b547388e4aa48f1efc96a94eca14b1f0c1bd90830f7a1eec30590a50392491c84190a50f860dec98d93b10f81491e0b582fb01ca491c92a82f10f8235ec974939b21664c5c072908302d649546bd92470f821ef4a578e3527461ebc646944d1ce234646c18fa09c6b491c3e0846f0f1652bc072816b06f6529c3d780671c6a40ac64192991f2e3e7c3df91fb1936500a98bc7b3026e4c5c9e9819b1f854c5e3df87790e464c5a98dd31b0f7e1eec3bc920d0f66420c85281c90f864ccc85981370f7a182c1bd900b27464cfc7a090590f5d4c6e3e19083214a0dec98d9083221a429490687b30f8604dc1bd923d2a6a1eec86487bca6374ec43e050c985ea123c09b81c90c160dec01980e527464ff4864931b24ce1ebc18c8f0d0d22509c91a93271b7a3dfc978820d2076430a9b7cbb3176a1c2c386870926de123ca1383c3272e4d0476792b2a33335bc9e7520da10642943e1837b241a46643e195350ea2123c3de87bb06f653a43d78067201548369d887c09b2f150c93c8d96a3331f0c84190a50ea20dec74387af27621eec3e187bd00ce54d4237878b0f26123c305837b02d603948cc8d1325323e7c9068dc7267a1312a74c78b0c16150c348905f29d142963e1837b0f7a54d43dc868d01ca4294884908305f603940198e0502d64954a2489b5165a2b8c3dc87bd0f76182c7998b1b221a2b3c6ba87c306f629145a79535138e3cd47ff90791f2e52c480591992436285c8bb813d027e510c6d08c69140240e4a7e9179205a3b449f7939b19024b446a28b31216634c46bb80e5034653c41468ee517222ecc6bc916324c24eb4a7f9068a14b1ecc09b94b12746499c7a087af1e1a429489983fb0b6246c2884c7bb0f860dec88487b3026e45743e083691b6a1f0c3d9813706f6380478680e524cd3806a9a87bd27461ee43ab85b1091e1a343d793dd07864b3c700936ca2bb1ef43d9813706f652d43d7816b241144263dc87bd0f761f0c1bd95351ffe44243dc8fff0f860dec80595350f7a1eec3dc941d0eae16c43c9848f221a1f0c09e9083027e370c09b91fb05ea1ee43de907921fa54d47ff868d0c160dec0b5803301ca344c8cc8f9f29fa445468e8dc522ba3ff464392e70f1646147308e7b07861f04753918b199e1ebc9648d9b0336453c1608f24a213460c80555378f721d5c2d887930f2a123c83c868d0c161e2ca9b846f22123a9495d8e1f1a19334e3dc87c1295e4d4c6b892b69c0338046698cd9238935de3df8d770ef203147338eeb1d82371263ac0e505f600cc0b5825f06f6019c815935d027a04fc6e18c74a3071efc3bc845d0e7a3bf43dc941d0eae123c3c985b123f6460c264846324ee130c1f58c7ea3071efc3dc91fb2306461468e85651dc23db468187150e1e39f470a4ffd8f72)) (q (ReplayFast.packedGroup 6 0x38f48938c44aa33362ca9a89430f5e473c0b58f35148a1f0c6c48a172a324dfc4989498aa332914a9a89c71286538c3e194e902d61ebc6c48f2f28ae285ca698da52106546479b8b2d0f763ccc8e78b91136a2c6c8868b4f25da4fbc95790290f7e1f0c8da827117222d3c3dd8f3316362cb43d795351286534c6d28a45138e538c0b58d891e5e515c97693ef255e54643de860b221a1e54841830300663b6c623914722c2371499d8ba3285234a41f68da921a2411c75381a31f8a48749e5502994022cb43dd8f33138e522479a8b1b169e35e49d694cd20ea449c9688f5b1a622cc4879893120514cee3dd9161228e37144ec89db09c2136c623860b00ce05ac3c58fed26765014a2886891a5a027ca1c8db91f8a3e9a8dacb91169e1eec7998b1b165a1ebca9a894329a6369452289c729c61f0ca74816b1b123cbca2b92ed27de4abc50b90832a323cdc03391cf136a3cd488687c117423fb4a148a01138e522458d87bb1af24eb4a669075236a43cc4989028a8532cb458d87bb169e1ef48a39161280a4bcc83c8ae5294954666c58b2d0f763ccca9a89c729d226d44a1948929c6534c3d78067239e2e440b58f351636443452287c3169e36246d28a171e5e515c82793ef255e54649bf8931293154663df87bd0f764d1c70c8a170f7241e45968f3317223cd458d8a45169e546489392d11eb64984698902116624f7c6b19023275a410c9db8ba31fda50145008d789c2343cc70853478f821e2ca5787b926a6524c9a385811ce250a41dd83fd1f6e53628dacba10f822e443df8b4f0f7a2cc48da92d1254a3d6aa74c7bb221a1f0c3de94e90f5e513494a8ff70ef2117439e94830f82323430592c71d524a742af8efd1d9a462c370827125d20b1ca618f8f26723e2a94ad53529d22504a6987bd0f761ebca269083252a44343c98f4d16362d3c4e387bf172247047998fab12622b948e3905f1b164a2a708cb4f0f7a4b0c9e78c44a5171f0c945836904e204dca718f37148a48f47fc8a0106aa457c90a945720723844a809239215244b418f90369c232e8c70c950525864abc82690211c22408c82193b725a22cb4893505f8d22182c2a1848f0ea21e2c82f92b71f2a3d1a8e3c7c1295e4ada8e0cd8b2a6a53a450b894129a63cd452291c126fe280487a51c1aa6a1ef488687bb0f2653a43d7944d1f562b9479987bf23821f0470c8ba3148a271c4a094e31e5e515c6e994d3238e2e4458d8b4f25da541496192af1d453eae3d783ff0d22182c64687950a86123ca0e875719220f0c7e893d91f56371468c85792a2a19346858e1aa38351342a18793091e1d4423791c11e863c0c3ca8dbd256e39d496f90031ab233147a28f4721fa0fb49b383f31f9a1e048cd54e98f8653a46c5816b1b1153a66c594e90e7a117495f87bb0ef21ef4305806722ce150ca26869107fe50345229535138e44343dd91672a5a3cbca2b9331204e471c3de8a1729d23fdc5d187c11e66420c94a8f371e6a2c6c3e18b4f255a09c45968fc915ca48449f791750f7a1eeca26873d08ba4afc3bc860b0f2a1e4c24793cd23ca45343288f451d52365c974951ca2eb2b3c9ca9075224e45a46988b3121e645e49bf8a0121e9503677e94b9238a474c9639073006a328c808816b1f4d459e50b91cf2a6a3cd452289c71286374ca6994e3238e3cbca2b9167142e2914a9a8b2d221a1ef4a748ff71746473c84192951e6e3cd47e48ae519724dfc49891e0a2cf459c9bf893123c1459e886953529d2420c94a8f371e6a29149769167275a24c48e78a01281932e65229535138e250ca718f2f28ae534c6e991c7142e1eec79991cf163644345a792ed27de4da49d68931140250327e4c73d0f76182c247941d0eae41e49d786bf0d864cac7e492baa2cf2e3ca9a87bd1fee2e8c3dd87790c163ccc0338b1b21062d3ca66907525864abc8b387bd1fee2e8c3dd860b1e662c6c5a785b1283a1d5c65c9175159e4664968516795ca3bbc87993cf25a24edc82890211c22408c8218ead17662ed48b3925b23ee34c483194651b6e41bc0b58f18a9d3362ca7487c300ce530295bc751091e513478192b6a9d3362c498908329d22e8c88a8b2d142e473c94a8f371e6a44345229535138e409c998952d238e3cbca2b8cf126fe280487a4cf18f7e38645c887bb1e663cd458d8a45169e1ef497693ef255e41348108e112046410c9db92d1224e41d4a779505299a2b3c57293ad0e7e50749d78cf112862804a0654e9942e473ca9a848f1e6a1eec52287bd0ea253a49c4937f126247829c4ca452a6a271c3de910d0f764e24a648f2f28ae36943a8848f29d22cb450b8b911e66420c94a8f371e6a2c6c5a792ed27de4abc77193ad128654d48e789c7126250fc50094e0a22b54d43de87bb0f821d4424794e9142e473c79a8a45222a4dfc49891e0a22b2914a9a89c70f7a44343dd87c12712532479794571b4a1d4424794e912862cb450b8b911e66473c84192951e6e3cd458d8b4f25da4fbc9578ee3275a24c4a1f8a0129c13b8e3c58b2d0f761ef43058f330f262c6c5a794cd20ea449c9688f5b1a622cc48798d6f1dde2b3c572941d0d1a3b8c88a4cf18eae1ef43dd867f0c16123c6488fd1229a33c49ab538988de1d4424794d312863d0c73a84ad27114a969db8d3120a22cf459f92a52042) (ReplayFast.packedGroup 6 0x5324913945725da1ecc3df90831b162cb49f792af0f86413490483c30eae1ef42d88691006605ac09b90c7217e3d94a84817f259e350c9ee83c30eae33749678b2d0f7a16c434887bb0c163ccc58d8b4f284e390c75e8dd9224646ec56792fd29964bca9eec7c106d209c49ee923d22d63fe415f8355264e4a129eecd8b0f76427c9ee8e41083a106c76287c0a41305ac3d981371b164822826d4e902d61f0c3d981370f5e362c9044f31a9d228643d98a452a6a3d34798904d12624cc4a7d816b1b1654d49988a450f86271c6c48941247225644ab8447016651b49bf8a0121e94136a7487b30f861ebc0338d8b29813cc659687bb1e662e443df94e9163644345229083169e1ef4a9a89c71b163cc43dc8ae51e6e413481393312a5a533c913903928ae4fbca8292af224e4b447ad8d31166243cc8bc8acf190a479420d93ff0f822e8c70c8e3ca09b53a46c587b30f861ebc03394c09e632e445a787bb1e662c6c5968a452a6a4434798933129d2409ca6789c72a5a489ca2b92ed27de4abc1e187bd0d1a1d5c84188630f2a362c3c9848f0f7e1f0c3d98137209a00cc3ab848f0786463c3468b2d0c163ccc3e18137296a16046b594271c864dbc1098dd9159e53bc89392d124c240849ef902320864edc5d0945325523d0474f920721314aa61e187572a124aa496792c51cd541363e08ba31c32413481093df2046410c9db92d1224e53bc56792f92a124d7c66e900e9e6353a46c587c30f661ebc03394c0a01f1eec305867f242e403a80aca19202a1ecc4e38f31246d53a63dd8a450f86420c3de9535138e3cd4a7489b502d600cc6cc95190ef24afc3ca860b1b424fa48d58543289a520c49894991e32250464692c71d52388c69294af0abe43349bf8d95142e0da47338779138e19543278653280a3a343c9934c9ccf399c75b806b1e8201b474f83ed21024a248a8931124be48b2866d5190f7654d43de910d23565134a4187c329d23c6464692c7219a2e8c52289c7136a36646d093e91dba5324498894128e6515c9ba8d2502d6420c01992bf188a2b9430594991e6e0ffc3488f330f2a2c6c976950520323d0493f8e9f190a38a434093d3159e35a45c78e10a0331eec7998b1b148a54d44e394e9136a36648868da127d23b74a6491ab12621f0ca8c8f19128251cca2b937502d6420c01992bf188a2b943de944d2906323496390cd1746157c7548e230c16526479b87950ef2399c59686550c9e194ca028793269a362c9769505258624c45228b4f26d2280480c4e11a2f238429a6d34d292245f491294349e3354d43dd816b210600cc3de860b29325134033901323a634947838f19011a362c86e4f198f763c647d390732811474e1ff87bd0d22150c95f94b9238a474c963907319464faa622c3ff0f7a1a442a1860b07863bb47ff8c44a357362c3d791cf2a6a05ac79a8a450f86362450b91ab0f8605ac3d78d89192e2e8ca8c8f3521062cb465c8b4f165a1eec7998a452a6a271ca7489b51b3244346d093e929921f0c0b587af1b123cbca2b8b1b2a321ef49c59097159e53bc89392d11b4a4bb49f78d45126243ac1f58c8b142e325c5d191cf12864afc79a9079268619cc5c78e970caa5504a02920299731ee45728f3719714e2e3d787c302d636245968c971746546479a9083271654d43de910d2a321eec7998b1b0f5e271ca7489b51b3236849f48da5148a53243e1816b1b123cbca2b92ed165a4fbc50b8c971746473c4a18f35169e3bb49638d830f2649f456794ef224e4b446a2893126862e3c5009102a7171ee45728f3719714d0e95691691a622cc46b793ad1402538293ec3c10eae1eec3de860b0f2a49f4661856726864e2c65286511b224c2264bcd8b0f5e473ca9a816b1e6a29143e18d89142e46ac84195350f7a4434a8c846f0f161ebc03394e90f8605ac6c48fed29263cdc01987bb0ef21e5430594b3190637543529415192e1ce4352878b0ea21eec36386cf26f2399c2bb8f1c992f2e3c64b8acf138e26d46cc8da127d2369452294c91e5e515c97587391d223ccc58d8b4f29de4b0c9578b2d224e4b4469e8d31166243cc8bc8ae51ae252cc963878b08de1d443058795281e0f047528537226146ae9bf893123c1524e35287510f72524c8d583bb210d3c7632786531e3a14dc73c5131a58a130a84fd3dd213e19d489853dba7b6425c6c15519a9d226d4841803302d63cd458d87bb221a29143de9535138e1efc5c8951923f227644ed8c47228e458480084db09c23a3c3ca860b0d22371449894992a5a364c79b8b2d26aa3fd473087c117461e0c70c8dc9295a3d049de8757192215e4a5c53bd95ca4ef41ff87bb085237046968db919f94ef64a08d9f28ae4dd471e937f14024ef271ecb4f0f7a40e4a828e3ca3f353a44da8d99148a54d44e391f91b423f6450095009fb32914a9a89c729d226d46cc91f91dba532488687bb1b4250eca2b93752a321ef4348860b1e66150c5c887bf16362d3c9768b2d27de4abc9aa87c117463864826902127be408c82193b725a2449ca779505159e2b942d3867f0eae41e464883c31fb215e42ad8ef325f61ca466e90baa6ab1a44305944d0a861d449aa8de3284e360c8258d191e8638cc95c549987fe1ef434885430f7248843ab8c9107863ffc2bc8c45a972471483993ea9c7b))) (q (q (ReplayFast.packedGroup 6 0x1f0c1ac81a7172229144e3816b266e41f44a085a7242e534ca71947f140248548af94571c321f0ca538e8725264fe48c94e198f822e8c9c38e19204a38f471691549c131f0ca748ebb19a63ffc3df95351c121f041388543091e0f0c85193d9232e1d5c64887bd0b620d64841933720fa12948cf909d1b9e37648224fffaa6a334c2a1908329d21ef43dc92210eae1a5c64883c302d600cc1ff8fff0af24714808906c99a73aeca7487c30f7e0d6484181a704be1ebc0338cd327a605ac019830326ba37fc8098c371fc23ecc6f78f6f1ec231e26ffd08329d2097c3d7806719a605ac019935d2a6a271c4a189b529121efc18187c3221a1ef43ca94e329a63aec58e8359034e2e445228ae31bfe4d4c3e14dff8f822e8c70c82711bfe42dc9bd93731bd62cb45008d3f208e35ec1638d27242a457ca8094571c7a2cf459f8f510cba198c231851d1f621e4ca274cd38f5e3aeca7487c321061ef466993378f7e41f42d380670f7e0d640d3825f02d600cc181930320fa30dc9ae92171fc24cdc6f790ce99a71efc3e187bd221a420ca748cd304e21ee43ab87af00ce0d640d3825f02d600cc69b830326065114a3f935d26f637ac16380f902064cac6f0817d22a6087c9e58f871c3a521401b9538a6a71ee43df81a726a635c473883031c953aeea7487c30f7e0d6484181a704be1ef4a9a816b00660c0c981860b1b16218c75d8d8b0f861efc841830329d20d640d39303006605ac12f806726ba4d1c61b9013256a32b43e0846f25fe04fc7838def1ede3f1c7b08f68a68f420ca74825f006605ac033935d0f86362c6c487bd0f7e0d649a3827127023a1275dc7af293241f433f927f1d76484c6d794a71bde1f04a7b82711bfe36a2a74ca450f8654d44e394e90f6628647998931266205ac6c58d8925ee1f0ca9a8a4529d23ccc7988931266205ac3d98d8b1b1225044e38a191e9a53ec91c895912ae02cc223946d26fe280487a52f7936a368497b4f318f661ebc0338d8b29813cce3dd8f331e6253a450c87b31636443452287c321062d3c3de9535138e05ac6c587930f2a36243d789411ba6534ca718931244e533ca2b92ed28ee1f045d18eed0f722b9479b9505294a4b0c9688f3325863cdc5d187c10f8605ac6c58d890f5e24c44a08137148a2d3c4e3848f218e26d47a08c85159e45e487993cf165a2cc469891691fb6416c9ce52d1965a449c9b492d11a8a4edc4e3894129c6534c913945716361eec7998dd3299e4bb4a8292c3169e4da489387af12621ef4305877914324ab48b48a011a62405459889b521e645e45678cc30ace4f3484b864f0ca25054757934d22864eb29dbcb8f1c7a4edc862905b20a252fc81089b527be53548118acf28963ab2776d4e90f661f0ca3b87c106d22e8c522816b1b1636244a08dd32a6a534ca6789c729c6489ca2b92ed221a1eec3d789310f7a218c3ca87930c163ccc7988779026e286458d8b4f0eae3bb41e18d831d922b3ca6594ef25862cb489392d11a8a410c52294e92a6a271c3e1816b0f66362c6c4894129c6534c91394571636443409b8f3128ee1f041b487af0f7a1eec7768d831d922b3ca778f33165a449c6e994cf25da4b0c1e18757174624c43488863210600cc3058779169e4ab41818271271a45a47fc8a011a620a4c5988d6f202a26d476686af238a481c9e58fa3103631c484f8f0d2521410e5c793b720a240849ef902320862ed49fa92a720b64e744da8ecd231e1af49d95477948a1f0c0b594e90f66362c6c489411ba654d4a6994cf138e538c913945725da44343dd87af12621ef47998f3116362d3c7fb8e91136a51dc567942729de2e3c96192af165a449c9688d3d1a622cc46b78a012029360e3d7849f092e360c93391c507f6535aa13d535221a1eec79887c302d653a43d98d8b1b121ebca3b8acf21061ef4a5a8f371fee26d47488a451282374ca6994cf138e538c913945725da24c443187950f26182c7998b1b169e2cb4a1393ef2282420c18187af2a6a1ef4a5a87bb29661a947fb87510066182c3e181370b02390c84293d11baa1b1ca758e2b04e23fe414993c520e652e493d95091bcd38ae6ea86c70d4a50542c087af296a1d4471593e11dce11ac767877f238a4acc9128d3919da4f628a0cae52a0a449c9688d4522f243cc5988d31228240849ef8a01204640548219465284551de3de94b30ea2182ca3b849722994f469e987bd093e125c6c193d12972348414a90732319425e84b91e51d514a4693380e125213b263de86970eae1eec33f90971d923b5c35686af0c3a4d22842c7bb210a1d5c9ed54d588ba1eec84b91e529a93cc6a748a19148a54d44e38f31136a36646d093e92992518c50090f4a9932914a749535138e3cc44da8d99221a1eec6d093e92992489ca2b94cf210605ac7998b910f861ecc58d8b4f25da413449892090f722b9479b950525864abc6c58d8912822cb489392d11eb634c459890f31dde280480a5209a21a1eec82689310f7a1a445228f31136a3664a749535138e36849f494cf2992489ca2b92ed0f7e420c181803327a6182c7998b9116361f0c5a785b1241225046c58b2d27de4abc85f806b1e823a7c97c920703362b3c7d18a0129de37bc80a90b0a17f2e445a787bb1e662c6c5228f31136a3664a749535138e44346d093e9299e) (ReplayFast.packedGroup 5 0x36bc6d68da1221a1f0c5a787bd2982285ca7093ad299a468ca2f87b915c6423c2d8868d1dde40cc7f68ba3265254d43de910d1ffe3d343d780670f86530484194e9006605ac6d791a328be3fb45d18f35148a26d44988a0127924dfc8e78943138e368450b94e1275a2b8c777952d1b3e515ca66949f25da423c81987b904be4f948359361169e2cb47df8b2d2a6a44347ff92bf0f7a127493987af00ce3d340b587c3093e3e5ca60908329d200cc6d791a328be3fb45d187b90d1a1d5c2d88ae31286473ca4f8a45126226d44e3952d1b3e515c79a8a0127924dfc976906d014e097c9f2906b26c236b49858b4f18b6090c87d916f1bea2b3c9e58b8f22413efe58e8fbf1ac62e3c6d18b31034e0d64138830323ae48bc8b45329a6524f94a5e8f351262271c6d094e1275a2b8c77787b90d1a54b46cf9457299a423c59691271c5e2cc46b1948b163a4174305914721f54ca63dc8757265221248764fed88de1e2c7f69492a347019c0b5908304be1ef43e091a3295e11bc3c587b9190653147bd8dd49e9b362c3de910d1ffe3d3467a90830f8653a47fb87c1270e488493791fb8a86420c0b580331cd236bc8fd813d1e0e44046f791da99eb362c84187bd221a53a47ff8ff7270e3d3491087c10f86517e937945f1cd1488634895350a861e5422e848f257e1ee49108cf5078650747e893d90af234743c990a3238a3a549728e55233647443b984a71d693d366c594e9221a3ffc3de8ff7270e1f043e190831e9a49bc73490830f8653a48868fff0f7a3fdc3e08f4d28be1eba7a6ca452a6a3d344a194d3138e538c498943f2876515c3d78da5239e2cb4a74910d1ffe1ef47fb938717461f0439e8f352106097c3e18b4f0f722b8c82785b10eae50749d7909b1d36285c8f0937f294a542c57194a5221a54d47ff87bd1fee1f04a7487c30f7216c43ab909b1d36285c39e93af283a2cb49c38ba31e9a3cd4841825f148a2d3c5008d79275a423c777903319ce47ec3dc8757091e1de48c19079230a1afc95d4ce7963a358c6d18b3102d638baa85d50b19ce0d941b08e7b211e3bbc81992791ea2456c8938b1d1ac64da4598929b1d8e44f47175279891e49e40b5932e9cf729149d68a011af1456e346915a9c5f41ac9f29361297a38ba734c16b006636bc73451dba10600a43de8c8d0d220ffc2a1816b23b641b46d68e7b1cba3d64a3c93149fff420ca74825f0f861efc7ff8e0927a605ac0198cd324de42dc74f83032756038c9c74cd399a61ef484194e90f7e38249e987c1294e362c909806b00da4d12704ce0915ca54d43de9083221a53a43df8ebb165a334c7ff8f37163a)) (q (ReplayFast.packedGroup 4 0x5ac0198d3727a6362c3c987951b1249343d78941159e52d4a6994e3291235d4913945725d63754a9a8d8b260644343de87931fee53a47ff87b30f2a493456790831aea29144e387c302d636244a094e329a6489ca2b92eb0f5e52d479b89b529121a4443193d3171e1a947488751026e28645a7849f093a125c863872124ce49cc0358f4100da49fc786951b17424f847bc862b163a390c572939520ea435c8bc9463126236527bcc7af0d223de47ef86f90dee4ddc8ff4dd59baa505463e93c503324a440bf8e6900d601b40ab8e9f2a3649446c38ba118be498c500907121ea2cb458e94632a75390e3d78e43078633ec7ab53d39fee4f4c9fc53039ffe420ca7487b30f861efc1ac81a70f7a0c0c98193f98f8604dc6c593f91d3e45ea7ffd10d1ffe4afca7487c321061ef47a6854324d636b40358f4100da4e1c3a8846f0d4a3234988878b294e3a1ca578d8b2a3552be95f94af25ca49926d6d5350f7a420c3e1910d29d23ffc95f8f4d24d600cc0b58dad191a49cca4c91f323a634946c591faa4d700cc0b5825f00ce49ac6d7906d223237840538d250332127c8e28e950f7249bc9e28f9a9e9b362c7a690830f5e53a44a191cf293e291449889b52a6a271ca968d9f28ae3cd450093c926fe4bb4019816b00ce41b4053825f1ffe) (q (ReplayFast.packedGroup 1 0x420ca748fff0f664c0c3e093871b163a6c14081371cd14c0e98187c31ffe1ecc09b8a19210653a412f910d148a2d3c3de9535138e1d447fb86a5136a) (ReplayFast.packedGroup 0 0x1ec43d687bd21061e6c3da5083a1061e5c3de5083a1061e6c3de50838f86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000080001000000000000000044000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000080001000000000000000044000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000080001000000000000000044000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 86, 90, 156, 175, 215, 235, 251] 0x800080000800000000080001000000000000000044000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
