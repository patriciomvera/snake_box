import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcad8e240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xffdf83ee)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1288a0)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822c456831) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x115623444)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd9dac248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1161a7) (leaf 0x150870))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x133836)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12c828)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbbd702de)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x124e42274)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x105e04262)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x138840)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1922a444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdfdb824c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023e440879)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x110e1a268)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12c651278)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x10218428821) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16224447889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1762d459833) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x118e2a26c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023f460881)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12d8aa)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x128649276)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd5da4346)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1398c2)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2444688b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11361f26a)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12f82e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ea1d439855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x121892)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f899) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x10aa13) (leaf 0x101dfc260)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11018f) (leaf 0x14585a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe6dc6250)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11762726c)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x142854))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb024a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf4de2258)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xbdd742e6)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d239454869)) (.fork (leaf 0x10c177) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd45a1246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13625c49883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xed5d3254)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11ee36270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15623c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12781e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b45288d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x111e1c268)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfbdf03de)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f80e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13d84a)) (leaf 0x1ee39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd0d9a244)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x103e003fe)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11ae2e26e)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1348b8)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12a64d276)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141852))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd7da8248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10a60d264)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x111195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x122e3e272)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63d479873)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe3dc037e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x114621440)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x79072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf63ea)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e8cc)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc32855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x130830)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe65c5250)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c668cb)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1368bc)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12589a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf3de0258)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xbcd722e2)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x125643484)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23a472869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x106605262)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11a804)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11de34270)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13623445883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b9370)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11161b268)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef3dc)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc4581300)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x12d653278)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122814)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19222424809)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1035ff3fc)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3945a875)) (.fork (leaf 0x14224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1e62d459893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1378be)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdd5b324a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22e454889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10e615428)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf7de825a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12964b276)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124818)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x109e0c264)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b8a6)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb7d68236)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x113e2043e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x72064)) (.fork (leaf 0x17e27c4d81f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13165b27a)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432855) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcdd94242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c7250)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x117e2826c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b124a)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf5de4258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11d88a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13b846)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021e43b869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd55a3246)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb5d64234)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11fe38270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x154878))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13583a)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x6604c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfcdf225c)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc658523e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c244)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1318b2)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2bd))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11be3026e)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3945686d)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b724c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1762b45582b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110619268)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0x1b22844c889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ae0e264)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x10b139) (leaf 0xb9d6c236)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13a844)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c1380)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394668c5)) (.fork (leaf 0x1622b454831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x114e22442)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 5 (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1005f93f0)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e22c456891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13683c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12581a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbc5712e0)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125643274)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140850))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619431843) (leaf 0x105e04406)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13625449883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb355f2bc)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1388c0)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe05b924c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b45582d) (leaf 0x153876))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x110e1a432)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfb5ef25c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12ce52278)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10c175) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1035ff260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c728e3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13783e)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb2362)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e478881)) (.fork (leaf 0x13225c4a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf75e725a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x108a0f) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021e43a839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd65a5348)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12b826)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12163b272)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x113e2026a)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x6d05a)) (.fork (leaf 0x13e26c4781f) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12f8ae)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130e5a27a)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcd593242)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f899) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1025fd260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x11218f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe6dc638a)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x16e2d459893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11762744c)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdbdb035e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11d80a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021e43b875) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2246)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x132834)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16626c49883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeddd4254)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5563234)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11f637270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x15626c45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x111e1c436)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfc5f13e0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13d8ca)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd159b244)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x167ec829a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x131832)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16228448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb155b2b4)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11b62f26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3946686d)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdedb624c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc32863)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c848)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63ac718ab)) (.fork (leaf 0xf61cc3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10a60d418)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63cc758db)) (.fork (leaf 0x114195) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12363f272)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe45c124e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x184f02602))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x114e2226a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4781f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f725e)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ea1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x121812)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1308b0)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe65c5388)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1e22c456831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x116e2626c)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf45e1258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d239464869)) (.fork (leaf 0x10a177) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x106e06262)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a625449883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11e635270)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11161b434)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfbdf025c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 31 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc39837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122894)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x103e00260)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac738e3)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b3364)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x134838)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e925a)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x129e4c276)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x124898)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x109e0c416)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf05d9256)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8569236)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12263d272)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe3dc024e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15587a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11462126a)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x73066)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf625e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc8589310)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e84c)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ea1d432855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xce595242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x102dfe260)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe75c738c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x16e2d459833) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11862926c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1766e55c8))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023f478881)) (.fork (leaf 0x1ae27c4b817) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12d82a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021e43b859) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x16a2b452825) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x112a23)) (.fork (leaf 0x16a2644a893) (leaf 0x1478de))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d53a8)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6565234)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x139842)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2444688b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1358ba)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x6704e)) (.fork (leaf 0x17e27c4d897) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfcdf23e2)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc6d8623e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xd1d9c336)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xba1540e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105603262)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a22c448889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11c63126e)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1d62b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x110619430)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x12be50278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ae0e41a)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf25dd256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba56d236)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13a8c4)) (leaf 0x1ea39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2444788b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x128820)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11562326a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xca58d240)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e7878abe9ed33c3c55e4f679e1e2aea7b2cf0f15713d8e7878ab69e033c045504f619e022a7a7afcf0115393d767808a9a9eb73c0454c4f599e1a28fa7abcf0d14793d567868a3a9ea73c3451c4f519e322872789cf1314193d3e7898a0a9e2b3c544ff4f099e2a27f278fc9ef1e3e3c244f04f4d9e3e27727a5c8dd0c993d2646e853c9e8f236425b4f4591ba121a7a1c8d908f13d0646b810e9e7f236c03e4f3d8ef623ca79dc22b0c5e23d279cc6470ff93cde77985fd0bde184279ac50f0a222412799c8f50c4a20343e64deb9bd63b6a798c0dd11c13cbe5e6864b179d3cb65d78ee917613cae551852f15493ca62ee85df0bc2178c7708f278dca1ba44824f2582de2392791c1f511c93c1643288e5009623ba77fc06d00cd372e476826b1b9609ca780ca951dce2a5a787cab3156a3c2e472811d023e23a429d88f69e0f2a8c4988aa49e072b3c5688f11828a239278ecac11dde2b0a78bca69019629aa790cf2114f629a45358f171e423c6c7868a7b1e3a28bc51f8a511e4229f452c8a629e2f290c4958a449e3b29ac5348a251246289a790cf211e3a3c345208f1b14663c5c5118f1314263c447818f071e163c3c7808eff1b3e36744d14eff9dfe26c2780cf01137d3c3e78789c89e173c2c4eb4f079e0e279a781cf0313ed3c467888a049e3b3c3478d8f191e263c5452a8a571486291451f8a2f146228945138a1f141a27fc78e8f091e0a277c4f089db139e39444e64f1d93de27a44f580d31e393c8652c8a669e3f3c7c4e58ee313993c7e78289ce9e3b13b44704f0d946a3bb451b4f1b9e323c5c5104f199e323c6c7868f091e0a27c44f989eb13be27844ed89cf1c9e273278dcf1514013c667898a0e9e2f3c5c78a8f1114053c5e7898a109e2b27e477589fa9e27281c7728a089e233c0c78689f49e073c1c78189e49e0f3c2c78389d49e173c3c78589c69e1f3c3c7888d9d1b362682788ceff135d3c3e78089bc9e1b3c0c78489e29e073c1c78189d29e0f3c2c78389c49e173c2c7868d9b1b32267a786ceff13593c2e78089ba9e133c0c78289d09e073c1c78189c29e0f3c1c7848d991b2e2672784ceff13553c1e78089b89e0b3c0c4e08f051e0e36546c989989e0f3bfc4d34f059e0226d2781cf031e0a365c6ca899a9e0b3bfc4d44f03936e3c0646d89b29dff235c4d24efd801225940054efb8012258c0054ef9801225840054ef78012257c0054ef5801225640054ef38012251c0054ef1800a24540034eef800a244c0034eed800a24440034eeb800a243c0034ee9800224340014ee78002242c0014ee5800224240014ee38002241c0014ee191ba23644804edf91b6235c47f4edd91b2237447e4edb91ae236c47d4ed9801623540044ed78016234c0044ed5801623440044ed38016233c0044ed1801623340044ecf9196002a766c8c900153b2e463800a9d9323140054ec79166002a762c8b100153b0e439800a9d8321c40054ebf90de002a75ec7a500153aee3d1800a9d731e840054eb78f3e002a75ac665000d3ace33180069d6319840034eaf8cbe001a756c65d000d3aae32d80069d5319640034ea78cae001a752c655000d3a8e32980069d4318540014e9f8c26000a74ec60f00153a6e306800a9d3315540034e978aa6001a74ac551000d3a4e2a780069d2315340034e8f8a96001a746c549000d3a2e2a380069d1315140034e878a86001a742c51b00053a0e28c80029d0313740034e7f89b6001a73ec4d9000d39ee26b80069cf313540034e7789a6001a73ac4ab000539ce25480029ce3129c0014e6f894a000a736c4a3000539ae24f80069cd312740034e678936001a732c499000d398e24b80069cc312540034e5f8926001a72ec491000d396e24780069cb312340034e5788d6000a72ac4690005394e23380029ca311940014e4f88c6000a726c00708c20012725c00708be0012724c00708ba0012723c00708b60012722c00708b20012721c00708ae0012720c00308aa000271fc00308a6000271ec00308a2000271dc003089e000271cc003089a000271bc0030896000271ac0090892002a719c445001138c622080089c5f10cc0044e2d88620022715c42f001138a621680089c4f10ac0044e2587b20022711c3d7001138861ea80089c3f0c440044e1d861e002270dc30d0011386618580089c2f09240024e15848e0012709c2450009384612180049c1f09040024e0d847e0012705c23d0009382611d80049c0f083c0004e05841a0002701c20b0001380610480009bff081c0004dfd826200126fdc12f000937e609680049bef04ac0024df5825200126f9c127000937c609280049bdf048c0024ded824200126f5c105000137a608180009bcf04040004de5812600126f1c0910009378604780049bbf02340024ddd811600126edc0890009376604380049baf02140024dd580ca00026e9c0630001374603080009b9f01740024dcd80b600126e5c0590009372602b80049b8f01540024dc580a600126e1c0510009370601580009b7f00a40004dbd804e00026ddc025000136e60028023000d36de0028021000d36d6002801f000d36ce002801d000d36c6002801b000d36be0028019000d36b60008017000536ae0008015000536a600080130005369e000801100053696000800f0005368e000800d0005) (ReplayFast.packedGroup 6 0x3c5c5228a43150229fc5128a27019213ac4704f17947e28b451e8a5314c63c5c53b4f579eae293452c8a609eb329647ac8a6314f23c845494f079e062b6a876caef15da43b456e8f0715bd43b67b08aad1ed23dc478acf0315b13d867b08f151e2629e48768f5914c93c565478f1314e629a45358a8d150224b453f4f13a1da296453050f19eaa2922876cf551eae293a7aacf5521da43c47898f1521de3c7a878cf2f143543b686b8a2aa1df43bc87688e113d212144f550ef91de23944f5804f13d143b64f4908113d543ae5d08ef3174543a65ed8ef117b9439e4798be90d162faa871c8f3195e1e4c65650e5a1ca438c47a8d2b10b634a2872c8ed21ca438c47a8d2910ba34aa872c8e31a520ed469550e39a5241a46954fed9fda356c8468d589fdb23d47f68d5b212e35627f6cfed11f13d466c08efb1b0543866c48efd1b153d667ab8a531eb2435c78d8a2e9eaf3d5c8708f2f1ea1438686b8a2c9e5f28544738a171f82237a781cacf1e0623ac2b08ad0a1bf437c5e78bcd1e5e08e447b50df91de2f343248bcea1bb069c47450db8a5a168a86cc11502f605da86bca251f8e289a86acc1d186230cc6118c25182e25546064def91ca05bc6f78172a1a73b84868ceed1dbd433e47a8ea91d461f1a866c6230d49432e476869f0d4a11d47518ee0a1931e0c3c08904a18f425c43b83f8a18b17842ef8fa8a18323bc35b86c10902430477086d11209430e47786c10d763aa42408ee0a1831b3c85a50bf90c2211c42250bd8b52239a85dc52d0b5142e640d8806a16f34141c28d06a16b1b5477050b3909a2112858c79d0ca142be7858fc70b9a069a856c66d10962112855c2b70d9a23b2854c8f7062e0dcc1b050a78cfe23ca852cd0506f2341a851c8f50f9a25fc3e750a191c239e474084fea13f1684473509d85720ac476f509b96ae2d642fb88e6a13306c44745097880e423447a509587ea23e2849c7b10f663b72848c57111c53c46788855d11d5423e37e88f2a11b2254473508991da09cc6e588f506a20d2470a9088a11700dc06050899bf23b7a843c3990742240a842c6470e99420e33e86831db9420602688e4a0ff23d418c834b1d9f0dbc1b88ede9d733ae474d8ecf120941f604e809f1db541ee19983311db541e61cd83a3120541de37186ed1dc141d6478872d12fe1cba839c72911e141c63e488f4a0df2144426885511ea089c135506d9a0a2044683506b91e625c43b84e9d9d3a3aec48250698762214c4764fd582163f52833c8eb03ea419609a8fb2a0c70f8c1ef8fcaa0c30d9c49a8360a0bf31243878c4aa0bb160c2bf8904a0b716042c38904a0b337bc76f50578ce23b727f6cd591ab63fb444388f0a0ab17ac2f38904a0a71d9c3b08ee0a0a324cc0ba504f805e237a826c7b90f6e3b72825c29511dd41265858b20a08f25a428250458c8a410e3a6896d0e8d410607088e0a07f1cc44784e71899239c47d85007862e401a81ec74d12de1d2a750c6431d421d2a81dc1cf11d540e61c38902a06f23947ee89351f5940d67ed869ea06723840fa80e2a063148c28e4e779cee39ec280502f9a823bdc6a1502d91c207c4071502b91d607bc7ef5029863a0fe2813c66b0ee140966828d0710362074770502383f6038a810c0e311c1407e77086230e6140763c88fb09f8f3f1c26788e0a037311c62d501999763bd465e500d9ad2403280bc8e103ea037280ac95707ed404e2ec88e8a0230c741f8500f9fce35d2806cfe71ae53fd67fa88f0a017202c4048904a01319d434e5007880a0fe2802c80311ed400e4768eaf1d661a6a800c8e9034240044734fff845a3ffa800c5df0bb13ffe31688f49d1f238c2b88e8f0add3f967f288e29ffb14a47704ffb91de0f0c14b4ff98c7a1d2a7fbc89d12093fd616e894d05bd3fce73f8fd29fe323941e18fac9fdf34141b98d069fdb35642078d5a9fd723b434e89850d353fa63b189049fcf35b477c8d6e9fcb3a1c744856c9fc723b436488570d3d3f863c6874a9fbf23ac0cb8fca9fbb05e44724fdb8d8e1b244824fd98c9623da7ebce811dc13f561a6894d069d3f4e7568ee09fa31d2c4c887449f9f23bc35c89850d6d3f360e888ea9f0b3e144784fcb839a23aa7e4cef908693f1e03d84d111d13f1630e869c9e7f23a42688f3e9f8709441268eda9f8301c425a88f09f7f23d41a483511bf20dbc76f4f9784aa3e5a753c7431d4e1d227decee70b26148428e4fbb82360d727dcc5790afe3e627dbcee70a42156428e4fb58c8a1d0a7d9c1d7128607427d8c74b13061d227d7c75511321d127d6c17311c93eae2fe85ff12093ea636586c51dc13e9e475843b033a05240e64fa591de1a1443286b69f4723b423a86cb0d413e8620e83ee9f3f1e2c3c789049f3b108445688e89f331d4c7cc4f9b8ef21dcc4824f859f0a1cb47ccc7571dc13e5e1298eda9f2b23a420e8079034d3e4e20e841f0ba93e4647488f907de37540d34f8f81ce03a476f4f8d912e22141fb4f8b8de21bd476e4f8991d206c449b81ac9f0f1af44774f8591e21ca4756872c9f0710242d14f8191be0be403880be9eff0af415d8eda9efb0a6c1508ede9ef736446d04f2d9e5a2eea7bccf2d17713dde7968bb69eeb3cb45da4f739e5a2eca78ecf1d15993dc678e8aca9edf3c745644f6d9e3a2b1a7b5cf1d1589)) (q (ReplayFast.packedGroup 6 0x406465f524d9916492e63b924998c2491e6269245987a490e613911d9822437e8738bfa9ebb2f2c7ae4f6597923d927b3cbc71ecd43a65e18f6ea1cf3dcc87390e91782437c5e850e9a1d22f7a873d0e717d93cb65c88f2c9ef32e3c7bc4f77971a3dda875cb891ee93dce9208f7321d62e1c88e8b96a1d743ac5d2524196e248fe5ad923d968a48ee5979239963e48de5848f5b95ea3d8e7818ae09ed72a1486b4f03a46a3c0c7b58f63154e2a0c7ad4f039e062b4a91aca6d1ea3291c52d4f5393b63d4a870c9d91ea53dee7bd90e11ea2361a870d0e11b1d3dee7bd92351ea2361291ad0e11b1948ce9198d3f21ca34ca919d02f1a9543be8778d3d21ca34c2877d02f1a913d367a68d3b21ca34ba7a6d02f1a8d3c2678490e319713c2680c8cc69e9f3d3c8718cb69e9f40646624f2f9e5e438c6594f2fa03233027aecf5d1e5e437c5ec4f2fa1d22f9a7aed0e717e93d967b28f5d21be2f5a7aed0e917c93d968738bf29ecf3d9c7b290df17a93d968748be29ecf439c5f84f6f9ede3d9c86f8bd29ecf43a45f04f6fa1ce2fba796cf2d1ede44745cf4f6fa1d62eb27bccf791ede44745ce4f6fa1d62eaa7bbcf771ede44745cd4f6fa1d62ea27bacf751ede44745cc4f6fa1d62e9a7b6cf6d1ede3d7c5558f669edb3c0c56b50d7a1ae3db47b28f5d1551435e7818ad49ea73d4c86b8f2f1e9e3c247a690eea46314c4473522f993e32749178c9d05f6327a917cf3d11e148b63cd88e1060e1e64477522b883a108484288f6a17323dc31f90b8a4533b9c18d8109020d489e772809500f2019a814c8f9080a40a2818cee720613f5647a83711fa94896774821b06320842911cee7027e04640835001832e4002801c84710be21128a3ceaf11da3acc8a39002a44323846e68dc501c5487e475903b127a074a90ec8e70b5625ac2d4521b91f20fe44a183f29cef39dc470521987ee23e290bc3ef11f148561fc88f8a4270d7447b52118bae23a2907c5d311d148362d388e6a417169447352098b56239a903c5d511d148162e888e89de73bcc30852038aee238a900c2d911e147fe7748616a3fb3bdc43a51fb8f9623d28fcc7ff11ed47de40388f6a3eb200447b4ef99df222d28f9cef10ccd47c63fe88f6a3df201447b51ed8d6e23ba77dcefb088547ae06188dea3d33bb426f51e78e5e23c28f2c72b11e13d267858f48a3c73ba410851e18e5a23c28efceeb0941477677a87a6a3b71a9447651d98d4623b28ebc6c111dd475635f88eea3a71aec47751d1869223d28e7cee7020d473616b88f0a3970b6c47851c985ba23c28e3c2e111e1471677a8312a3870b7c47851c19dde155a8dfcee500cd46f605e88dea377031c46f51b9817e237a8dbc0c111bd46d606288dea36709ac47651b19dc600b28d7c17511c946b613488eca3571dc447951a99de2092a8d3c35111e946961a688f4a3470d2c47a51a1869e23d28cfc35f11ed46761b388f6a3370d9447b519986c623da8cbcef707b546560b888e4a3270574471519182b2238a8c7ceeb00bd46360ad88e2a3173b9c28e5189835623a28c3c1ad11d146160d488e8a3073bcc1025181835e23a28bfc29311dd45f613988eca2f709c4476517984da23b28bbc7cd11e945d63e788f4a2e715cc47151718ada238a8b7c57511c545b62b788e2a2d71f4447a51698d3a23b28b3c6a111d9459614888eea2c7168c47351618f8e23d28afc0db11c1457606c88e0a2b70fc447c515983a623aa8abc1d511d53ece7d988eaa2ab140447051539dca12b28a8c4fd11c1453e28188e0a29b13fc470514b8bf223aa77ecefd088d45261ba837b1205451e4c386a0a1e323d442c908d20e13c4e01e803b11da11dc4714f5f9ebe3c4c5448a8b150229fc52c88df01de23845348a6f14ba43c45218a45226b13944794f139e2629a489a88df14b229748788a43013629128a2cc7320a631d28a1c15711c5450612b82591db544fe2c28f98a27b0c8476d513b81be2382877d0ef13d93c4e7898a72a2733fb46b051379fda357a89acf1314e93cbe7978a18a1af435c514513391e218a43c28728a2631a7c476512f91ce17842d3512d9a6a219c69b512b98460a8c612512996ae17945ac512791ce177c29385aaa24b31cc3ac8c74a2471e4447051218d4a1a8c42c88e30076237a88fcef11dbd44765ca90f71725446e5b28b6716ae2d645a589451685446661186cd1849445e2e788e8a22b237c05f89250179444e1e288ef10d60f0447b511182360d92887c8ed04e6245c137510d91d206bc86e83651bb63b3a840d081090a2382866cfa9219a3b82885c17711c944263aa87511209441e37986f71f433e8447c5105896a440e46f80c7122e030a880c8f5044e10141a450ff878604dc1ca50fd8cf243ee239869ca1f315642af8edca1ef43dc87c820111c943e630388e0a1ef23ac0f981f911d2182c47050f591d6076c81d50f391d6076c0e78f1f833e067476d4f1791da3984734869a9e1b0bb43ac88f09e370a5c4774f1991ea0c741ce83489e430d8447b4f579dc611b27acc8ed0cda212c3524f0191ce16ac4ba85a69e1f23a429b85df0ba53c7637d86f91db93c1e61182ad184943b68768f071e3a3c3c7b08ab11e023d647ab8f211e323c6c7868a9114fe2a4c5218a591e2e290c53f8a15014e237a78bca1d1462) (q (ReplayFast.packedGroup 6 0x3ffc5df53899d9e46629c3cc9d256a327a9c2cbbd1e762efa99bc36d266d4e0e3a68e790e854e0631487d2a6ff2d5c2f98b58a6fb077c0ec8902a6f7147c8c553678bba4d9a9bcc62323b63ac481f53779dc24334311937592ce4762971c8e90bbe4b8a765c52d11c542ee0ed88e303c242ec4734e9b9d363b2c48253739f8246e29b8c8e703c2076c85e852711c54dbe5408a7f01ea03ec76f4e939d2642f29b4d36911c14db60fb83c91df94dae84990aca6d307d48ae53678bc624129b2cc5726c731ac640536180d246fa9afcc8119294d765de92eb177d4d6e47581f526b3050c7e55357846e478a992ce611cb245329a2c8e3268a238c99288ea9d933b24482535591de18f43a68eb123ad4d369a693539f321d229a8c8ef1f523b849a7c63d23ad4d364b784c526254d2e3129166a69345b4731916ea68f211c4278904a68b25cc848534399ce4d0667e8d10a67f191c43291d6a67b3c3476f533b9a6a0f3469b5339a4ae495480792591ee2403492e5067a0ce23aa99bc36b12054cd672f8e692299419e0ed9066a667190c30f87b123fd4cc62f08ee0a62f4c5c47b532f90c247f2996c1f712053bce2fe80ef1de54cae47188510a5a187c87c9172a6532cd45a553278b0a45c2992d17122e607847888fb2a64723b423a8851264344c44bd9166a63f12c48a9531d9d6a1d2a7ebc8e1099a1d247538fd722a94c6e2f092069eb323b47d48ee10c4a3d6298cc4b30e654c5e1b583b923354c562f084c5240d4c4e7cc8ee10c7a1d32988c6250dc2459a987d0711d2645aa986c8eb1f9624ec8ac530b9cd64242984c4711ead4c1e74c8e8d24214c164718527243a177c74a88e922de3c44815530391da212c980c629203f45a473291da9f0b23c47c28f990966407a97fc39f21fd4bf64788629112641ca97dc4c922a54be61db8394a5eb4bd41cb83fd12054bde47581d903d63eca97ac8f50c5214b487852f391d607640f49158a5e33b847598eab22c1423644b908d11e139f68b18e7d21794bbe36d86d712094bb647a92c725a14b2e96588e8a26723c44499132a5d73cec11488f0a16b42d42f985f525d542d62f785f50bee17cc85a8904a5d71b647705113a2260f0c8f652e9866e0d1c90a52e79cce45c2972c8ed074a00e48d952e38a6e4842970c8df006a03ec8db52df91c646444979192a5bb03fc07e8902a5b7186c31b91fea5b313042f49204a5af11cc7ab52d586360c6476d52d38f7a23e419787bb11ed45e68bc894b22f54abe4788629255d4b4647a916b22ea18942958ee09d5f45d47579070a59f1dd43be900a9e8f14ac90552c591e24b147a352cd8c3e47fa866d0cd11d94b2e26085e12593404c4bb92069b9337246e691b4a58f20344078ee0a58b01c446f505191ca41447d6513d863e44f26f3c21923c5401e80388f89bd337a46f39216a58708748f152c1865a0cac76d52bf82f605fc76f52bd91da089c95dc3af23654ae620283faa0c3418447b508da11a103c47a52b78066051c8d852b585fe1e1447852b38c8647fa958d2b10ef60bec47852b18efe23b279dcf3b0c5623b2957c8f10eee41ca956c6e3054623b2955c8df2376247c8db52a991be03d4953c06f23d54a966848f4ca547337c67d52a199be33d2797cccf19463cba94fcc7919194a766278c68a537313c6315299985230fa873d0e718254a5e5fe8c12a1d32ff460c50eba1d643a291ccb5d16e549065ae8b789ee748dc5a34f6f96622d1a7bacb3116993d6e7ad8b209e073c0c57e524595c62bf2924cf0315ed493e5718af6a4a34934685925119e54936871925119ed438e871924d249e3342871d0e319c149369258f2f249a3292925d2472496323a923d247249231ea923d243248e3192921d243248a3142921d11d2486310288ed0df223a30aa86fd0e721be3052873d0e71eea3dbc7b98bc4a1cf439c5ff4f75a47e3dd49208b8aa47f48f491f8b74a47b48ec91e8b5ea47748dc91d8b48a46f48dc91c8b32a46f3d6c91b8b229eb73d8c7ad8b0c9ec73c0c7b18af89dff3b946d48f7f1dfd3c0e7b58f0315c94a56772809d00da065403350d385721b4c36e82b121a54a4e4368634a52322bc319528f915e14fa946c8af09714a2e461864ea513230c2445139840606f27a8c203010548d61848080a1af0f4c0884f699ed229bc86b9235150d3dae7b48f6b1ea229c2919d2332271496e919925aa4af495c92d52879a06345a942cd011a2d4a0e6818d14a503340468a527f99ae33b293eccd719d549ee64c8f08a4f331c4643527798de321a93acc71190949ce6378c84a4e3311c62e526f983e30d2936cc21186949ae6108c36a4d33d746044f2d96fe3cb2933cb811e5949965aa8b68a4c72d4c5b44f6196aa2daa7afcb29167943b68768b189eab43b458b4f699ed23d545254f69948e297a92ecd7724b93dc66bb8d7ca4c349845804f15a4c22bfa876d26121da2c0a7b6cf6d15cd49869308f151ee23da47af8f61155d49867b68aeaa4bf3db4574525d9af23dea807cd6b201d44e66ab9138a4b7355489c51379aa644da92ccd51226d48ce6939232a4af349491950ef9a4643ba92acd2121dd3d3668f8f4ca4a734747a6525199ba438e9278ccc9e1332ac7844f4f99523d3a80ccca72032438c65a5019a032330a927d24d249e32848718cb0a49f) (ReplayFast.packedGroup 6 0xdcc1c488f71dbe206ca4654ab9902344464a8cfd1e9e52a67ff8ce6a94f0f0c79254a5a5d6524a8e4c9492391528e47b83bf2425528647b83bf2335527e1c0881111ed527627484e71db9526e4788225292552668ae892522bd525e7e38742a92b4ac43bb91c8a46323d491891609e771e343a152eba5d63cec476549391e2471c48f91ca9deb3bd44824fc19f82237aa48d4111dd63b7aa47c039228552367758ee0a91723b447a82272111522632291fea90f3c3c770518991d246044909188a59b19c4966548590964b42842c78d2109520e95887772401520610c8edaa8ff3cc46ec915ca8fb043491888f4a26b026c89a88e0a8f730344778c2d185e44645fc9296a8f3476c80f9474a8ef23b4314884b23b64c0ca3aceb11dc14bee27092faa85b50b40cc88e8a8e746e46ef91b6a5f30e5c97c547181d603b4481546f9c2e3b7aa36c8e30a5a21348b6501191f210148085081809e4204477546b827a450aa34c649047223ba7b5cf691ed65034534546789064b5aa32c8f50c3e43c299cc8ed235a254c8bd544791ca04540bd91aea7ab3bbc770542f9e7650bc8ff5287a50e44b49ea528791ea44b467f9287288e4ce29c6d12d2719518e8969338a49b48bc9ae90e1270a4cec92650e3a45e4d7499d90e1270a438c67a527ba45e49ea797d35d245e3cba952d12d2549494e8969252a8c34cec9ae922f21c24e148718cfaa03348bc80c525fa676497a875d38521d53d9e9c28f66a47b4cec870923d16f13d969c28f64a4d34e149344f15a6763c527b6d33b1ed93c0e870933b1e05498699d9260a48743849c2933b2486318a86fd33b270a438486f50e7a1c24cec9c290e69ee74cec8708f72a4774cec870923aa23b438499d9385223a30fa924d0e12676492291fd33b21c248faa2fd0e1267648f45b94f5ba67643847ad4f63a67643847b14f6ba67643847b54f69a67643847b45237a676438491b8b4c9ebf3d547af5257a25a495a919d12d2465496e896925aa1df44b48775255a25a495293fd35d24fd49f69ae927c9e9f48bc7a74f09a45e326c784545da6ba334a7ffd35d19a93cee79d8fff11e1516e09f81411db5516608d9180a8af446c5958b34a8ab17d42f98ee0a8a747944bd91e0a8a3308c8698c24a89f23b4150803722f53f067e088e6a89b13143a3544b91d6050ca24c1ef22ad511e6888d1320da33c467c54459a0a5044683544391d607c404c9158a883438499d8af31eb550fe95891aaa87b0a7414f8902a87711f42378f56a873303c4778c31186650de8958c1717ee3002a1acb05275e16044715433985a30bc8958bf7252d50c69028979222d50be334866f1db950b62c788e6a8571784260920ea70f19b442250ed90220e0c47b542989ca4aaa9c5c62120e13d5699d8f5527162bc4795942921d94e2e78a90ec9e574ebc56e535d99924b4c665533b95464cec5518aa526ba3cac473535d821a238a99dc8f524622a92896d12d11ee4cec47250e1a1c2237a9c2d38511e24d749c588eca45f237c917938711d950a67b69260a84f13842639152a84b23ac04c81f527213aae476847321fa3aac8985423877a0e52a10c8df013e076c01891b8a83f22ec479541d83c23b2c8b1541b85960b1c8dc54199d4a3ac43a554178082413c8d854159d5a3a8c3a55413981e305aa08c829104e3b82a07c2f305fa240a833c8eb0132419aa06ca8101de29faa05c047009223843ca88ee9ca323d4476862523b63acc8b04e6d9cda394476e540991c2501e27084e31db94de6478937911d950167588ea50e89500e76e904d0a723edaa00c0b70166480298ad31511d14ffe45088ad24294ff616982cf23d54fee4718edd21f214849a453f9806246c29fbce5d1cce4532988d31111d94fd695891aaa7e714848b653f19ca2393c8a84e5ba2aa396c8a8531d9d524c72968c8f511da3b8496886251d66476a98dc8e909824c6a9f7d04f007e46c29f6c3bf07293d1e47385df1e8d4fae47385df0a5642f29f4c85b27cf41a447a520d843a4f92748d1631d2248329f2c23523c54f8e42588f4a7c3385c1788edea7bf142c2848904a69723b47d4934b1dc14dde4768fa926ed4dd69ba91daa7bb0a9476f4e79883a0fea9b0c07526c14d6647581ef26b14d563a193550e9a39e477053db91424f662668742a7af1b648e953d599fe4a1c99c93d39a22344c7f78cef19f14f4630c91fea79f33e468653cd960a064458353cb82ce4b7a9e4c3ab27853f2699b840b1f914f1e47385e109664eea9e2c8e70bfa177490e53c3881a3bea9e0d33720c14efe6298c6718f94ef678993732777239c905897324193da652c8f68a7730d148cd53b79d8224127a9cf1323713b2e0ed8ecb11cd43868708f131ea54ed66168c01182d4ece582857d160d4ec668288291a0d371e8f58dc723714ebe5828183160d4eb64718edf257e00d496f533fa67e23ba9d5cf9920863ec432084c31dc14ea647b8f21129e466a985c47526164c8a9d3c8e30a4e15f48b753a58eae130c3a453a3965a2cd29d0c6cb26454e7e0fa8fcca73b43e49bd4e8ba40e3a2c88b539b91ce149c2fe90bca0e740fc73f9072a7330f34472539791de474c4c08f86a72b12048e953938a423b729c8c8eb03b604d47e6538f91ce177c9b8538d91ee33c47f7928119fa344499c538b977a)))) (q (q (ReplayFast.packedGroup 6 0x23840259368ab431ecc8c553a396ca446c89493a2ab3f23b47d490cd08ea4c82876d49f21da3b7aaced45511cd4d6645384cb2aa14f769ee839d2145512e475944b124e4d62acdcb050b0a2c1aaccc63d0ea640f29bfd37f11cd565e61186dd184956565b18b2b1edd564e66c8ce2a92343b4a4854efa69253bc8b755918e2e1c4c8b053dd874e4fa4476558f8f22563aa46cd051a0e2074a464f079846309478393dcab1f23cca038edd0cee46aaac6d20312ce45baa3ed47d11cd409e4798777204d562e9d29312ab133bc47705491a93e52426f8c8e903e2461c6f890dcab0f37cc8ce5585816a02dc8d955839eda2bec5878b2516562cd2ac0cf9924fe13147d8557f8ea2477278cc8f51e320e74abecdf9234d55ee8108fc7241d409e479878d204d55e645d88f2aaef551c4328fbaaaeb23ac0a2902aaae701dca805571917623caab7c5930b2a3b7283bcc2320ee3092ab6c8ef0796012c8b2556b917623caab3d56711ed55a6785853911ca23dc1e59212aacf0f2c7dd5069a0d20ed447a884d11c555960ed88e31126543aab1c8e9113655862f1920ea7332e14a048b82a4c349845798afaa91b3414a468d06aa8f551c9cc88ef2abf219447b555d91ea14b43149161132641c2741c50d0a263b8273ace751d063b72aadc64309063b72704ce091c16470a708ce171c22470a707c777256252547079200aab308c48f14fbb91ee10747dd54ada95a3bfaaabc8f523f625f48ba55558b22239aaa9c18102fa240aaa8c743131a1d12aa7cdc31b9a4652aa6cadf248a238c5878b11275e2bc49274e919d223b8278ec61d1e3a47faaa5d0f703de481a7f4c75d1fd149fe7cc8ee10c821d327b3cd0d21dd3d864458ef8a4cb49947b08b5716b22d3c5a1894516813ffe8b184052435510e0cb94429d8b41c47629176a5eb308c612912b0dd623b29f9ce691cbe453a9fcd3f911c63b8c8d88edd1e264fca718ce3125e94c1698288e6a5b31f84474900b258e1f8c96c5515aa2a23d2886d10d11ed49ee93d8ffe9e133c247ff527d9e1249f27bbcf771ecd3c5678a8b12a4c3498458a4fff9ffe49fa7aecfff19d1406680c8c791925492e797938521c24cec9254f659eca4e147ae8c0aaa933d94603545d9eca301280cd01928b93d3e64b8f4eaa8f0f444725545915a108c4745409a812079c46f540991c61804473549da93a23ac0508fcd03ea5022978c8e711ea238c296885d1cfa45bc85e8e6b1d2a4bc2a8ccdab2a31550e46f80e9295a46d297dc6ef09624beaa74ce3f29d13ce679c88f6aa83076c0f08ecb22dd50aea1588e8aa7f076c0f08ecb22d954f618c920caa770864476821f043a4f8c8ed53338ce64cca95bc255256d43f687e88eca22323dc20e9110a24344844764eff9b463bfaa9cd08d08214f9612b93e4a8073904a0154b9865652e2a9bc70325f540e6369909d0dba4f52852cd051a0e429481c548d87165232a5ad4b511d5514ea2988f0aa6b162c25784bf22a54c8699088eca7930bdc9e45179a2f223b284bd4dd212e21e484a5533a5d623643185435a86a2c1a922d25f248954c687b86051f654a9e95388dea277238403b913aa977162ca5d5431a86223a28afc6890d0e3b72820c8e1208224a48af552f87560ea4481552d91ea2204757552b91f241ec8ad5529a0f6478aa93c62911d941ae8d5906b1f9a028446f53e586524f92a92cc951e9d548e96987b522b554860a0951f809246c2a8ec3b31df5546e46f80332369546696093e4a31714948c5551791ee203432091f4a9d338ec378864529d1542e453950b11ed54568d191a728fa41a48b64e79832e39e2a89d4031db954468da89272379458e19183251db5534647394d122c5543e47386010a5a5344a0e54d591c623d4a6a946d0abe424aa86d4d511e9542e45688a124360c5c47c54bb896252eaa01ce3d1c721624a0155098146029476d5135a26a237aa83d27b24f954165fc8c00aa0753948558902a9db53b489288f0a1034204472550191c244ec48d9020a9ff31f4a7ed45d19224062a7dc8211a0d53e6582905b160d53de5828193160d53d6470804b202d53ce916940b0f22405a89fcb05160e4ecc89f54f18e3e1c8483854ef9d2e3b82a76cc7305e231d2a75cdb71b6a4dbc46f535f98d64d7c7a750ab984642ac61254e9a12618848ff54e79cbe3b82a72cc2518460aa415a94e391de446447654e19846255461250aba1560aac477529fa53e3cba82bc67720ad537e02588e4a94f23940a194a6a69f23bc3c6934ea9bb10f447588c111e5536e470879522a13e9647786471f494636471919312324632846d08d11cd536647b8371022e4ea279cc8651e71535e09d813d1db55356296884d20e1534e46088eaa9a325e484f54cfa66e03cc07c8ecea99b384c76f54cb91d22d0489494c996962d827b5c8df14b23daa9a1d2551ffe4d0aa63cd1124a9436686c88e4a98b1e5447054c386aa442a706d2131c1a466aa60c8e70bbe4eeaa5fc8e91cb63a2c7eb54bd8dfe1c0c76e54bb8e06132c8a954b98576086412693e4a96f03ac07691491f1d446e5b3911b16822d2aa5ad157124e3f2aa59c21904e952c676d907d236140e61bf8902a16f341468390b7207152be5ab945516b13f6647181db232151a6a348fd8a8fb51f429788e2a95b025404b8edaa91b) (q (ReplayFast.packedGroup 6 0x509e2c59426acd30a6c8d45655acaa341ab33c537101e14acb32c5df238152ae9408c6b2955598e8248b36acc341247b752f59846309497a86e7120940369299137a26e4032aefd5df253148e691c90eb252e56e494c565fac22314ab2ecc23054a3092a19d4332c2152aea559462acb7338c63394feacb32ddc7bb517da2fa23b2b2bd3b52c2145f68be891922f548fe91f90eaa6834a04a54934128c559561c4838b1dbd42b63d490acaca742b447a565191de3e649a88ee11f52260431191f2ac9f34149188d06ac7f58fc1df88e4a31714e48c5564d808e025c95b4f238c52212c791564b91ee14dc40e91f8a84b149c90e563fac7e22f4479544b9122223448250e7a1ce437c94c962ba2562fdab1fd63f11ee237c1c8962b11c623941e1944b284a23bc474924711c158c689a96309e4714ac3e95005a52e4a6285cc61d2911512e475819728954e368b68e6d29a1444e2d893baac8b077c1808efaac5723acb1f88f711be0e3c1c683930722551c421882f107a58acb2294b5032e23a44739113211a224c9c691a728fa23941e188ef2172237cb1f964511d60e4c1c894b511ca0f0c477819711d2491c47b50b991c20264a128fb3281248749a49331103618fc85c85b52009444eb1f88eb0726237c1c89645296a065c47488f32c5620f442093c711ca0f0c47788f72a8e589432388a70f1a14dc88991d71cbe4c4ab22c8eb11ee23940fa9644ac57237ca168393072252d447588f72c563c8c47056498b12162c76e562bac562392b23ce431f32130c80e5645ac562382b21c75728a5590631387d2ac7f23e445d88f2a93352644705609a106582286dc8e71126436aaf8cb572be22d62b1ed47d269158ae1e181ef2c5558ee61192ef18494f4631d93d0ab171e5cac556398c82410ab1bc5ef120951363ab944cac6b43dca5a563391ce224c29694d0ac6323cc33f879523554ed660788ef11da2fe489593b4ac4b589447b4e6f9cde3b72b17c6210f624acab16c621256558ae477924711d150ce60788ef1806305ca19562999c658a2af0c8f50c4e5782754cea91f0d58a667c8f66ac4f14dc7705625914e3ce2b11ceed1dc158868739298ac3f205440c89049f0f23bc7c3896923ad58763698ee0a76f23cc377878d2355491e32392469d7b3af49db561b91f20ff420a9214ac3317842ef93670da23b82b0bc5b70b6647c2923c797099a229caa85259a4b24032ac9c8f907fa105c90c538da11a224c8e85583abda560a943d5f71eba4a1c9c69592a49757d4aaa95ed24953cbeafa95552bda4e64797938521c24cec9238c8cac2b57dc9435441abda5554a205613abee4e32a31d5f728c54936af695552bea4e6492650e3abea5554af6939921c53d36afa95ed2aaa4e64896933b26ba48bc9c290e124a23d32a30d5f52bda55549cc9460a53357d494c523daaaa57b491e5271abea49c280dd5f520353c0eaaa8f02a48757d4aaa95ed2732490a873d5552bda439a7b9d5552bda3dca91dd5552bda48ea88ed5552bea57b488e5249aaaa492291fd5552bda48faa2fd5552bda517a7add5552bda3d6a7b1d5551ec53da6aaa8f68a09357b48245237abda555491b4f5fabda3d7a7aad5ed1eaa2ca459f500fabee403a806d5f720195846afa8c42ac1f57b4593560dabda2c92b05d5f51889411e8239154ac1323bc3cb848323d9581e8d383532429581647c92151282456a998c5df266146968e88e2d2349437eaf695f52aaa437c94c95f9223948c68768eed282147eea3e91fb132a48c2a47c84b11da4fa4426948f11c5580eaf69555249241247958f5aa61311f49845241a4823ddaaffc8e3007257fab00c951235957fe471810922870ebc8a14dcd909a56fa89ecf972279370e6e18dcd206d37e66fd8df9232557f631495c0abf723b41d791acabf33034a708c0eabef57dc47b8d6311523592afbcd632a8a3592afacc3911e61c1461d511b96a2446aaf9cf0b2a8a1fe49d44e939d323a4aaf8c5e5037223a278bc8ed1e2e39a44c491d8abdf04e447255ed963650b458e545791d22d0c5a79456abd7308c9568c24ab8723e4ae19216abd349547ae9340a56b4ad44764e9199f231f474855e7a95233f2af2c67b0d023b72af1cf9b207d578647a880d22d5577e94b95dda47243aaaedc8f5044e10148d355d9844e45f2aebd29b253d57565ab81b716b1574e5408a7f0a2e145448255d1aaaa2384535940d1ec5572e33f95caab9f1d1c4c78744ab9b3b74a5e91fe9ed73dacaaaca43226a2912acacb3716965652a16d42d2aaa23aaae5c7950d855726a2e8c1aab8f54949a155c58ce619e476e55c392b64252ae0c8f10eee40faadfc98b1089488e9609222a3df40144c191eea8d7238c018946aab7b51f4a68509d9846427461250d5986243546118c252b2e300436994af2b773ddc5b08b76ab73308c81c8c249d2353f4671512fa25e3a426f0d2011bc2471a7bbd3991eed492e9cc924aa1d74e648754f79a7323de2933d39924cd3cb69cc8f2ca1bf4e6486f50e7a732439a88ed399223941a647a8405062e469a9f4d3e920d223b2adbc2f911e144f689e95b5873a0e52a05d0810092502c8e955b38cfe23caad8c8eb03de3f2aad7cf9d1e7156b62018efaab5723ac21d944aab53237c01a92aaab4f046c1b455a58a723c2ca5188e4ab47) (ReplayFast.packedGroup 6 0x5b366728cf91a2649549198f712d9a4972b60c8f32d8223bc3c68c0d15be3dac92288e3117a23ac46f8b6f117635344c58c8917f2449468c94dd1eda49847aa96d711c229a452c96db285a065c4738b2b11d22d048948b3911ca498c5a793af24e22d94b3c967d166a51745a594cb1836596493590d51802582c60b96bf226a2bccb368f6f2bba4a5c94c961118aa43ac63692751902549478496d9250e53f463e8c5f18cd5afe5fc8b6f11d6065c4738b2b15be491447193af2cf22cd4a6596591802305c474912916823db49308b39169e2d94b3e945d1eaa498c9388c1b24d62d2c86a960b14b223b401c8d4d27222bcc9e5966d19b23dbcaee92972532584462a90eb2d7e49d464095072a4a52a4b0a8ce329fa5b5463e56dba9ba237cb6096d711e623bc47188bd11d6076cb6d88e10f1a262cb1788e3117a23ac0ed88ed00721334472813522ae43dc0b3918d1fb251f49f4921f25be239c89a9631112659dca6d8e5b09063b74849858923263abc38e96d0adb723a4a2488e4adb3238447484cd11de229c323933f1e1e1d3c9f98f98a89323ac09a9448adaf23cc47188bd20ce2392b6acc5f18cd5b06b6083cb11c95b4e4708e83266212048a656d1a662482ab67ca8125ba29faacbd6752c22565c94b94af2bb95b3689b92531a1a343c7f78cd925415b2e5fb91e6ad9331f467e94fd1eb944ce8dd91b725563f0489956c798da3202b62d46920c1432686491dca827504cb3a51e7a1d259d4b089119181e4a5a7cac19b1f2957063bb95c112d6479ab61c7570e953e5647481fb1f295afe62f8c6a9d233a446864f9f96ae2d6484d85ef1f3d535ea6b8fb29ecb3414a488d06a44742048a84da9833a36a491154ad9b5236aca564f1d8ce2390478e5267a4ce3d92796cf2d1ec949a69339268a4e33cb49344f71a01e3dc2b05d60b24e143aeb058c58ac1f582c62b4f159e2a583a930d2612c1d3de65be8f78ac1b2c44b065515a34e54527d2cfa511f13ffe7ff88f8ac5b1bc4b165443a88623aaa8ccda72a3150be71f8e41285d39d618a8137073e4fb2b3bc6fb2ced462e3d6918aa3f747ec47a4f179cc23c5a7a0d47d1e813d168408f449e9751a47a54e579cae39d2b56d6ad21d5571682695c4aad7458c7d24ef9a21217c440b8ef8ad1f2a0453f968f26dd587eb0f8d06ab5f08bc8f156c1ad8222f4479531f89964c7aa2fd45f21d542668c390991e1656bab2ad6551a0947be40a8d06a30343746ed9180ab2b2d8492056a1ad4256527bbcc5f18cd52ae62f94aaa47b48f47bb56c191c62394b6088df23de55ac47581ef03b604d483396bf1f6555ae47c88bb11e547be8f7956aad7f238489a94e8a3df23dc47188eb11be076cb6088e5026a419c47091ef2d7d45f647a884b0c5241c28f7c8e9099a229c47984e3226a1384826953129ba571490f8539285a445ab5fc8e311be239483388e12d8253a647987770f225a927d2c4051efe5812b38d2c723ed52ee47485390b12483ab5ec78d267d582647786472c115b0647996c111c6237c47588e52d7a07bc09a819729ba52d2b60c8bb11f15af647988bb11d223cc47688e311d6239409a88f711f2237c0ed803920ce23843c896bd2d821ea43dc87b711ea5274b5488e7075e52ec95896712366413447784831f495b0647388f313165af447488e311f2239446f906711c21334476803911d6076c47b88a7026a5b0489a93912a6240ec9e5943111ea14e4a749406ad83238c47c88e511be419c47088f311d259dc4c588b711725af4266879111ee229cb52943f2d821dcc474906711c213343c888ed007223ac0ed88f7114e04d4aa3891d2ce24fa41d795bf11ea224ca7496bf21ee180cb46900b049a47bc8b5917d1e1616b438482a31fba3be40c191fd1f355b06477933f0c8e3ce49f9874f0a6e3e62b5fc8e92862454429c8e551db95af6a6e88f8ad770aec8ad563796ae2d6484d9636ad7351c495556b78f5223d42028f7f2a455ad674b91f8ab8b571485c8edcad67458cb0256b1a0923dd283acf3d05f241d2b23ce492c8d5a2e624968aad5f23ac0f8819726195ab6595945ead5722ec47956a991e61e44a0396a4ad4f4cc490756a591e6262c8d55365ac164d94a92554daa9a5832b51d0e92ce958466179610ad3b3f6cb4e5613a952584aaffc8e303b604ecaff56a1ad2e2d82b4fd5ef2b7d597e4728af3275e437a9dad3b52cbd44769989206ace72a0453f967326dd469e47a91a7125e468a94ccbf911da4a6488e8c23184a2a0453f94eb0a1a40e2b4ed4691f0d5a6e96592e31dc14f2e4718135037e4f2a8e9d08123a55a667778f06ad2f44a45a1569590965a4e3d495bead233414683902507160e24868568f9de23a0a8c9d2df232651f4838568d91d652d47d9809f1e3d5a2e9df94fcad133d7467e518b8b12462ab43cbf911da23bc607912b200958766118c252b2e5872b36cadf11c6239457993af2cd9450e47181db22855a16475907d21e951ee9fb91dea9c35844a70947aad07305cb3a4ea9950203fc53f514391c600e48a14eb39d663aa2b40c0f7299d59fe7778edeacfb2dec7bc50ed9a0a43b4683567b9b9e5332b3ccb0f2c1959c6b3891b2acef12c4a135675985a5842b39ceef1d0555aeab588f8ace309e48d6566f9e6a4b1ab36d24f209159ae789803922d1))) (q (ReplayFast.packedGroup 6 0x37aa7cecf9d218d5b2eb6588ecaf230e746e5577daefa23c2843c2e9210d5e3ea168f9d10fa485a9ecc8a727b15e3677791449cdf1f6c3a14e859d0a39babc5c8f7233a24dc8cc5789a5365d7abc3c58521215e1611291a6af074bac900533d98ea53b499e57818e7e1d048a7577fac5e4012bbec21924015a060228facada7177cb6954cfa99e5a040788ece9d473a8c7529166a54f039c953539d8a664e72b04c8ef10ca5822bbdc21d234537168858dc51e495de6b8689392329557e969831d062e557c9c357779e163c92bbac84d1096238c01c88ecacf73784b3d91c6aa1323ac78f950926b554a6a948edaa44f01b491355d991da0e74aec5225846a48927bbcd1119fa52a4a928f771905436e86d88e6a7cf21749f35773a11a220cb025587ab0e484abb8cc7518e617f42ff976ca44337bc7d692211dbd5dbea6e88bb22b55db63af87651209563e71d8e371c72563c479576b9f3a228490b57698c3e5222ae2cf8f296e5712bb3c4b12775490e921929f1e5e449462551d191ee474476f576584265562bb1c8df006e03a48db57618f1a40f2a4bd49720415d7e63f94fcaebb3c4c8da575b8b3e483a78cc8f5044e3c62843c2ef210d41663c88fb4ae634bac10e821920e25cc447a4dcf9b9e4162bacd08123d95d5e6f78edeaeab451494f50899bc24222ba9c8e90c0a50c2af1d1092bc5377ea0485fb1ea641f44754f299cfa3a4c770516591de551c782916512a245fa804c8ed109640229e1c2fd2785567e476866b2b3d5bb647a868922be424cb76573bae761b7c794530d91d641f4986819f29ad419647581db20c9547ea2d951ea39323c48e491caa7472cd4a2b8b512745535e47581db29ad41066eb90411bca377c8e54dd79bae37748e5575191de1e3433f864723d937367888dccae9f3b74a0392d69fd7237c9be92aaa7c723b4975821d27c63faab50c22705c548de7b5925f15f659e459b92372d42239aba6cfc70e91490691d9240ae972d0ca2f561fac3e3412b13d6270bb55d264708a6b281a49227eccbf71fb15d1e969831722f95c6647384b12c65528e19394a2a50f1e4494353cd960a2c1c47293cd2e315d167e384f922b95d0e7558ee0a5ab23dc96a9060a7870eb49e1574191c23e7420e88e9099a3f5ab9fcf0b2e7b51a490953539d164d4aaaed55d11e95cee9b386e11e515ce647688592a4d474676795c5846646727c5cf8b2b8955f6abe91d0ae6f4e9c7d6503591da19b481a57359d4e4cc2b86d0f72e195cce04b91b0ae632164476572fa6925782b94c8f5109a1ea4b944fd79cb63f5a983ce9923564c1ab96cdc724615caea34903ca1b712c486d572991ea14a440790a2a65b07ac99651238096448ab93c6ef11121d54afe566d8f5659b2b92c8f511ce58cc29688930966428c75794eeae472a0428a8a7eae4322147c25301a60223b2b81c7552e055136453944cae3f53bc3e956399f3258e4770555d91265572b8ec4cd11d13ff6473852722de3a5490e55e191ea4b1c8ba95e11ff95c6ea779174aabb23d442c955cac07580c7b7571983123b7ab8bd3b32b3649fab8ad5dd2d0e3152b89d0cf29dd5c0e3a88f9908ea5c0ab88c185120543ee476867721f55c3e6eb9102a79f23dc6788fef279d4dd69ba88ecae1b3c2c792570b8af64422b84c8e903f65bc2b83cf2b2cf15c1620a811506fa0da28e2c0ed23895c0e82e9090a9f753ec682570191ea14a44079176adf75bec47a56ffa64a4fdc8b956fda1fa424aa09c27d0516308ca0956fb8a5248148b050d1a1a253bab7cd43b1db948167468e9924095bde2648742adeb03e48c7566f9012202cb3756f3a102012c8a85365a8ba4d92b78c8e9083a046c86e55a7883a569aa2cc8e9083a5162a64d4c92cb15bbe1d290feaddb148c838557391c2039cab956eb91ee04541b893a8a6f714d49bd51efa3de3412864c8f51c92393429494ef22c1399e2c1905d1cce39ac88490c8a2772384073913aadd32d847bc56dba8ba5b6a9b2cc1b26c95b9ea38890303da0392964d2c911d1574646f8a592ba15b966d88daf1b664eb2b71cc312c155b867a38ee0adbb577489488e69ee7239c7b996dcadbf44645fc56dda25257728c6c17b2319549ea939168ada318a435354db898a483ab18c8ed0cd61aac8ed4fd991de303488c9004ac331b3cb0c5653a5a6594ab17cf071dda41dab29c3172ca5532e59a94caadab3cbcb665287899a1d2291ec8ef181e44acb4154c591e60264a6256978982404a8ecce5923b1490692096972479590e2599642a0e741cca3c903e9e9f31f47a756d9aa92306a9b2cc3126c94a6663f8f4ead335a6483b52278336489ab60c1e52b594456131825f22294c663ab9318a35725bc80954c5a26a53148d5563fac7e5b02b36c62129115abe74a8f989ee33dc492e5049a0923dbcaef56c1ad8222f4479569fa9965962b35ca811d0629fab60d6c129ba238cb3588e911d6065caa3969f11d65abc04c88dead3f2384b4f88dea32712cc26291e8abdf25748ad566b91d65b04314884b2a8e537447188f313161ddc46f966b03b6239c44995ef11be238c83388e4abdf2384a749677226a138c84995bf2bde3f348c9816711c95a7e479884b29d244d427184e121ea424cb4f56bf9c3e240ab16c7b12c5943567b4924eadb7306cb6bcc312c1d) (q (ReplayFast.packedGroup 6 0x500cab4823511ed613647b82352acd612e3d490b2b0934ec48a253e1a0a63bac9f05847910657baaa9c2eb05ca554ac22d2611ed6497ac21c24f02865fca7f8c04b1fe16106a0485fb22b160fe21f8f70ab3b3934ace562b981e23bc935926f2c565172c1ed43318a560ee1d28d18aa3f41f476d91410062547ac1cd3a32cf960de28591e8b06b2cac9d15833a8b656c29dfd4fd2cae4efac18cfc71fc146364718ded231949b632295ccaf1b5e3499e57fdaffa31cabf1c8ef1c9e5f8a79dc6471e755e2e47b823306de5e2aad6c1dd08720eccad6526ba4d649b4afc8c1ab05f2cac9d1524f9ed6493aaa6cf6b2a9960b6aa29006aa9b5534a6588bd11e560ae44e8f60b05323bc3369350b04f23c403782e705e6470a890c8f50c4a20348b557e1afc24482a65c8eb16de532cb2c582595f659e2c11d67d1ef2532c5b6516ba2d623d2763cd0520da0cd447a4ecd9d9a3adc7638904a3cb094c8f1503f91e240fc79e91e4af0b36dc6dc8db311ea1014bc25449832e512273cc3171cf156a60f180f72b515e46bc888eca3f323dc8fa899723f1608684997a0b03f19fc33a915f11de23b477394b91db560763c686430e855fe612797f8ad475a8c62957dda1d25f72c0dc6390c365732c0ccb4f16c9605e40f882312095dd64259774b02b23bc60691192d05565e87494332fbb5f74acb581391f2065cc0357ff91e644d43779026a4a741ecb7757c7ab365f1a93cc8ed013a41f47cb821925c93b5676a85092cdd602ec0588f6ac03238426191551d021d12bbad77527d258044765439981e552460d926b2872406cb078c6b24f2541c9408c812a4a52a467e8d1124aa48cc7b8913724a6343467c8ce329fa31f4bff8c66aadb23bc11a956cb007600c47254dfa9be529ac08ce5f23ad603e26687911d4d60363c893d8b01714dc47b880f0f5247d2c04c8e50096239408c980387963c92b5dc8f922ea428c84696bb11e15806b009802adef1c0cb7b580791f2107480a55af842a56babdbc1830afa238a82bcedd20ae5edac02c3cf1df95f6614d97d8b0074fa4bba91b2a2ef4204aa38f24a2d745ac4ba9176afff3004bff5801a82a54ca976c90511164bb2bffd23d18a5374e9608dd32de15ff6bb68c74aff75754b47511fabaa447ca5757f9873a508abfbc18b12055fd607a806f23794af647682f900724af2bf9c39d07860e526f6cdf51bda3f726f9cdfb1be63f72b40c8e502fe5a02bf8c2172b5d5fbeaa288a1243158e67258e471c9a229cb1c570b9f725c2abf6c5371fad5fae79e91b29eaf1a247ab57e990b24582bf3c3272f6552dea5b837706fa51c2bf2c6cd056223b2bf1ce371c7257943c691eca90b521447a57e192fa44c2befc5f529195f76afc9674afb7305cbcbd6752f2e3092be9d5f12fa55f66110917aafaf314cb4c9674afab551444f95c2ae7311ccb9c57d3a25252bc4748eeb2baa3b7ab1ac8f50f525432ba9d7532c6a50c2be8c8f30eee5aa2b32c5272cc9464e9988f9923263b8285cc7b721715f3e05580a724015f3647c9545114e48640cb88e8af9713143ab874eaf9349847b5925ea30b027c019951e9fbb2394885891d1fb9416626688a720b1378e87c904d2b7d37666ec8de323095f1e9d996232799553e47283c90236553abe2c55b1e2256c447257c3917623cab5fc86521062112a65c19711ce2caca654e239c465afa77dc1df1df55f0676e86432b995efe8a28eeb26795c6e47188f50a5a2134bd090f92e355ef67cc863d0dde5d82bd9c3a52f655eeeaa288a120295ee63be877512095edea5e9768af6b4cc447357b3849e508a808c8f91e3e40428dfc06b00e646fabd8c86110d24d9abd7d545132240a2bd6d08d10f64852bd5c8f91e3e57babd4cf0b20255e9e78595a09b530e947cb8da8a1ff450487f57a582f6042c0af57a399de1f7c678539591de1b2c9ca4f0d844a3c348e657a191ea14b44268eaea3cb47947e091b8af3f237c8f591b51e2654faa6cc8f7083a0c5ca6c579d909a5502bcdc8eb28b640aabccc46f08fe3d5aa31ce0728a13dde6298c6d24f2541c9408f7728c55c7647090f703de5c748a85797acea565c3698c22a2bb0a3c8ae4e8fa812076c74754a79e16529a8aec28d22b958b633e962cabdf23e4af79094af0b23d418b88f51dbe3b3cbc251179e16046c88b5795815a02bc9004fd591ea0e7c7ea5793895e12f48a94da9826e4fb2aa2d545115223da908ce4b1c925034b3588e09e2b3c5458292611eda2b7c56e893f160d48de47888df11da0be43c3509991ee23a445584249e87237c7898f42abc7578c478572fae5e238ab81d70311c5399e2bf8e66ae9f415cba75241a482239ab92d72511c53e267c49098a73b38f49ce4f5b9eb648daa8fcda72a3d3ff67fe88e2adfb2654b7e50c9a192238a791c8931e45582671b9608a947528c47b57698f565da28b2c86522c94f8e10c93e2a60f3a349835653864e594ab77c24f2ddd5b0617e96c0a63f1bd498f5643ac8623c285cc6f1217157f6afe88f0a02b23e480a9216a44f0af49135225849a48929e1c1e5278546ae47491ab24215d1687b9744ae4f5c9c4784da59b4a36a278ece3b1e394cf699e8c72a18f36cc6d793cc9c0f36e46da93cc9c03380470392129bd751cc95f561391ea336cb0955c1ab8223c26e0ce071b82) (ReplayFast.packedGroup 6 0x3b82aecc8f1080a5762c63cb4b223d62e677798b8a51f4a3c245572191e21bccb905783a2d64234bc156b391f21014b5958c5add64742c61d7f71dee5ff2c5ed8bd29f9630660094ccb17f447c9228b4ab15362a48a258bda67a31f2c5dc227080a3782c5cc2ed1dbd62dec4298b591e20be403698a2b1675b64a1b511fab76447cb2c532996864ca447458b18af647f2a66cbf9299962be6008f78a8a32d0c4748bf92b925144c4393b32cb23002c56c35906b63c92c55d7c72cc55336a3197db27665982a31cbf911da305cbed967528c6598272cce5d1cb24242bc8d81b1dc161563789854afef31cc63a978d05de0ba4bfb587b91e2089c20291c71bc261eaaecc8f111da089c8e395d92f223784a665899acc66262c54c57b2ff959c647b93832ce1629e72e8e5922e13de676c9886b14b149cac6532996564ca4c5256e996862d2c47496e91ef2447c5959660b14b596488f95ba9eef312c7bb51c791e2089c20291c6b14723c41138405240137c60cb8df0b143238403b80e72041627e2f2921cb13b3dbcaee8bf911da4014a3190deb1372d642cc88e6b0633e64c18560fb0da338aa1bd6d7286e583ac4ccb4b2cb1625e20c841512056256a7096caaa4f0a8c8bc563bac76588295ac70511e55c86b9088f0aea32194ba851bbaf323b82881c8df220646ec95a8f132a4d624ea7593ccafd35fa447a57f3863a5fcac48d2eb2a29623e3cb93d8ad5b577488f96ac9f9743dc3028fcab11b3c7ca5a5873b0e623ba8cfc8f7233e25748cc57d9afb223b2a71c3cb30d54e7e4758099273d427680287672d31611e84698469fd7237ca3880991fd55de69039779241d587668288251a0d41de83b961d11da44ac4774f079e0e4274a71560badc657e4b05588ba1aa5982c44d7c72cc1621eb6b960f2bf357e460b55df98aa3dbcaef502391c201e40258f8f012a408ac42d1851db56166476829b30b1620ea0485fb207562060a59416b0ff10ec18e8394b0fb5024b9251a5a8fa46928a4d5bb2cad385e70b91489ed73dacb068af3249d619e2669866adeb4afcb7a8edeacb32cacb2c88e69c13598457990d4acb356ecb2c912916865982708ce111c12467ac3dd553257d61e62de93f12c9142ceae1921711ea4b4c8595877a11a220c84a5875af8a612ac39c78d26a961c620b841b287959067fe8e7d1dc24b1cb20578788ea5e1ac37d5dd279a5982c36d4fd2f7e31f2c35c8e5009607d46f758698b3a483a8e2d6611e563dba70ad2bf1dbe0624ac656f3a8123b2c84f56c389865b0a9c0c85927015ce6b9c88eca247448cb794eb19d5a3ac48b354579da2515a8a4d1491c2a4712c33c7972aa15866b0c9330b0cb18a43bb91daa3831c0c79d50558ea2442482a8579238159a61119668a34346844a591a2a8df576cabe946ea9932d2cb74545197f223b4b6b960f28a2305c70395d51802598ca644f699ed2583457990d4a48311cc8495297a48a598c94b8adcb0c33d7cc304f2d9eea3b449328f2cb0c73dd4768926530b6618abe0cf751da24994a2b9862a90b521447655c5ab8a23daab4c5892ad13c0ec2e8f02ac1f30ccb0750eb986643aab05cc332c1549ae61890eaaa9355249354ed9aa923072a2ed45d24d53de65b18f78acb32d8cb2c4f159e2a2ce27aacf151ea949869308b389da3498459d4f75a4c23d52a20d4411ee93dbea208f6ea48b510459b4f6b9ed6491292fcf6b24bd3da67b49244b0732164c1c581bb0363b72769ced31da23b644768fdb0cd64dd2c19d83311d546368c688e4afe7093cbf94f0d9e1a23c2af2d5e52f813d6e7ad9240b0ab1edcc2a4ff19fe22392c2bc52511cd5a4e4329692b03b1bfcc0e57e1afc223b2a24d44911d54a9e95388deaf7b3934bde57cd913e5f32b8ec1f52e3946161289184a73b39049ce5229826648a2a88d51111bd411e82388e0a3d313148f455ad85ee56b2b7bc7912ded42e633990b8ac1338e4b045307a60e23a2b36c6f12cd94c7e2c5931eab3b3914ace58398a5a4b1c31488930fa55da633886ff2ed1618693298609e5b3cb45959838b08b61145b7985716763cb4b3e8b2b2745618eb3e8f2cb0c360e4796585fa57e057ac2ecf6924bd616e4748b412252606288fd5f1218e566c88f58598446443ac2bcf5516764992bd2c3af2f495f26be488bd11e55f26be48b6f24e23d549328b2b167136ce6db8db91b66551445391d0a453046491456dda4765b727eccfd911d947ae6068c1711de5e5ca708bf69bb32a0428b8a7eac27336c93a950726be584aaa7d4cf11ca23a40fe811b2a9e3764767558dab1a238a95ac8df22064ad48f558558cfa5222bbcc8e521ee3c2cbbc574b9f1e525a9aad81126a9525e798922d292d60160ff830530095b76b6e974a9c9339247219580a49b51849268d0eb0a723b48b3913125d6520abbdd77b11e947b6470809903e255ca76aced5201555deabb88e4a08b1bc48224e999d1a3a64809516d9e2600e48b657fb899a1e443a1514b92e2452aa2fd5dd28be4dfcbfd5811b02247b28f4c4b30bc21d5c8f4563391ce12ccb19549f9a0a341c413949f2f8e238c94bd3af11c9538691e94e12ce940b647080991f1e40b2b08d6752c2257e494b551d86020794a8e4efd860a0f1c77e5851a28a50e2c27c47526895df67e084b12b6f56dcbbe55699f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x596e629965b201f336c47a913727a6495492c8f7124664a14a548fef19dd49766888ce3226d5b7e60688ef24de5b7ca2e5269af0e3b82b88cc7318ea4cf417782e92e214a0e57990d4b14b238c8a298a93149406663e9018a1c7438c68752a1a542343a7aecf5d25053d567ae8cfea95352a49415137a95233faa7ecc6d190549de6359276a4c731ac6414f759eea498a7afcf5f24c549967ba9264ac1b3d7c93252579a9a495a92dcd4d24b549666a69258a2a73f048a94f4d9e9a3c547b68afb249e583459a911b2cfa5724b6b8c6b19025494a548cfd169656ec6008c172cea314c6338c7d29fa338c67c8d1321de44dc7aa926524d2517480d92732a0e4a14919925d201e35fa92ed25d11e657dc68c843f29a557deafb95f52aaa57b49cc922f26ba43849c2933b225a494468d902f1a724394696502fa05e3512afbd5f71a9e3fb46ae55f7abee359c7bd8d7b1fce35c2983d30711e938d671a8fc8ae87157cba158dfb1be23b2ab9d57322754c2e98588ecaf07428cbc1526da4da3b72828d051321937a66f488f8b227644c47a57a5826a5e92c5dd8bb11e16386c7088f0ada319d4b685697ad2e23a2994d32911cd37c66f888e8af0f5e1c47154e3a9c6239276bced71da55fe618a97f8af5f4ad4bd758cb886e632a8a5d14b11d5620612c9880a343468447a5441a48a5102bdece472f79368e6d19184b16762ccc7c52459ed6491289dd13b314248b4bac58bf94d62b747b488e314b25744c5f5389a8d237149c4592390ca4e1a985c8512615584e6a688e922522d047ba92631da2616c934926f2036584cb6b95c929922cac59a592191c623a429385df2b1a3a24809532391da19b49918ee0ae7f23a4b61973f2d2d647e2909202b23b23840748043292d4b4672986c2b18b23dc1e598c4a6473ea4991574591d2229cba253598996544a824d5b9209159e63ad9330a29345246294f039e0659e2b37ca8114fe4844053966f2f0564463b09672a107191c841991126b14c3e98792d0b2370c5caf9834327fd5756add95d52cb16466477866d1f5263dac26c8f706566132c8bc78d11e562a68a28579315143ae4768bf721d56456b658c529bd705446f54fcf91de1e5c7e759138c4e209c8b051d591de1e5c8ea59118f1a23ca7fed3491cfa3ff47705751aea223ba983c52b260e458277ec41903fe3bf277ad4fb2c3a3bd4852590fa97a4ccc76e590da35e3eb478590f728615586474889d2ac1642e025814704b25ccabbfc8e308ea4c9aba4c8e1281a29ac56e88e32e92437caee93b32efd4b9e471847525cd3e56474811b1f29642647b92c1309a3b6ac83d0532b9d52069139480b20b16bc2d88742ad475774b515783af0645d2914c19d245153264748b4122525322c7bc8ef272e4754a349576ac2b336c6a688f918aa31b464095252952585467194fd31ee31f27bbc8ef22323034ae496e319e223d47f78cdb1a9a3004c0a95f91eee449462f9612ac834d24b20549191da2144acf587f82860f0c12c987eb08719d433f88ed308623ba91cd4fb2c3a3cd491c56db97ee23b44778c0d22325b6a952d24f11da23bc88c8c0d17ee5984aee8fd925364a7c9508d0f21de48cc7b89137254a52447a6559f91da1ddcacf58f3b1e64a7aba4c8e1281a29acba491c4b15736e4c55969ea1d73004c0a5139837644e420952ed95e65882c63c68d0d2245aac65c3a32d8163ceaee98f2a32f0abc8cb5707a4be2becb8392493196631aba1c8ed10a250ecba15589a766566cac45723ae4623d45408a7f2422376428992ecadeb0a9cb7a4df991ee04546fc919eabf349acafc90ea9c9759d4a708e4b1b7259ccb6e5615a9ba58529bfce4b1b724dfaa47c1db291d6406c808c52a923341468394eb24225242c81cc0d11de627488c9620b1f3303447796d931f14ee619c93b8b2035984c7fd5dd29c3300c60b94e0af4b076c01c97a4b1fb63ec802559d96b256745ab4db99b7236dc78358fb9c86391483b4e4b9c96393483b4daf9b5e36c478358f9adae5b7cc574ecd9d9a1f4a9a9c8e90de622849a95707ae0e3daac32d86511d95626ac493ccab2b23a48948b412cc62d2caca8b2b2cc1476672f91d8b1ef317c63358f597ee5b2c87490eaae8b6334ba28f0eb1e73f6494d537face63dba791d3071e455756aea937f31e35a3c92452399a0a341ca7d9445104a4f7ab2fcaf314b2237c927965f2cc253ac9089238af2f296446f96752f2e308c61296612fca1b4cb399248ad2f1784b4b58efaa4a4d066a69340afeb5fd446f58ed864e36a2c75d4b931095b4642587772da163a657990d4b1cf20848ba56bdad7a23baafdce072d1d517e52c924f11be5984a2f52bd91da00e417c8227257a2544afd5627a97a13344539059301e634c9989626accf5edcb3358e5864e5bbab2ec8a709964702c69d4bd31a557aec0b8ee0ac2359d4b0895eb2cba5f1c7b954ab9a9a52aac71d2d30f5e4052c70c4b10dea514ac6fc8930c524c3c3bb86ef26024c6496858ddaaae3abc79455a991be593cad490a4b1b7062481b588b91c62b749d9988ab1b35774bee4de99bd23692c6bc6250fa563568408f0b235d634ea9a8edcb1a35ac4b2c58cfae7647f2c66c8e9114e4b8ab5ace892d6962665a19898a3ef23dc323886523ee3a3479c58cba48a3cacb3158c99d12) (q (ReplayFast.packedGroup 6 0x49ec5fb945d2036238c476885111e619d459a83171fde33c468c940d3026317c5a0969f315e300493b9041181e435c8208c0f11e2468c47588f7062e101462f8c4b14d623848338add1ed261145b7985d1da2026459593a32cfa49ec5fb945d20362cd4c09969f315e49dc6008b4120925f6c8948fef19e23464a06813f02823dfcbd5821d1912524c84e95dd14b23dba86bd39f25ee52d40ef819d1912435c38283e51efe5bacae294f329ea0c0c99b906128d208cc140941304fa40f4b9993ef18a6308c789933d18ce3ac452c93631e9e53fcbe38f092d122bcc94096d4a1af2fdc8d18b6f14d623848338add1ed223ac04c8b2b166a23c447b831730265a7c6008c1718be312cc22985d1da24e8cb3e945d203662bc93b8b411dfa41248948fef19e2401cb0d95032cea314c63394fd2a4a3c2494092571ee2496492a8d112d1253fc63994ed213a526caee95d12cc142765fb88ed2d96314c63394fd2a4a3c2494092571ee2496492a8d112d1253fcbaf8c7529da427494d504191c223dc8d188eb01325f6c77e83cb062e07d4820939f25ee52d40ef90d707ca5bac9e050d7a34623ac4709041013223c447b904919124e7c0ef92f7062e317c6258a6b20ce2b747b4984516de61747688b2b274659f493d8bf728ba406c59a98132d3e62bc93b8c01168244a47f78cf11a3250348038a591ede5774b658c5318ce53f4a928f092502495c7b8925924aa3444b4494ff2ebe53b494d949b15e6437a9e0d5c529ea0c0c14593c0a08323cc3c688f1234623ac47b831730261014470809920925f6c1e5804b20ce238c93d88ed10a219d409f81411efe5eacaf7950b1b5654f410e8235285a0a1ca4990412b46405c7e38f3f01d201fc76790d7233e3c2c08a920f1dbe3d0477882ed2ef64cc43a28fa30d621f046e65049880a23ac4748f951cf20aecbcd57db91e622ecbed57fd91c65ff4bb898a50afe613aa4dc8f1080a53dca4d93ccafb749ec8d18b6f14d623848338add1ed2617476888eb16564e8cb3e8c4b17ee2cd447888f7062e604cb4f8c5f11d244a4c22945d16823fbc68c940d19125f6a93dd1a311c223ac0fa88f7311a23cc45d927ab11b23c44758da3297244ecc46527b9896468c5b78a6b11c2419c56e8f6930ba3b444758b2b274659f4c228b3511e223dc18b98132d3e552480d8c5f31f249dc6448a6b15ba3da45958b3511e223dc18b98132d3e312cc2e8ed1274659f4c7c8c0d11de23a48948b4118be3fbc6788d1911c62384a06992917f2300457990d5299a314c63394fd2a4a49ec94092571ee2496492a8d112d1253fcbaf8c7318ea53b494d876705da4f34824541d909a502447882f93146471c7e09127283a3c0482987c30f8a1efc44793312b7e18f4434961923e564a6471912915ba44645798a591ede5774a708c5318ce53f4a92927b2502495c7b8925924aa3444b4494ff2ebe31cc63a94ed25361d9cac49620a5db2b74471934914b23dbcaee94e118a6319ca7e952524f64a0492b8f7124b24954688968929fe5d7c8a2929b27664bb2c93cc5326c6319ca9294ff24f66496b449399a5024e62b2dd25731e75a24af656cd9a32549493d928124ae3dc492c92551a225a24baf929b15e6640a806ccf111ee3da4c2e8ed1274659f462596db17ee23b447a884d0a5a336459a8d1911d22d04b4f9129180260546298c6729fa5494af392852c1e49549198f7124b2403444187af15e645d486a986f19c65b3467c8d0d1a0a4ec4a4f83832cc25efcc79560f99e223dc6888d131a0a341c9d88cf90706583a870ccdb21c161be62588f129fe5d7c6398c7529da4a6c176986f1fb15f6e678901b15ba3da4c2e8ed1274659f4b6d927711da2fdc600981518a6319ca7e952524f64a0492b8f7124b2296492a8f6f1a225774b448fd92f1151465fc8cdb28a24ca49b18c012a4a5f6cb2d57599892417c9159014a30b17242e58742a5c723846dc90771f1e4b8c87b9496a047408cc844ef9a8963be4482526da2be3e64384943b209a49b2b50c4052d41522e47a840529153b4e47b841d1dd63b3c88890612a8e51a4c0856f59dbe0114b7a54478796511ab14d62924b164369e79384a34722f447953439e9e4d0a6f6c8f51bc23b3c76f8ded234562de6d188f11efe62da89dc13f1b4623c4a5c8f7f316a516aba5c8e11de21904ba54fc99f8e568a934d3a724d1526ec4b82e529353f9e3fd93d8b11f191cc474f7b99b649dc94d95072ebe43827f6ccef2fad4396b259354a01f336c47a8c6729fa549480795e719c64a14a7f925718ea3dc43b3902fa4b25234a635711a97652f2bfbd7f71dd65c42b85d2572e15494692c8f70a41b095c90658a391e20be4c514f03b15e52aa795cf691e563c0a8a5c8e1009623c403780e71fea37748a59500afaf62bc6009277182e541c94092571ee2496492a8d112bce54949b1926318ea319c3b397d6a45f466408a922ea25b23d4113840505420994a37533b9a22338c92d93cf1ee24e168779258a1c3338c807514ba06643dc8a5535d91e201bc1788ff4aebb01bc073975d30a548be76f82ed293563be9b1950731dd4e6692b95ed9a225c2eafb8f70ae07238cb8185272e16563292ed25d24a9555692b95f5aa4a4d0c7b854d3a98e4962afbd25524b14d0e9a19258ab8f3dc49b195c724b1) (ReplayFast.packedGroup 6 0x3c1cafb9675297a1dbc629847325ae319c9a294fd1cba5494c548f092e8943f6a018141027e3dfc47688510cea1014975821d21fa516c78f94bd1dca548ca449512ae8b53fc9e990e0a9cf23840738dd7204157de8d18b6f14d623848338add1ed223ac04c81f50cea53745958b352d3e30046078c1730ba3b449d1967d315e4994938945d203649dc47488a7117222dc68c8f072cea314c63394fd2a4a3c249e9900f21c233bca7f8fef267a431c7f6991c9cd739acc2951bb91c623b442894dd11e2101447599232abe548ca168f1f043a46eca4951bfac0a2fdc8d18b6f14d623848338add1ed223ac04c81f52fb623cc47188ed0cea0514a6e8b2b166a5a7c600985d1da24e8cb3e8c4b315e23a4453927500964994938945d203622e445b88f1028204fc7bf84051a3246fca16819f1e3e458c10e8c892926378462f92772376303c60b95f72346238447581f520ce23c447997db2c0a051447188ed10a219d40a0813f1efe49d402580991a3253745b78a6b15ba3da4c2e8ed116564e8cb3e8c4b24ca2fdc938945d20362cd4b4f88e9280646fca168f1f033e458c202821d292646ec62f8de11912229c45c88b71dde36c4703984f2caa3fb4ae78fc9098a52f43b4876f1d5611cc89894e725ad57de783967518a6319ca7e95251e124f4c870900f29fe33bc63a933d2f7e3fbc8638f0f1fda1ce4c8e53d391d244a45a091a311d6238404c81f51656419c47188511a322dbc83687a920062bcc52c97fd2e9253fc94d8f5d253e495c6728f711eaa4f4cafb4fed981e2dbc56e8f6930ba3b4447188510cea537459593a32cfa2cd4b4f98af11d244a45a0926524e2517480d88b9116e34647f68b2b2e8a64927f6c8452d2a1fb466d8fecae8b1fd46774fc98e9a573c9168fc8a37723a4475809923765d14143828b258546ee323878d114e238ca0188b9116e23b44288675309e42143a294bd0ed21dbc2628eab2375613e471876520a61d7c82e984ea37f23b44288bf711e2101462588e12ede57bcaaf916319de303c8df806d18be3fd490083371d8e336c64497d6a4eb312c535985d234623848338add1ed23b449328b6f2c0a2fdc93888eb013207d4bed88f311c623b44288675028a537459593a32cfa517480d88b9116e23c40a0813f1efe101468c88ef2d7a5b6c43290ad32461b2466d95232ffa532c93a8c01302a314cb638c5f24fa319c7a790e1191253fab02c8f32346238447580992c0a55ec45f902aaaf7468c47588e103ea0264b028fb32af660246d1804b11e223cc84c82bb1e3e22fca5a509991e2089c17c840511c202648e398b531763ffca008e2b1e62408418290991e7d3d46785977f2d4d426684c8f5108515816479898b234623c420288eb2af6368c09f8f7f316e0c8c47988bf2c0a55ec8d188eb027e62dc19188f11b463dfc62f8c4b14d66174470906715ba3da47688b6f165661849d1967d11c623ccbed8227028a628c17c91c7317662d47ff8ee9049a4b0c9ab94992c56406c6078b352d3e5b64a1b927711d244a45a097f1279a3224c048cef1a3222fcbc488f3117e22e445b957b234623ac470906711c623c4bed8227028a368c09f8f7f31460be48e398bb316a3ffcc5b8ee90646093496193572932303c6258b6f14d62b747b4985d1da22cac9d1967d166a5a7cb6c943711d244a45a097f1279a322462f980919de012c0fa8099324a612c8969235060a0f3c8255789a89e595cb2a8c5318ce53f4a928f092502495c5798f7121aa4964b3092552bba3444b4397892d114226426885127ce4222c92c8e310a2617456e8f691da22dbcc3093a32cfa58ac80d92771a32217cbfe8af326c64354a9296611e125774a198c5318ce403ca7f906d32495266aa288e100960be404c878d0cfe219414595a3202e52647e380b11e7647048378de30ede5e62c04c8f111d607d489d94b9301262daabdc8f105f25f6c20288f32346238447581f5013223bcba8867f10ca4204abd870505760af4a2d8fb3208223a445f902aaaf755ecbed88f32ea24204478822705f210148d188e120ce238c47581f50132471cc5a98bb317223bc3c688650cfe191cc089751210210140a2814130963ffc8b194991c6648d40cb976eb1733ecca0090211f8e62e4a0488f311de1e34bed88650cfe191cc089751210223c411382f9080a468c470906711c623ac0fa80992806229c82091c12b9e6074a5e905321f23b8cbf1980b2c96458ca8a58b991d222fc8155499aa8a23840fa8099202e52640748fc70e8a62e482952359c56089c20288e10132426421392351e7e4da48198e1901d203aca37d52f28dd55ee47988ef0f1a5f6c432867f0c8e6044b5e9751210223c417c84052346238483388e311d607d404c957b0e0a0aec15e945b1f66410445f9048aaf70c5c20288e10132486caa2841d08320d5c20a957b1e2262b2abdc8e9062e219433f840511c2612caed93e907520eacadf88b711725dbca3887ef2c3250b4abd504191de191c3c688e1114e40f4a4b991d30e6039c0598eef1e1a3b7a93dcc7318ea0ba4177937cb1fb4514c7e929ab1ff3da459a88e916825a7c8948f6f31fd5f6ebed88bf11e55f6e47988bb11c223dc8d188eb013223c482497db1dfa0f2c0259129189629ac8338add1ed261145b7985d1da207d459593a32cfa))) (q (ReplayFast.packedGroup 6 0x23844758099237e581445f902aac0b312c535985d234623848338add1ed23b449328b6f2c0a2fdc93888eb03ea02648df8fb316564e8cb3e945d20362cd447688f30cea5f6c47884051a3223a45a0969f225262bc60090ad0e0a0aec6448c5f24ee4104af488e1234623ac04c81f511e623c420297db2c0a23b433a91bf1f6623a485687052082012c62f8c8917ee2dbc535906715ba3da4c2e8ed116564e8cb3e8c4b166a5a7cc5788a722522d04932927128ba406c0ef88e3057e0b048ae95f70abe2bcc86a9021181e49dc5fb8c011a322dbc4758db11b6a381ca7196552cc222fc6779220a04340847098f0d05d60b947058fc90c8a43e42658fb1245a405c8bf80b5079e0eec7f555f7a34623ac470809903ea23cc47884052fb6581447691bf1f6623a445390ad0e0a19d4820804b22ba317c64482bb17ee312ca6e94b51e3e3b8cafb88f32346238483388e32c0a23b442886752fb622e445b88eb013207d44788405237e3ecc47488a7215a1c14820804b22ba317c6448bf7189629ac7778db11b6a381c7f655f7abee36dc81055e998e64d8ca928f092bd2238402588a711d607d404c8fb30c8e3ceca4b8fc7016a22fc9b494b5050e5ccc78f55e9981e305c57990d52bd246ec6298c6729fe22fc89491a316de43848368f5d14b2495cba48e2b1ee14ba617282eb120538ae94d9259253e49546728f551a2157a69b192772a4a3c2468c8b6f11d636c46da8e0729c65954b3088bf19de5774940943324ae314c7b88c6724b253fcaf451bba86659d4aee988b2c5d4886aee909ca2bb23c48428f3b05da0bc47e3915d2441410645388ef2ea2191c4329081208142b647090ad009658145fb91a316de29ac8338add1ed223ac0fa8099237e3ecc5958b352d3e3004c2e8ed1274659f462598af2fb6238c932927128ba406c47988f1080a3464a068c5f24ee46ec6078c171c5631cca499363191254947848af311d22d0445f8a592c22314c63394ff21c24ba483698ad1eba33bcb2d4e2b94d6468c470906715ba238c7158af321aa23ccbed88e92806157ca5e88eb03ea581404c91bf1f6642b402591bb181e2fdc5b78f6930ba3b4459593a32cfa312c59a969f315e4994938945d2036317c93b8c0122522d0497b88f1080a3464a738225204236c46da8e0729c65954b308cef2bba322445f909ca04323a445388e11f1e5d2c7989021292e48b47e38ddd0c8a1d2476f96490ece3baca4354e791c2012c47488a7234623ac0ef88f103ea0264a7394011e624084a4b922d060a0c0c7e386410c8a1d24b24876705da0bbc78789031dc20eec77597569c57468c47588e103ea419c47997db2c0a02648df8fb3215a012c8dd8bf716de29ac56e8f6930ba3b4459593a32cfa312c59a969f315e4994938945d2036317c93b88e9114e238c47688510cea23c420294dd116e22e4a5a942d191238aca1792eb1fea23c4a17822511e6468c470906711c65f6c47494031c563b8ca5e88eb237e07d4b0288ed10a25374a5a90ad191250b445c88b701323ecc02591bb18be229ca048bf7189629ac166914b2bee4f347778db11fd93fd663993632a4a3c247fa8c0f11c2012c8d18b6f14d6419c56e8f6930ba3b4447581f501323ecc59593a32cfa2cd4b4f98af11d244a45a0926524e2517480d8d19281a02e40598a592a423cc47b7828504ee57746119433200a314c94e8f7b1bde4f4a7facff5292a02ec05b91db2a423cc4810973b050a3f1cbbb920e9fdb613cb2a8fed1f9150be47991a311c2419c47197db11d2500c7158ee3297a23ac8df81f52c0a23b485688f1191202647d9804b2376317c4538bf7080a312c535949329ce5004afb94971b62381cb2a8fec9c57468c47591bf11c207d4bed88f320ce238cb0288ed10a25374a5a90ad11e2067c644942d117222dc04c8fb3009646ec62f88e9114e077c97b8bf7080a312c5358f1f1ffe0874a4994e7280238ac7989021060a0c0c7e390b712063c3ca7b984f1fda573a8ddc8e9114e238ca0188ed11e2101447588e10132191cb2e91bb0abe43e441d94bd292e50bca0051bb91d2597447188ed10a2648c8dd8ee3209942b647491291682468c4708b2b20ce581456e940d14d62dbc52c8f6f2bba3f64b028bf723462dbc53588e120ce2b747b4985d1da223ac0fa8099237e3ecc59593a32cfa312c59a969f315e3004476981518a64a74a7e88ef2fb623cc33a96bd0d965d4484088650c8e23a445388e328064994938945d20365024478840518be49dc94d92991e1242b42af94bd208142b64328d1929ba42b445b88b921c2629480c5041a08202dca4b51bfa346238447888eb027e0504a6e8f7f237e489cb5951bf91e2468c47597db11e6238483388e32c0a537447491bf256243f4b028bf723462dbc53588e120ce2b747b488eb013207d4bed88f311c623b44288675028a53745958b352d3e30040a088f1027e3dfc93a804b2376303c60b985d1da24e8cb3e8c4b315e4994938945d2036317c93b8c8911d2500c45c88b7080a3464a498e5d2346238447581f520ce23ccbed9605028a0504478813f1efe49d402591bb18be46fc64492b1123e23a445388e3280623b44288675117222dc5fb8405189602645358eef1b6236d4703984f2caa3fb47e495cf297a131475584731dc239ac9a24e5da9ce) (q (ReplayFast.packedGroup 6 0x23848338add1ed2599c475809908764d6ca658c4b30ba3b440a19835304663e49b198452a92406c93b88f7077e33c40fa8fdf11d244a47d3819f16822caca068b6f1fde322489e952511da2fdc7848c0125022964c0a8f6f18a657746338fd929fe4a6cb44929f1a22339492d93cf270a60fa89ed64d2279599e47988bb234623acb3388e111e6026492e91bf11ea4d543d488e12cce468c83388e319b223cc53588eb03ea02640a2813f0282373478298a120422b74471884d15e64354b4988ef0f5237344318c5f20da23c4913852d1a32312cc2e8f691da250345b788eb2812071ca9f93491656611478993a3166a3224b3e962b20364064677986d11da2fe417c8fc329025f64a2793cd2f1a6344a1c5021917e510a92ec8bf205561b656e8f6930ba3b449d1967d11c62134296934915e64354b498c0f18be41b468c88b714b26294a209273223e3ccea8398b3290f4a04aaad3632aa940669609812a6ab468c470966726aa23ac04c902b117e23ca9aad66711ee23844789227234623ac0cb88f3027e05047bf92c1117e3e82b33c8f3117e312c8d18b6f14d66174470906715ba3da4768985b2cfa618c47581f50132599c7d98b2b166a5a7caa4901b2812317c9aa91bf11ea406483688e911c621342968cd911e6346447894b5285a06740cf8c89290e617456e8f691da2616cb3e986316562cd4b4f9549203623a44538c5f11c623d4836912916823364a0697691e6643e4b2e84cb14b2303c7878f6f3166577493b94332a0e314c63394fd2a4a52a492b8f7124b2495468895e7226e33bc67194e330d9521e4768bf905f23f0cc4298af1dd252e410c927719de513ca83928124ae3dc492c92551a22579ca92936324c65e34633934918a643e4b2e96569e67502447188f5109a14b4a9f93491e65599e47988bf1896468c5b78a6b30ba23848338add1ed2618c768985b2cfa406447991bf11ea238c42688eb028a5a4cb15901b181e1ea46e6886310be23c409f81411efe317c9aa906d11d244a45a0852d19b234640fa8099281a2cac59a969f316649dcb338c5f11ea1ea483688e3109a14b466c8c4b28120704a9f93491e66595c6298c8918ce541ca7e95252952495c7b8925924aa3444a4395e6accf487c0cf8f1f1912541cb338b2b11c62134b498c5f20da346456e8b6f116e2964bfe8f6f26c65774a92943329524972b33c8ed17f20be47e194b9043233bca279671a8725e34bb89348a4bb314c92b8c671ee253fc92e9258a90f33bcbd1984722e93cce47488a711ea1ea4426852d1e665da423993312a26592478084cb095e521a9aad1bf11ea40643d491a311c2419c47488e3109a23cc47581f5013223bc43296931b9a157c7d9940911de219433f88e328061ea4426852d114e5d44323878d297a4204c5393552ce2599c81b5019a03222fc47954b791c2026468290a5296e0c0ca7a50199896468c5b78a6b30ba23848338add1ed23b44c2d967d30c623ac04c81f516562cd4b4f95492036406447b88e922522d048df88f519b23464478940d18be408462f8c4b23462dbc535985d11c2419c56e8f691da2616cb3e986316562cd4b4f9549203640644749129168246fc47a8cd91a3250349108c5f1896468c5b78a6b30ba23848338add1ed23b44c2d967d30c62cac59a969f2a92406c4749129168246fc47a8cd91a325034c948c0f316649dc6449507215a314ca1995dd14b23dba910c8ed17f244ac60098af191249dca8390ad18a659d4afb90e8a0433ecc90f81411e3e52e46448bf7180262bc52c92771ede541caee9915b22a42b2afbd5dd22bb29647b755e998ce4a6c94c592998be312c8d18b6f14d66174470906715ba3da4768985b2cfa618c47581f516562cd4b4f95492036406447b88e922522d048df8cd911ea23cc68c88f1281a1e3452c8f6f2bba300c76c988724ee64a4a5a819d033e3224a8390ad18a663acb655929a34623ac0a2813f02823dfcbed58c197f2630280cc8f3117e468c5b78a6b11c2419c56e8f6916562cd4b4f901917f23004625985d1da2616cb3e8c0d3166618cb6f901b18be49dc4778cf1168246fc66c88f51a32238c644950732522b74ae85929a99a314cc9450ad98be33c4c94cc6729fa5494af392852c1e5c2a80ccc4b23462dbc535985d11c2419c56e8f691da2616cb3e8c0d16562cd4b4f98b330c65b7c80d8c5f24ee23a48948b41237e23d466c8d19281a40648d188e118962dbc535985d20ce2b747b48ed130b659f46068b2b166a5a7cc5998632dbe406c62f927711de33c447b8b4111d246fc66c88f51a32503464495073252341468393b107065efc9b195252bce4a1492b8f7124b24954b078c6718a62964c7f501997ee3004c0a8c5318ce53f493e929925363f64aee8a591edd4a6667888f72532579c94292571ee2496492a8d111a26341468393b119f20e0c80c58fd82d205ac9094db59b6a3bbc6d88e0721da518e5fc8c0d11de23a48948b412cc2518caee8c5318ce53f493e928124ae3dc492c92551a22579c7a798fd2531406667197bf20315f6e47188f5109a14b4a0481c12a7e4d24c2384732a1e581430f86252c924cc485d560591ea2134296950d22c24b4c3d987b121263a14bb594bd09963a9c79451bf91e622ec8df546f844e101482982ef1dd651ba8dfc8f32346) (ReplayFast.packedGroup 6 0x5e7c63380e701d203b47c78f4f2b7208c4784900525364a648cb8cd89e4323a4b84945902361074c098fa100ee48647018e2f1e420d0c6fe99132a72515489c51f5a886487c4748b412d3e44a4b6c8a591ede577460191eb2c1657e4939936323ea44a4595940d14b23dbcaee8893285a4f1c8928c5f11ee4b0468c8cf1181a23bc04c95b31efe645c9f188ef322e3dfc04c95b322522caca068a591ede5774449942d278e449462f88f7258234646788c0d080a3fbc10e93ff11e63c643778893278e440c7d4934c9e3323b45fc82f9254e56e48028c5518ce3d3c784928124ae3dc492c92551a225a2464494fea7c7336493e88f32ab223b45fc82f92ec64a9c87695b92502401492b8c5527c547d6474912518be2b747b4985d1da24e8cb3e8c0d166a5a7cb6c8b411ede44a4aee8c0323d657e49b18c4918a6319c7a78f091a3247d48928add1ed2617476893a32cfa303459a969f2db22d047b788e92252577460191eb2bf24d8c6248c5318ce3d3c68c8cf111ee3fbc94092571ee2496492a8d112d123224a7f51f599b232248565115ac5a238cb19884d0a5a4d2444988f30cfe5ef47fe94ef26623b842c485790af64e349db88b90e1a60aec158f9aa73342b4a7f8cd92d123fbc9cc53e39ee2319c9a15559af7a224c9e387772ab20b4416a8f5327c555668818ee11f533ea423a96d0a2071ddc377884d11263bbc7a38fc109621c6c881903d1f1e556488a98652e721aa49b558f39e1231549408c6724ae53fcc79519791ee3b3c8308419082a625ca9783b9232d4e167bf99172f761c1c39395ef269a101486458d7a58e635c998566791e622ecb3391a311d6238404c81f51f4e10ec9ad819f02863ecca04906711c64e148fa8f1910a260d47218e471fe2210c9345835b06a468c4759667028623840fa809908763f7c47488f11f4e3ecc9ad819f270a229c8a0804b29be23cca1690290e0a0aeca5880b52a02525c7e386412d4d40a68d188eb270a5d2c470906711c660d4b33814303ea026421d8fdf11d20f0c9ad819f1f4e45044788fb323ea23d4a018f1910a20c7497c97f3080a229c02594df11e650b40ef940925ee40a4c4b91f9063a23a445388eb087651a4320864525864cc4a84920f1dc64d628fcd1f923e25cdc8a388f111c202647898473296252f410e9401292d451e8a3933129b63b828f8c83f106e47c2ba5c8e101320c0c07694f4a3eb599c8d188eb0876050c9c288e120ce238c426852d01324d6c0cf81f51f4e45047ef88e9306a537c1e18fb3281223c445391f52cce468c475843b02864e14470906711c6213404c935b03ea012cc1a88f3285a3ecc7ef88e9114e238c29688e129be5024c0a87030996483cba5977f1fe15d2e3d488a711c20264998974b29c6545a8fac8ed2c9a0be4c4298eb04323dfc83d95af289e4d5c3d491f123ea61aca8b883721a16056bb490f930294e168d188eb2cce238404c843b26b6067c0fa8fa7270a3c64c1a9385308623d278cc8f5063a23c420288ed2c9a0be47cb8f191efe5762bf1d525208353fc870584391de191cb3391a311d6238404c88f103ea10ec9ad88f30f1a050c7ef88e9114e597418e9843080a3ecc83388e328062194428904130224ad437f94bd21f23b8cbf18e8f1e3e4d4410e84c5320f641ca495385b06a599c470938511e1605642c953f23166052921cbf718be30347b792432bba431c7ec978d2bad60562399056a70b23bc32391a311d602640fa8fa708764d6c0cf88f302863f7c474965d285a3ecc83388e328062194426938511da593478f8f7f20f63ba48eb98152a254e1642688ef10ca191cbb4905721f26056bf1953ea9a73fbca695835acce23dc19383bf19e2312c53591a311c2419c56e8f6930ba3b444758143087660d404c935b30466114a659549203607d47ef88e9225223c47d3819f16823ecc595940d16de60548d188e120ce599c9c288e3109a210c62f8c4b14d6468c470906715ba3da4c2e8ed111d6599c0a1843b306a02649ad9823308a532caa4901b11e207d47d3819f11ee63ac5fb98af24ee300497b8fb303be3bf4a5b8fdf11d244a45a08b2b281a2dbcafb9628b02b23d466d8fef227a317c64488ed17ee62bc60092772a0e4a04c0a91411dfa4be493d93632a4a579c688925b307e496487793cf19c653fc6338c5323ce577452c8f6eb02b23b447b8fef19e2312c56e981518a6319ca7e95252bce344492d983f24b243bc9e78ce32ba261bab14cc5f234623ac04c843b26b6067c0fa8fa719124504025906711c614b447b83bf19e2050c7d994092a7e4d24b9b8f13228a642ca5893631efe54f4a5c952519b25b2c78495e72952314c6888c6724b653fcb14983ea3af23bc3c6867f0876157c2ac883721f252f48eb9811099650643a193311f3a42ea92ed1271e0217849a85903a8124e3c73e9350a70b468c470906711c6599c475809903ea23cc45c88b7109a050c7d994090a5a210c9a4954131524e1466c8cf118be29ac8d188e120ce2b747b4966711d6026421d935b2996312cc2e8ed1028660d4c1198f926c66114aa4901b24ee49f4595940d03ea3f7c5a08a591ede2dbc47491292bba300c8f58c5318ce3d3caf3928515e63224a7f960f19c6496c67c983f24b243bc68692a12762527c94f990325354e1662f8a6b2346)))) (q (q (ReplayFast.packedGroup 6 0x57442e0944131fe596462998f92d8d60c64748b4330622b747b48b351696617476893a32cfa3034ace95bb31f24d8ca9290e129fe319c62994e12bba29647b75831b0e660c491d95451be240cc81692d321a602d405b8223108a2144bf1523b94d6468c470906715ba3da4475809903ea2cac59a8b43169647d4471814511de219433f984b19b6317cb339125308a2dbcc2e8ed1274659f4b6f8c49203649cca8386470f1a6044ba890811a323034a0698733062551486e8df120663e340b08f8f15e62c147788a592ba248ec770964328a1394e47688512172409c45b88b91ca65c0c7398de2afcb23d43d48dcd11e5420e7d98fdf296a5024474942d114e500c84194251f4e23caa12c5df284939ce7398fb0afc74f9c8d656c798ce5b1cbf157cd91de191c3c69811211e238404c81971e3e0fa41f188e91c0637fcbe69761269a525c3ac8eef1f1e5f948d4836f21c960fe8d188eb028a23bc8fa966711c2419c04c81f511c660fc8fa91a311c2419c47581452cce23ac0cb88e9114e44a462f912511de29ac56e8f6911c261145b7985d1da2026459593a32cfa5b7c60694cb2db24e149398b41285a238c43290a73096336c68c8647281a23ccba886ef0f1a4204a2698732e2e3bbc57992e33116577452c8c0323d65884a828c5526c6319c93e8f4f21c23224a7f583fb0825f54c1f91a311d6238404c81f522b207648fa97d52b86419c471984111de429c0a288650c8e599ca9183fd2ae6468c47588e1013207d48ac81d923ea5f5483388e3308223bc85388650c8e599c84683fd11e65d44b5e97bd2cba1bbcc3990811cbe4cc479d90851dde149ca4b909f1f8e3e3c07680b5016e1c4c9b482232fca615471995132a5e394c81391acaae723cc47497512d7a1bbc3c6841d2ae6106c840938330e6525c81c8eef0a4e5ad407680b5016e3e3cac6952f2279548ebea88ef214e219432395ef2a4647dc7d388f2b07f23b442888f30dde22dc45c9703210944f611191ac9f4f1bbcc3951078eaa24128fad1f5117623ca8fad667234623ac47081f5013247d40a18fdf11d23ecca04935b285a23bc83388e3220e23bc53591a311c2419c56e8f69308a2dbcc2e8ed111d602640fa8b2b274659f4b6f91f526b6532c60696d9270a599c8928c5f24e6050c7ef819f11ee0efc7d38cf111c63fbc89e88ed21d64464428926b26c660fc8d188e120ce599c475809926b650b40fa81431f6650249828fa7033e3f7c47488e32c663c84479583f99b649f49408cdb11ee3fbc8928c5f11d244a45a08cf11656468c47588e1281a29ac5b78a591ede57747ec8c5518ce3d3caf38d1124b660fc92c90ef279e338c64494fea20f23d4296889311c65c6447997bd2c5a4122790d13d2921412647190f9109a3ff28fac8f723ea23d418b88ef2cce468c470906711c623ac0fa80992092599c8928c5f11ee47d447a8fef19b634646788a6b234623848338add1ed261145b7985d1da223ac04c81f516564e8cb3e96df166a30344778f211fbe5a7cb6c938524e63da4c2e8ed116564e8cb3e8c0d166a5a7cb6c912518be23bca068c892a0e4a0492b8f7124b2495468895e72a4a4d8ca8290eb14b263fa824c8e91f2a41240cb902b2aea510c979811b083a3e84883945b0282077c8c08f8d2432380c7028dff11e63eecabb92d531fa42a433f878d0792058c19d8ecf2a9e3b4c99b8f311c36463c8878f1310a2590c7479650aa0b49aca8295f89e43599c8928c5f14d6468c470906715ba3da4c228b6f30ba3b4459593a32cfa5b7c59a8c0d11de3c84a21969f2db24e14939966723462dbc53588e120ce2b747b48b2b1a3247d47908b3528865a7c5a088f515ba3da4c2e8ed116564e8cb3e8c0d2db244a48928c5f11ee3fbc66d8cf1281a29647b795dd180647acafc936324fa4a0492b8f7124b2495468895e7191254929c2d6e32c16541688c95049e43468c4758141027e44a4b33912518be23dc8fa88f51fde336c68c8cf114d623848338add1ed261145b7985d1da22cac9d1967d2dbe50340ef81d903823c847bf8c891892406c93995072502495c7b8925924aa3444af3952526c663e4add8a5928813c868928c5f11ee3fbc18b8cf115ba3da4c2e8ed1274659f459a8c0d2bde586c7d095c3080a5a7c20c8c492a06406cc7c927326c649f494092571ee2496492a8d112bce3d3c6338c532cea305c6008bf714b263fa8fad1a311c2419c475809903ea599c471852d112647d47d98fdf296a502447488e32e3250b442688ef2c5a43e47fe97bd11e547d68d188e120ce238c426966711ee23ac04c81f511de05148fa819f1f2a4564c209565222a55028fad1a311d60504a2d813f028a599c53588e120ce2b747b4984516de6174768809916564e8cb3e96df166a3034471940d18be44948fa91a311d6050447b92c128b60514470906711c62134b3388930a5a07d4a0481df03b207049a48f212346238483388e3109a23ac0a2852d28124d24aa0953f038207640ef9667224a317ca2d8ee9028223dc960813f112634645358add1ed261145b7985d1da2026459593a32cfa5b7c60688ef281a44a4ab2963314b23f04a2095bb270a312480d98f924e64d8c47986ef0cfe1e34bde8ffd1dc21624b248af31dde4eccbdb938d08e65b7491d88ed17f2300c8f5943f18a6) (q (ReplayFast.packedGroup 6 0x419c47188512cce5d9c8d188e111d602648fa982b11ee3bf4b33912518be419c4718ddb11da2144535985d15ba3da47688b6f165661849d1967d17ee517459a8cf12e9607d418b8fef25f223dc7f791a311c223ac04c91f5305644a4b33912518be419c6ed8a6b30ba2b747b48ed116de2cacc3093a32cfa2fdca2e8b3519e250340a1813f02823464bc58b412d3e300476c960b24e623cc45b88b9201222ec66d8c892a0e4a0492b8f7124b2495468895e72a4a4d8cc7a95dd14b23dba97cd2f71f663f7ca5a940903be5a7ca16819d033e4c1499b8c011db2582c93988f30eee19d445d88b71172322497c86ef0f1a52447218757269a5d84aa296c4a5f3303c60b92f91e3e3a9466d950725024014b3a926b26c65494af38d1124b63dc492c92551a3220f442191412846642c7188f13312245a2bb3c8f531be43ee3d8883911da18a444988510eee22dc45c986521f65bf4b9d96492ecd401647b8317215658bcc4b96ea9d4b23b429698652e76487297cc8f711c23bf499b8fef062e449462f8cf11dd208d48309545082a625ca81967524d64d8ca928f0925024be437788ed0cea1ddc47188512c66436ca3b98651d4a3f2297cccdb2bce344492d8f7124b2495468c914125f14026b3391a323ea23cc3778ddb11da1ddc8928c5f14d66174470906715ba3da47688b6f165661849d1967d17ee517459a88eb028204fcbc5969f18023b64b0592731682050c68c88f71fde0264c15912911c633c4a0688932d5618a452c8f6f2bba63d4b65936320124c64789900511da19d442898652e761bbc44986290eee4c6498190fb2c5a58c476b93770d8e5924bb0939b220d40166078c892a4a3c2494092571ee2496492a8d112d1253fc6338c5318aa3124802983f2d3207040739132af1723dc18b83cb2f165364811587d9a3242b26edd1a311d647d4470809929ba60ac8fa88e111e622e445b88bb13165374b3391a320ce23ac0fa80991bb634640a197f3107a210c417987d1f6560ae47b88eb11d23e540cb984d3065376e8949667224a317c47091f511ee3bf489591a311d62dbc535906715ba3da4c2e8ed116564e8cb3e986119e25d2c47181f5013250346ed88f519b2213452c94412b765524c1591a311c2419c4718ddb11ea213447588f32cce07d404c97bd20aa23d4b33962d23ea238447997bd23462dbc535906715ba3da4c2e8ed116564e8cb3e9861225250344718a59288256ecaa488930a5a3364377912518be23ac47b942d032e06740cf93c5168263ac7b78c891892577480d8c0324e63b64c439507215a314cbee8bf90eee409cb9392fd22fa3f6c3d98e6d2da160ae60796d92dc649ccc1594b522b261040a281df03b25c64b92953f214a424c64484732a0e595c93594aab05747d489591a311d623dc470906715ba50345358b6f032e06740cf98ff31d649ac6448c492e1f541cb22cc532159376e8949667224a317c47091f511ee3bf48d188eb1b4623cc5b78a6b20ce2b747b4985d1da22cac9d1967d30c22cd41e58cf12e9607d404c940d062e3fbc6448ddb296a4564b22813f03be0764c1f933714b231248888b412d3e3dbcaa495dd2036300c9398ed9310e4d8ca928f092502495c7b8925924aa3444b4494ff18ce314c91e97bd234623ac47088f32cce419c47181f50132224c426962d20aa50b4b8790db1dd603a4a04933130555c3e47b8317234623ac8fa8da32cce238483381f5013250b478f90db244a50241f298c501ce5c3ca80564599b6468c47591f511ee32247f783172cce23848928c5f1dfa368c5b78a6b20ce2b747b4985d1da24e8cb3e9861166a0f2c678974b03ea0264a0694b522b204fc0ef81d9266e44445a0969f2a9260fc624901b24e6541c94092571ee2496492a8d112bce54949b18f791806577452c8f6e9bb723dc18b88e11dfa23ac6d183cb2e96012c0fa80991e3e376c11a922501d20a8401b83e5231e4184909818f06da05849be8fb29bb723dc18b88e11dfa23ac6d183cb2e9607d404c8f1f046a48941f283e3318a418490980e706da0daca80937d1bb63ecc0b09183266e54bcb22583f880a3dfcaf7582ba20a4eea82ac8e30a5a468c47594b530820514b1993491cae45bca7793311dc24edc2bd85791d124154c1551f5a9ba47d2bf2c7531ff1395eb1690db0b12395c471852d11262134b16938cb0e758b486dc8e30a5a224c86d9048ac83238c29688930f522134b2057cb8c8e1e34be5535b8fda1f5c6778d072681420e9b18c53208354946339040a3eb47d48d188eb11c202640fa966720ce238c841814326b63ecc7ef942d281223a4a1288a711de191c47986ef10ca19fcc395083a3ea23bc32396672346238483388eb013207d44718865210623bc8fa88652346238483388e32fca22ec47957e5afca468c4758141028a23bc8fa88652cce238483388e303ea0264c1f908f11e65d4433f878d21025af4be698411ca6468c470906711c623ac04c81f52cce47d44778865028260fc09f88f30cfe5d4484096bd2f9a61048ac81453096336c6448c5f224a29ac56e8f69308a2dbcc2e8ed116564e8cb3e96df1efe312480d92732a0e191c3c69811211e3464a06983111de1e34323912518be29ac7b4985d1da22cac9d1967d181a2384a0688a72f7a51349a68f3b26625c5c293921d14b2) (ReplayFast.packedGroup 6 0x3444af3952526c662fcc575365981e58ac80d92732a0e4d94aa29805216e4a0492b8f7124b2495468895e72a4a4d8cc5f98b2a6cb47d447091a311d6368c6449667224a317cc8e8c49203649cca838d1922562dbc535906715ba3da4c2e8ed1013207d459593a32cfa23cc3778ddb00964d948d188e120ce238c475809903ea065cc2091f51b463224895966711e61bbc595912518be376c56e8a6b16de5c0c7e4974d0c825954a57909b08ea4d142c18f9f1ccd4d96b828bf926c963ce32386ef11c2012c8d188eb03ea026479d9085292e3f1cad1828704fe63ca93fd5a719de4be466d88f523ea23848d188eb1b4604fc64481431a3223cc45d912b16de29ac8338add1ed26174768809903ea2cac9d1967d166a6114b33912518be376c02588e32252229c93f885127ce211c415882d17f25174a4588a7117222dc37788e10f1a191c79d90852f9658948fb9313292e585c3aa87512212171482e8ef2a917303cae496e324e6541ca4591f511c2468c4758da31912599c8928c5f225629ac8338add1ed261145b7985d1da202640fa8b2b274659f45fc945d181e5724b7192732a0e2cd447986ef2e96077c0ec965529ea5404ba683050eb242dcae3548ba886487cb4f819f1e3e595c7e19163043649ac88793632a4a4384a7f8c6718a6312417c8f7f2916478c13e947ea4ff376c45395a719de4be466d88f523ea23848d188eb027e32240a18d19028a23cc4c588b9116e22ec8958b6f14d6419c56e8f6930ba3b4404c81f516564e8cb3e8b352cce1bbcc22912518be012ca06927f1bb6229c8d188e120ce238ca0191292b4e33bc97c8cdb11ea47d44758da3027e32240a18d19028a23cc45c88b711762dbc5358add1ed26174768809903ea2cac9d1967d166a599c3779845224a317c025940d2cba191c79d90852f965afca4b8fc725a6039cad1948d050e0a2c13f98f32886487c5a0969f1e3e552410d91e31efe312480d92732a0e4a0492b8f7124b2495468895e72a4a4d8c7bc8c0322ba577293fcc0f2c5659a4a21969f2db25b8c93995072e0a54949b18a6b15ba3da4c2e8ed1274659f459a969f2db244ac9358a5931fd5c1668c88e12bce4a1492b8f7124b249546888d051a0e0e241c58f8f292e4d6c3ed8844acd329ac8d188e120ce2b747b4984516de617476888eb013207d459593a32cfa58ac6078ddb114e44a48fa8da3191244ac59a966711e61bbc8928c5f2e9650240ef81d92caa53d4a80974d060a1d64b8190b717f25724b7192732a0e571e94092571ee2496492a8d112bce54949b196d724d63124b2b82f91efe5a84b4f8dd12d6559567b4985d1da24e8cb3e940d01ce03a4b2a8a59288256ecb6c96e324e6541cae3928124ae3dc492c92551a22579ca9293632dae3124c8ed2272ad55d3647081f529ea5404916974cab8f3da4c2e8ed1274659f459a969f2db2503407380e92caa296494098ff24ae49acae358f3a81202dc05a970322f1569e97c88f5234623ac09f91f52e96238404c83cb1dfa0c5cad392f919b647d447091a311d604fc64481431a3223cc4c588b9116e22ec8958b6f14d6419c56e8f6930ba3b4404c8b2b274659f459a98452cce449462f8ddb11c644a445398f31bb6229c8d188e120ce238ca0192f911ea0c5c8fa8efd079623ac0a2814311e622e445b8da32cce1bbcba5804b03ea02643c6965d0c8e3cec84297cb323a525c7e387550ea21d6407380eb2b463b3c143828b04fe59a476f8eef022a5c1493f952f20ba5744428910f04363c7c8ac91652329574647196bf268a11bc82658f3981e58acc79885117f25724b7192732a0e574466d91f511c2468c4758da3027e3224b33912518be44ac535906715ba3da4c228b6f30ba3b4459593a32cfa58ac6078bf92b925b8c939950711ea050c68c940d038260fc62496d726c6549487094ff18ce314cb2b95bb14b25102ae8d443243e5a7c0cf965731d649ac6249082b1e729ac8d188e120ce2b747b4984516de617476888eb01322cac9d1967d2c56303c66d91f5027e32240a18d1922562cd4b3388f30dde449462f8ddb281a5d9cc7996672346238483388e3227e29ac56e8f69308a2dbcc2e8ed111d62cac9d1967d2c56303c47a91f519b6368c09f8c89028634640a2912b166a449462f9409038260fc624901b24e6541cb818bf92b925b5c9b1952521c253fc6338c532cae5744c6858f3a886487cb4f819f2db263acb718c4924e662cca8393632a4a4384a7f8c6718a62964c7f55a791d23e540cb944325e662140ef8235266e569abb3c14502865d9c7e487ed108945960c3937ca5f347d447091a311d6368c09f8c89028634640a288f3131622e445b88bb22562dbc535906715ba3da4c2e8ed101322cac9d1967d2cce1bbcc22912518be376c471940d0a5a224c426984b20da1ea4b498af310be303cb1590d530565d9c67792f90dde5d9c6778c0f0f5241b4449852d225629ac7b4985d1da22cac9d1967d224a317c4709129114e3f2452c94690fb651048b293812b7648b45fc8c012cae5b6472497172c1649acb6e927326c65a1ca9298f2a5f323a499496d92dc649ccc9392272ad6428c3ec87db1f91649e62495fd2dae595cc9357678fe21fd47e4582b91c644242fe8fb922dd376ea6e8ddb11da468c8fa88f30cea238447580993056))) (q (ReplayFast.packedGroup 6 0x526c579924f2cc25774a708c5318ce53f4b8c8f4f1e124a0492b8f7124b249546889689191253fab5cc8bb234623ac0fa8ddb11e205047bf8317080a089c17c98bb013257bc803961b038210649e497631f7e0ea413396b8a5872fe49618add1eda2cac93088eb11ee101473c985b2c1a2dbcb3e92672dbe406c18b93ff1fde13340a2814311de56cc67888e3181a317c296884d117657bc803961b285a070420c95371f924f242fe85ff2ec63daca6598b3180249dc60b8ee9099a346462f88b9191247b463a95cf26c651a4a928de71e124a0492b8f7124b24954688968929fe319c629967518465394855825b1fd54b0e45d831711e210149ff82f9238e62ec26680992bde401cb0d81c108324f241138405062e0be4bb18fbf20fe0ea4a3892ab04c24b0cbb294691dbe573c7778df71bea0ba48c1946ea3db0bb4bb68edf217e3bbc3d9909320a6501ca1d571991c62144477879718ea5e34722939510d2613aa4dcb05160e0634a4d4fc991c64d24904912725f3414c99891f58c7a573a6edc8eb027e0674a5a5667a9ba599c6ed91a311d647d4470906703ea026447992f91f92468c470906711c6599c6ed91f511e61bbc97c88ed0eee19d4b8c8cdb14d62b747b4984516de617476888eb013207d459593a32cfa2fdca2e955d10a22cd48928c5f0286051409f81411a3222ec45b88b923da23848d197f32886468c47588e125f22fdc5b78a6b20ce2b747b4985d1da22cac9d1967d2cce376c8fa88f3028a238c47688510cea22dc45c940d114e238ca0188ed0cea1ddc42886ef2cba4214be5959f1f16149c2398fe33055503660795c9114e44a445d86ef0eee5c6459a912518be50345a0969f18025c148948b2b15ba63d4aee8a591edd5c1664493632a4a336c8928c5f14d62b747b488e1234661145b7985d1da24e8cb3e945d2b922cd4b4f8c012c1649cca838c17168223ac0a18d19028a238caae86ef009607d404c940d21c25c14a7f8cef18ce5d9c3aa97030bfa4bd452c96752bbd47b64748b43032e510c97991ed323a2d2cc2081df18924c2cb81901b2b8249cc31194af2b763004c57936324fa4c7c8d188e120ce238c428966711e6376c45c88b711d602640fa819730825c0ca21955d0eee42e4377878d3246557c91587b91f1a3e14a2990271cda3a3a98fcc0f182e4c7caa2980519125494b4596751e0e540c08981b523114c7e0a2814311c2012c0fa80992ece33bcb828c892a493f267d98fdf296a5024474942d11c6509445388ed0cea1ddc42890b90dde22dc45c8fc921f212c498f84cb0eda3924ac08fb12aa2432c80f973b0e224eea7e4c8b9116e229c476867511c6214437791a311d6238404c930b2e063f24ba6864101de464abf9cddb114e468c8fa88f311c2419c47192f911da21444758675028a22e445b966721721bbc04c940926165c0c7e4974d0c8203bc8c993051d1e11ccb24571991da224c3d4862926064c64c1c568b91ea6474b4590e0a5f3468c47591f51b46599c47986ef11c202640fa8ddb20ce238c45b88b925f24bdc7d98fdf296a50240ef88e9285a06740cf8f1f114e3f0c774971911ea458c10d97f310a24f9c423910f2b0a53d4ba68305221250f48d293c4afe747d497c91a311c2419cb338ddb11d602640fa8fb328123f7c47494b5285a368c78f8ee92e3223d4bf98d19033e458c66d8c89033a3f0c471942516de29ac56e8f6930ba3b4459593a32cfa611459a969f2a92229c0ef92f711e622e445b88bb22561bbcba5940d2cd2229ca0488e32f7a5974c3990f931e623d2b34cc0f2db25b8cb348f6930ba3b449d1967d166a5a7cb6c88f504363ba447488a722522d0445d912b0dde449462f90f915e64c7c2658a590eda63fc72495512e2e49ac9ab962126c63dfc62a952518923deab34d66919de3bf499b92252ada0f8c91691a12c7a56027bdcc671ef55c66471971921f2590297cd1a323ea23cc45d912b11d6368c5b78a6b11c2419c56e8f6930ba3b4459593a32cfa2cd4c229667224a317c6ed88e3028604fc68c8c8925f223d466d95a719de49fc4748b4323da2d2cc8e8c4926ca21444168bf928ba406c93995072fbe599c8928c5f14d6468c470906715ba3da4c228b6f30ba3b44475809916564e8cb3e8bf928ba406c93995072886077c0cb92f319de47d447986ef1bb65d2ca068f392a8a601485b928124ae3dc492c92551a22579ca929363317e62ba79cc64703be065c470804b03ea026479d8f39292e3f1c85780b7016a568cc38828722f15f7e60795c92dae4d8ca9290e12bce53fc9428c6724ae314c7b8965724b256ec92a8b5716b25f7c688536591c2468c47591f51b4623cc45d813f25f223d493f88e9323a3124a2181df20ce02640cb8a6b15ba3da45958b4325e6569c6778cdb1912050c68c8145131622e445b8b6f30ba3b449d1967d2cce61148928c5f2e9650349b291a311c2419c47188eb013207d493f88e9032e61045358add1ed22cac5a194432b4e33bc97c8cdb11ea47d46d1813f1912050c68c814511e6262c45c88b711762dbcc2e8ed1274659f4b339845224a317c6ed940d10ca211496987b92d6e3124c7995450faa3e34683965510ca191c3c6898b117222dc37790272e065704c70868f25a23e2ab2acbf928ba406c93995072502495c7b8925924aa) (q (ReplayFast.packedGroup 6 0x22ec83388e30a5a33646258add1eda2cac930985b2c1a2dbcb3e92672dbe406ca168fb303be502447788f7181a317cb3391b1206e5e4c5fc95c9239242349c78e7d20ee5b5c93b9507215a314cb3a8c1718023daca6551c99dc6468c83388e30ab252f4b3384cd11e20be4475809927fe4854c0e9287082a106487c940722a64724a8d82ed1f1e061ca3851b1a34623acbdb8c892c9a346401980470132379c8d881f5296a23cc7ef88e92ec623d445d906711c621342968cd918962b747b68b2b24c2616cb068b6f2cfa499cb6f901b2cce1334a168fb328124bdc47882f911ee5e749a494ad211a3e0c85d8fc12662546c77898daa95b238c296942d11d6077ca0488f105f2312c47b8add181a23bc62f93ff242a105420c95031cf209745fc95c92dae49dca8390ad18a659d460b8c011ed6532abbbd77720614fa65fc8add11c630344778c5f16de3dac92794cb3166300493b94cda99a5c3a993c8bb11c62134296942d15ba4d248d68fc118be3daca6598b324ee541caa18db5ac9e475ebc69486a35b54dc78090932662606cc0785b5206139e6a498e7924015edebb18cd911ea599c8d188eb03ea02646f38fdf11d21334a5a88f3033e50b47d9940911e22cac6ed88f720ce2b744718b6f1efe3c7c9608ee904323daca6597b70abe156487c9407297a634ca1391532efa42349c791ad1a324794a3491d6a35b23c410c82f923862b74579924f18be312c7b6926130b65834b3e92672dbe406c60698b324ee23a445d9129168246b4471884d0a5a23a426688f105f223bc3cb8db501ce0bc48da8ff91e264c9c7704db598be312c56e8f6d24c2616cb06967d24ce5b7c80d8c0d316649dc47488bb11c621342969129168233c4ac48f652cc25ae4aee91452f7e300cbbf8db4a35b2c14b3095dd29c2314c63394fd24fa322485657b7a34623ac83381f5296a23cc4778ddb11e23dfca1680991f663f7c4748f1f033e4b04471884d0a5a599c266940905f25e748b693492b6e42347c190bb1f824cc4a888ef1019e636ec6d8f8eaec7468c47581f51bce52d4b33906711ee02644788fb328123f7c474942d11e65d8c6ed8b6f15ba3db4595926130b659f4625960d24ce5b7c80d819f062e56d468c907f1dc6011c019957d07ca0fb495a8c8919b63fbc0ef8cf1181a317c7b594cb316649dca83928124ae3dc492c92551a22579ca92936318e60b0402388f703ea23bc3cb97b7206d55f64788227080a0c5c26682f911c623bc8e398a327fe4b0c7e0981d2a6e3b742908fc910a24f9cabe91ad2cf640da83fccdb11e2089c20288f71fde0c5c26688eb285a502417c8c4b15ba238c60688ef18be3dfc78f98bb238e628c9ff92c31f8241fc8938eeb1ed64514a6592733166317c8299145250e1c04b5c507f9f7e41fc9f4947d2b6d56d61df8f972b695d8e478840511ee0c5c8d188eb03ea379ca5a88f3285a02647ef88e91f66077ca0488ef2b66376c83388e32cce1e5c2968e271dc6593402380332ec6156481b94bd25860f94a56953729a243e484987c525655d8e8d1906711c6213429688f7062e23ac479942d03ea02647d9940911e20be4b3388ef0f2e5e749a4941d256a0f94bb188f7234623ac04c94690c7a4184998837106de3c047c78fc123695d8e45b88b92ff640f444e9037274e416c3ae875b1dc152b6478822705f23f048e697b7808e0be447b80992a36372407380cd01a203b4767936d20c251a4705903d1dbe0bbc0c396e6af27238c2ac94bd109a14b447787972666643cbbf96a9280e5e4c34c883322e25edcc1452c391e2101426698a327fe3f04c0e92c29c4f238c426852d11e21014266942d1efe3c7cc518ee92b6e3f04961d53721f1379e47888f7234623ac0a088f31bce468c47588f10282051417c809911ee419c4719667258623d44268e2706564b0478f806d295a0334bcf4e279c4e468c475814311e64b0c47a88bb20ce238c426852d19b207d46ed88f102823dfc68c814505f223bc04c95b318962b747b68b2b24c223dcb338797181a317c5b797db2886487c953976330b643b47b5967d308a532cb6f98b3203649dcb5c8c732f1a5c642ff93489c4f2fe4be491a311d6050c47992c311ea22ec83388e3109a14b466c81f51bb623c40a08f7f1a32051417c8c4b15ba3db404c8b2b24c223dc6068c5f16de604cc2d967d2dbe572480d8e2718962fe4be48b6f15ba3db45959261117623ac47888f73026616cb3e96df20360be404c8cf1181a317c0e092a72ec63dac87694cb3166300493b96b9267a36d4579924e9c4f4564c20915b308e485c0ef81d9269245b4713950f0832540c7e096d72a2249dc07380e921da5e34b5c4de791d23e5445d9018a3db238c426852d11e245b4adb8f811f0556de47882192b6e524c9ff8e799f823f22b5cccf126c649f494092571ee2496492a8d112bce3224a9252c3acce468c47588f303ea376c47881411efe0be404c8c4b11ee419cc5a98bb238e628ca2d8fc1258623cc47b96b92346419c471885118962b747b688eb013207d459592611bb623c40a08f7f11ee101473c985b2c1a2dbcb3e92672dbe406c5a098a31f820c5c9ff82f9238e62ec7f79667099a44a40a188f31a32051447795b319e2303462f852d117657bc803942d03823dacbb193c9299662cc93b8fc90bfe) (ReplayFast.packedGroup 6 0x5c6c96294452b1256e4bc696b12cb24b4c25d96d724e63004c09929328c63934a9990c8a71b238c3cb8e391c76120c2af938d2e39510eb3388ef0f2e468c475809903ea419ca21864710ca489c92388e911e619fcba886ef302213dc2799647203a5f943a18faf1dc2228ca6e93b6a44f599ca2196092346419c47188eb013223bc47888f32c1a23a40cb92272b5622ec33f88ef10ca537472b53b791c6149c3a891a311d6065caba9841276e1c34385909f1d2a17b49a3916e9caf23ac0cb902b2f3661d40a082bb2d6623d2b06d88f280652f2a21d4dd288556ce38784052a161d22a37c2e928dd509e38194269cf3238c296884d1cf1510e47b91a311d607d404c9667288656cc89291a320ce2b747b688eb013207d459592612c1a376c67888f7181a23bc62f966716de395c97b8fb31fbe52d4a0481df30b650b40cf88f32cfa5ef493396df30e623d466d83171fde56d468c958b2a8a4f5c83199191b4e00cc7b594cb2db24e14939955918920be411382cb0586546caa180e701a203b47678fbf26da4684a97947d313e38d29ebd66711de468c83388eb013207d4ad98e571f665024a5a942d11e6562c450954511ee376c0cf97bd30e623d418b95b51a323fbc66d8add1eda2cac9308fdf30b658345b7967d24ce5b7c8928cf1181a317c80393d6a88723a47ca81972056510c979811b083a516cb84945903be460419580cd01aa035c9b688f3308a55e4701921920c23eec7178dfd0772058c9be82f51c2e3b7c01b918eb08b22ec7d0518f8566463ac8cd12518be3dfc9ebcc49203649ccaac558ba5f61334471981d21f2562a72bd667099a56cc89291a320ce2b747b688eb013207d459592611bb633c447b88e311de1e5c62f8b6f028605140a08d1911e61bbc33f96772f7a395c47a8cdb062e3fbc9eb9841323216242c6983f189232247b5984527462cd4b3e96df203649cca83928124ae3dc492c92551a22579ca92936331f25a7c08d841d0b8616fc2de9867274a607494394692ab65be4a0396a90eaa42a4c7b8ee10a0e1de445c96651d863a72c8cc8ef2f7a449456e8f6d165649844718797181a317c5b794252b16551445097bb1f1a31249e38c8920ee3b842408f6b308a4e8c59a926f2cfa406c93995072502495c7b8925924aa3444af3952526c663e4b6b969f2b9264645fc558b91c65094b3b867f0dde1334c0e92872b161d543a896f91c7214849fd93c511724d1ab7cd4072df14f5e8928f6d16564984b068c0d18be2dbc475942d032e616cb3e92672dbe4f5c624901b24e655668928c5f1912541c9408f6b299662cc9b195252bce344492a92331ee222ec92c53d791de5ef433f86ef0f2e3dfc20293ff250e1d543a8870f0e361c649dd93b7116e22e42ee93312f6213cc9eb89049caf56cc47788f32f7a19fc37791a311d60514b3384cd013207d447b906711c61e5c296884d2c5a395c8d1906715ba56cc475809903ea238c7b5984516de2cac7b69261274659f4b6f88ef11e65ef40a18d19028205148928ddb181a317cb33942d033e070478f94cb30e65b642ff938524e6556495791a316de599c475906715ba07d46ed95b3028605140a088ef11e63daca65912518be61145958f6d24c24e8cb3e96df181a5b649c2927311ee3fbc8928c5f16562b747b6926111c63dac9d1967d181a0264a16819f03823c7c0cb8b4111de5ef4c3985ff2ab23124c59936311264f1c45d8d19225233c4953910501ce5624bb152af99b2449462f8b2b15ba3db493088e31ed64e8cb3e8c4931664d8c93e8893278e22ec3778cf1255e2b747b692611ed64e8cb3e98b326c649f488280e71eca4a0492b8c892be94abe9578f4717f241dc6008c172cea314c64490ac9caf4564c2081df03b25594b198e5730e64d247e094ef287e5924770979f09063bbc9d380e701de03a407685071f1e16ecc33928728d2564418b9196aec72b747b692611ed64e8cb3e98b326c62bcc92796612bba53846298c671e9e3c2494092571ee2496492a8d112d123224a7f52a791ee3fbc6248893285a4f1c45d86ef224a33c46068c5f255e3d1c5fc90771802305cb3a8c5318ce3d3c784928124ae3dc492c92551a225a2464494feaab32cac7b692611ed64e8cb3e8c0d2db223dc9608893278e22ec477867f1a324494678879718be0be47bf9559254e2fe4adc8f651802305cb3a95f926c6379c66c927d2502495c7b8925924aa3444af38c892a49379eb1688930cfe1bbc20293ff250e1d44387871b27765aa445c93670f6642faad9d1a320ce2b747b688eb013207d459592612c1a376c67888f7181a23bcb338b6f11e2312cad982f91bce3ecc7ef94b528122d04c2d942d11e659f493396df20365d8c47a8cd911765edc7718da72c9a011c0198d19191246c48d188eb2f6e3224b268d190066011c6d38ee303ea379ca5a88f301323f7c474976311ea22ec66c8c4b20ce2b747b68b2b24c2616cb068b6f2cfa499cb6f901b285a2d047d9940911e20be447795b31bb633c447b9667181a4ad49938af3206e5e4c9f451b1a3624b4c57990372eee5e4c9f457779a32238c4268b6f15ba3db44758099165649847ef985b2cfa52d4a1688e91f66502499395bf297a551cbbb51b1a34623acbdb8c892c9a34640238ee303ea379ca5a88f301323f7c474976311ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ccb3c91ed283a3ecc4218d19288629a456e8af321aa07dc97b8c5f16de61747b4819730c644a4768982f30465b7c60694cb2db24e1462598b324ee2cac5a0819f033a50b445d8c892a0e3bd4856979318a55116b6991b6acb30c5c9615679a34623acb3388ef11e647b4a0e8fb328c607dca9892f718be2dbca218a6930ba2b747b4819730c63b44c1798232dbe3034a6596d9270a312cc5992771656067c0ce942d109a14b464484cd0cfe23c43cb96ff2cf23364a838ef522da596495a9444acb323bc47991ed283a599c3cb852d099a54c442694432dfe59e466c91a311d63ecc97b819f033a50b445d88f7189623c48b6916f2cb24734c8292b7077e3e5c1ca908107420e64b8e914d28523e0407f8f83312e485277ac8f31176322467888f7117244a462588f1288629a462f91a316de17f42ff93ef18a6319c85694fd1a3254941df83271f2e0e54af383a1250a583c77a925b1ee249648778d0d19f2338ca7f8c73210e31d29f7ca5916823034a7098ff2bba53ac908958931d25982b3cd1a311d6599c7d9946303ee54c40cf819d032e50b445d884d11ee133433f88f105f21e5c18b93c92b6a47d495a83e51efe00cca2285fd0bfe3e048db9427299e424c83090bf2b7e22e4a3495470e961d0c8cd889d1e162414b3c91aaa88b3e048d651f591e210140cb942d238e401ca858f931d164cc482991f4a83b317c47791a316de510c534985d15ba3da4475819730c644a4768982f30465b7c60694cb2db24e1462598b324ee2cac5a0942d11e622ec64496672812507466c9507288a2bcc86a979318a642b44218d18a88b317c47791a316de510c534985d15ba3da4475819730c644a4768982f30465b7c60694cb2db24e1462598b324ee3224a0e8cd92a0e50248f68b2b1682067c0ce88f3117621342968cf111e25e749a491cd288a3dfcc828f9727de2964b27978d25024d8ca9295e71a22496c7b8925921de343467c8ce329fe319c62994e131fe5774a7592112b125984579924ea88b468c475979d283a3364a04942d109a14b4b3384cd11de23cc33f88f105f2312ca219905288a1384381953522a620f441a97831d6653baa22d1a32cce510c62588f32812507466c88eb2f3a14b442691ed288a641447b83bf033e06747cb839507324d2462f88ef16de29a4c2e8add1ed2065cc318ed1305e608cb6f8c0d29965b649c298b324ee3224a8381df25ee2caca1688bb19e2133447882f92126600478f93ef2c9e5e3494093632a4a579c688925b1ee249648778d0d19f2338ca7f8c6718a62964c7f8a7f1d52484405998972f06486ca77908d2f415e4e2af8c0d11de5384aee9661160a5e4cc6051cd91ee0c9cc825291a9d6484494858019dd26004adb5905909a14b49a48c5f11de2dbc534985d15ba3da4475819730c644a4768982f30465b7c60694cb2db24e14c5992771912541c5958b41117633c468c90ad18a65384aee92f19a32317c45b88b915e662a486a93632cc25494a4f9340a88b3364a048c5f11de468c5b7944314d2617456e8f6911d6065cc318ed1305e608cb6f8c0d29965b649c28c4b316649dc0cf819d285a23dcb3384cd11e619fc4788ee309063c7ca2282192b6e346484683bf04a654a41ca946925e150768d188eb037e50248f6819d285a23dcb3384cd11de23cc33f88f105f2510c3cb8405044e0c5c7138ee3006650742ac92c3297a0f94c8284e12a6a454c8da8833239a37946e18ecf20c251a4705874b30223b7c3b093d4b20b1564a5e867f212643e4af2981b0c861f14a8790bb1f826414b699510a83b23dc8d188eb033a47b40cf83172b6a3464b3388ef281223cc71380331dc623c411384051fde317c5b7944314d2617456e8f69032e618c8948ed1305e608cb6f8c0d29965b649c28c4b316649dc5958b41285a22ec426852d191233c433f82f92f3a4d24a0e92b5235a22dc45c8fc1315246d48e68a5926c63794a928f092502495c7b8925924aa3444b4494ff18ce314ca7098ff2bba4844ac4966115e6493a8f6cc5f11de468c5b7944314d2617456e8f6911d6065cc318ed1305e608cb6f8c0d29965b649c28c4b316649dc595819f033a50b447988bb191223dcb3384cd11e2050c0a281cb02820704a2d8d191efe4b0477491ed0bfa17fc52c90ed0382072ca1688bb11ee133433f88f105f21e5c20298bb238e628c803961b2792542c7e08419284e5e0427184831eae453c8a88f130c1246dc96e85171dee4d9c9c98904af03424c76e8dcd217e40c49ce88b92a8e5db478592872b9e1dbca34863d0d5e5e048cf8e8321163b3a876ccd92a0e42b462998ff150229fca75851301f643b4b5c539391164eea7e4c8eb033a50b4a1384cd11de607487c88f5281241fc7e48ee327255816a87884d0a5a54fcb7f96050d2e4a347a154638f2e138c241971cad735e34b5c5659833e50b478f92c123d9600684695b99cfa5c6a948d5892cc15116a049349033e50b445d88f7099a23bc62f8f1f258256dc846938f1cfa4514a2296b8a5e34bc48ea528d88f64a3494895b91c7e1c0cc0055b9a1264b147578e7f1d4254ca71bcc0d165629a4c2e926115ba3da49d1967d17f2572466c884d0a5a4d2445d8c4b30c25b7c80d8b3519e223dc26688f111de1e5c62f8e371c76138c241914f15e639ec07a80fb21aa) (q (ReplayFast.packedGroup 6 0x56fc57988b7304a532cc5992772a0e42b462994e12bba59849b38a5924922a046ec97b127263a6a9b3d66714d23c049b38dd914b24922a66d1a311d6076ca2481351176599c266879721ea455c89a809f013a43dca3192c11cb65eecb9a954b299a1c0c38293312126611cbd050c39dc24fcc86154d18abe1564a5e852d11de22e4266867f0f2e54c48dc8fc1284e5344780912721f2424c445888f0bc2177432192db21823b844308481266a3cd48ef515199e223dc62f91511cb6420481b817f1b6940c65348dd914b24922783d1a311d6599c47788f327924e44a31944311e20be40ed8039026a54c48dc8fc1284e424c0378c4b289229a4c2e8b2b24c2616c8948b411eea2dbcb3e92672dbe406c0cf819d275e22ec4268c8919e223dc6068c5f1fde0c5cbd283af2b6a3c1c68c95bf15e6551cc1294cb316649dc8fa83e5058231cc9b195251e124a0492b8f7124b24954688968929fe319c6299675182e30045fc990f20623c2c70693b930bd47d618b88f1080a13343cb93ff23ea552c7238e5b2da650a29e4c8f3117623dcb3384cd11e2510c4778797234623ac9e4941d226a027c493809d20324b04bdd98211896468c5b7944314d2617456e8f6911d6507404f88f3117623dc478809d2032618c768985b2cfa5b7c80d9667099a23bc9e492c12f76607457990d5191244a46068c5f2c92518c52c8ddb296a60fc0a18b2b19b2346459a969f31664a4493b970eb04360842af8f110ab2455ca5e9792b04323c49e488f7234623aca0e809f013a4b04bdd88f31176406489a9667099a510c477879730424ad47bf94bf21ee376ac10d1a32cce23bc3cb944311e2133447b88f311764f24a0e913511d6027c04e901925825eeca668927109a14b4c2398212346599c4778797288623c426688f711e622ec9e4941d226a23ac04f809d20324b04bdd94cd19b2322462f8c4b16de29a4c2e8add1ed2618c768985b2cfa5b7c80d8c0d16562cd4b4f98b324ee541c57990d52252050c68c90ad30fa314ac10d15721ee518caa596ff297e4cc43819820b0fb296494854cd880a60fcaf78ddb256a5e4e87b94bea83b4f24a218a6930ba2b747b48ed111e622ec426852d191223dcb3384cd189623c44778797181a317c8d18b6f11d6487ca048b2b2746618459a967d2dbe406ca0e855f1e2255d42ac8af3296a3f2c5a0969f21aa62cc93b96452f26162cb24990f303a2fe4bdd8c01062e0c9ca6657938ab2157ca5e88bb191223dc266912911de1e5c62f979330f95076625944314d2617456e8f691da2468c5b793c9165661849d1967d2dbe406c59a88f31176322447b9667099a23bc4788c0d18be23aca0e858b0b12581415d82bd2f36516c5a0969f296a62cca3192772c92643cc0e8bf92f7630045798317064e4354a665605a83a4f248d1921f281214b4426916d11d623cc45d88f72cce1334477867f11e20be4a21879716de611caf7950f080a3f048da960509c6120c9c692d71c6e52d40a18d18ac0b5024b2496050b766072b22d3f7264a45c2a66ccd91a325332a0ed3c92346487ca04884d0a5a4d244758c4b288629a4c2e8add1ed23b445b78b2b30c24e8cb3e96df20362cd447988bb191223dcb3384cd225223bc4788797181a317ca0e92b505760af4bcd945b2d3e52d4c59927727de61f66298c6729fa549478497352f760c5c1938cd930f95cd6b9a954aa83b22ec26688ef0cfe1e5cc2395ef21761014998863d2f424b4c3d997bb1d4e5014a5e848323a94f26a218a6930ba2b747b48ed111e622ec644912911de312c6068c5f23462dbc4758197305e608ca65986316565b7cb6c9385316649dc57990d527923364a83941d14b2210c9488d192c89507662f88ef23462dbca218a6930ba2b747b488eb032e618c8948ed1305e608cb6f8c0d29965b649c28c4b316649dc64493c919b2541c47888f31176507457990d511ee067483e832b04320aec0e181c9226a2cac8f6942d109a14b4b3384cd0cfe1e5cadb85fd0bfe296491188f70656086415d88ef16de29a4c2e8add1ed223ac0cb98631da260bcc1196df181a532cb6c938516562d04a1688bb1172133433f82f90f2e120ca1d92d71eae453c9f48f132fea34648f2933928d2475481c961925de39ec9c95223a522314c8568d19077e4794a348ec10e0652f48499031273a3c2c73492231e4939a626688ef0f2e171cb8687452102453c8ea8e691d0251d2760c8ef1172133433f879720d65fec3a5883d106a3adc44e8f9d1f0e24147609174a5232d04a7098ff25225772adbc8f104320aec426852d05f251b49a495b7211a3e0c85e8fc12662470c31e97a10ec21eccae7903d0b624fc4a5e53c991ee468c475819d283a41f419588f104320aec47988bb15e6070c04f8c5f11de2dbca218a6930ba2b747b4819730c644a4768982f30465b7c60694cb2db24e1462598b324ee2cac5a091ed033e3224678966711720be47f784052792389cc5d91c7200e56d4be785fd0bfe526c68c8a7f14b263fc6298c6729fa5494784928124ae3dc492c92551a225a24a7f975f18ea4a6c3b2963aa83b47b48d188eb033a50b447b9667099a23bc479867f11e20be4a218797283a3ecca9894632cf2156477a8cd92cb23dfc01991b91f82509c84995e530361f14a2293ba9deb468c475966711de) (ReplayFast.packedGroup 6 0x133447788f30cfe23c4a218797234623ac9e488e3026a076cc2b8c4b23462dbca218a6930ba4f2447188eb03b6512456f8f6930c63b44c2d967d2dbe406c5a088f12b5a00e409a93af191223dc89488f305f2303462f954d033a067cc598b2b24ee63b468c97b1013e3dfc57990d52cc25774a708c5318ce53f4a928f092f4a238c47b88f1117642b466c92df200e1064c3d57a591ea5e14bd298bb27595ec69e488e30072468c47581db026a23dc47882f9237201bcbd888f311de510c8d188eb2792238c0ed88f7033a067cc768d1918be312c5b78a6930ba512456f8f6930c63b44c2d967d2dbe406c606954d316649dc5958b41275e322489488bb3202599c8d188eb11c604d40ed9531272250b401c88f711e20be418b93cb22864b7c8fa834502ca0f948cd590195e6336486a9507320242b2bd8c8f52f0a5e949d65857a1ea455c89a809f013a533487b9463258223d472d97bb1176607480a96491f265cd499887030e0a52f4c2b863d280a424cc2387451f0e3abc3ad88492f614f2647b88f311e2510c47791a311d64f2447a8f07026a56c447a831711e20ebc880814f044e10148d391a311d648a4ad68039026a0be491981c9013e3dfcbe19607200d48ce8d188eb03b64e440fb94cf236d56c6a6690f49e0f23dc9e488f5062e599c26688f311e2510c477879723463c1cbdd981d299a56c4919855f2aea15647e59649297a501ca5f55b1acce133447788f311e223dc9e488f5062e3c1cbdd981d05f2510c3cb91a311d6487ca0481d9246656c4a5a8fcb03ee518cb248e8b28de4ad4b9a94bf27ee4c94c8f9406a8df23c447a83172f761014af798bb238e1c04a379286ac0f581ca6154cdacce133418b97bb303a1e5c8d188eb226a027ca668ee71bb643dca318e5b2c9252f4b9a54cd862e10147bf976ea467468c47588f711e623c409f8141117660fa783d44314d2617456e8f691da223dc9e488f5062e3fbc66d8c8919e244a447788f31896303462f91a316de23ac0cb819d033e60bcc1194cb30c62cacb6f96d9270a62cc93b950725023c1c0e595b515e6346486a8a592522314c63394fd2a4a579c688925524663dc445d92589e0f33c447b93c911ea3fbc66d8c8918be23bc8d18b6f288629a4c2e8add1ed223ac0cb98631da260bcc1196df181a532cb6c9385189662cc93b950725022cac0cf819d062e23c420282f92cce3c1cada8d19299a0fb492b8f7124b2495468895e72a4a4d8c9318c7318ea319c16087611e1a314cb398a5931fd53369e48f07299a23dc47a91a311d606740cf83172b6a34644778b6f288629a4c2e8add1ed2065cc318ed1305e608cb6f8c0d29965b649c288f32cce3b8ca31907f1f65533647b88f5234623ac0ce819f062e56d468c92f719e23fbc66d8c8918be23bc5b7944314d2617456e8f69032e618c768982f30465b7c60694cb2db24e1462598b324ee541c940942d11e21014b3384cd11e60be43cb950b3176471ca6688f531463f0447882f9238e1014475950b033a50b447b8317044e50240df907f01723f24abe8dbd211153367d9953103ee3a2ca3787490e025332783ccf111ee4f2447a8fef19b6322462f88ef23462dbca218a6930ba2b747b488eb032e618c768982f30465b7c60694cb2db24e1462598b324ee541c940819d11e2599c0a181411a323dfcbe194cd91e20be447a91c716562b7447b8fef19b633c46258c0d18be495c7b8925924aa3444af3952526c6498c63a8c670ec20bb4629967314b263fa9e4c8f72cce133447988f111de468c47593c9026a076ca66942d21ea455c04f809d28c64b04b2497bb303953369e48039234623ac0ed8135109a14b447b9667099a23bc479867f11e20be4a218797299a06740cf8f070abe15642b385630aca52f4a689135013e41f49608f7f1dd220ec41992c321f2634ca9b91532efa5e0c8468eb31d26430a783d129288629a4c2e91a3279223ac0ed944916823dd409a93af11e622ec6448cf111ee599c47788b9099a19fc47882f918961e5c6068c5f16de06740cf8b2b24c2616cb3e92672dbe406c78391350392027c83e8af31efe4b0410c98251b52532c68c98b324ee4d9c62f8c4b234623ac0ed944930ba2cac930985b22522d047ba8b6f2cfa499cb6f901b181a62cc93b8d1911e22bcc9d78cf111ee23bc7f784052f4a628cbe78fc114fe296492496612bba53846298c6729fa5494784928124ae3dc492c92551a225a24a7f97bf224e5304bb887bf217d4d9e66c9507215a314ca7095dd2cc245449b385ff14b249245408a7f0a2648e46e191d6a6cf14b49b384cd150229fc28980a72f9e470c84690bd27d616c497c536794b24922783cc4b23464f2447581db2892510c534985d16564984c2d912916823dd45b7967d24ce5b7c80d88f100724ebc4798c892cce0be49c891b91f823c1c66c936711d623bca31942721262cac45d884d11ee22e426691290cfe29a4c2e8c0d18be2dbc1938d19217e56fc45b8af3304a532cc5992772a0e42b462994e12bba598481897b11e02552c2fe8ff6a6cf3c1c66c91a311d6599c47788f327924e44a31944311e20be40ed803923723f04a13909318965124534985d16564984c2d912916823dd45b7967d24ce5b7c80d819f033a4ebc45d884d191223dc45c867f181a317c6d48d19217e))) (q (ReplayFast.packedGroup 6 0x336c8948cf1224a303462f988316562cd4b4f96d9270a49cca8392812b165eec62498b326c65494af38d1124b63dc492c90ef279e338ca7f8c6718a64a4457990d4ab171334c0e96492b15564e47793c92f7a23dc47a83171fde336c8948cf1224a510c534985d181a317c8d18b6f11d6050c09a813f0282346456e983f1ed231247688f2d1912296496e97ff20fa2fe457990d531f2046c20e8fa12b264c5c90c8e03165610047dd93a30792058cb3e96cf160a5b7cb6e8f5b20365384c59927318a64d8ca839040b1f33034c2d967d2dbe572480d92732a0e4a0492b8f7124b2495468895e72a4a4d8cc7c98ab2dad4b76c2e88f723462dbc7b48f2d1da20c5c7f78cf12cce23ac90f8b2b03be4e8c59a967d2dbe406c93995072502495c7b8925924aa3444af3952526c663e4add969f2882046c20e9593150229fcb39931725ba0f2470655db91e622ec47793c90dde19fc47b915911ea0c5c66d94dd2cce13348949125288629a4c2e8797181a317c8d18b6f11d6065c0ce819f16822cac7ba926130b659f493396df2bb6468c4758197288629a4c2e8b2b24c2616c8948b411eea2dbcb3e92672dbe23cc45d88f722b223d47f78cdb29ba33c49e49125181a23bc62f8143026a346456e8f6929965b649c2927327dd576eada8d192bb64ebc01c83af191256b489a97ff298a41f4a1f8bf904362bccae491b3304a3814a6595b3270a30046249273182e621ca8397972105576e475819714d26174595926130b644a45a08f7516de59f493396df117623dc7f794dd19e2449460688ef18be2b747b494cb2db24e1493993eeab5b468c47593af11ee23d40cf819d062e56d468c819730ba2cac930985b22522d047ba8b6f2cfa499cb6f8fef19b633c462f906503ee56b4624901b24e6541c94092571ee2496492a8d112bce54949b198f929962bccc1255ad91ea0ebc01c81db062e56b495594cf2bb54fbe644950727de4a04a829554a2b35374b3384cd2792510c4778797234623ac296884d2c5a23cc33f86ef2f7a59dc45c88b721f245648c9915911de4f24b16966711ee23ccb3b90f9116e22ecbde86ef0cfe2134449852d29ba44a4892944314d261746068c5f23462dbc475942d032e06740cf8b4116563dd4930985b2cfa499cb6f9049275e076c01c98ed1a3232249b9809f2ffe53149608bf915e65724c1294cb270a30049398c172f2e4e646248f7f1bce551c84994f0a093468c4758197288629a4c2e8b2b24c2616c8948b411eea2dbcb3e92672dbe4f24296942d278a224c9e3819f033a456447b88f3116e22ecb3388ef117259dcbde86ef0cfe58b4a6e84cd224a1e5c6068c5f15ba41247b4940929965b649c293ef24e6608c89a809f298a4b043b991131f2e20f441a93ed27ba605c8615113991223bc8928c0d1a32444a8c9d4b521ee518cb248edd21263edc9ce8f0b23265bfc72d913521e9464e26687972e6a3b848c99545113a5b0c9ef9469294642fa9b9c52d278a224c9e3962d2cce59dc87c88b90dde19fc2668797234623ac7d9953126e6518c76e9093273a42fc7709109090241d48a68e832209608e87c884d099a1e5c4758fb32a62518cb7f8edd212660be9ce8ee0a2b323bc9e4966711ee23ccb3b88b7117622e4bde86ef0cfe2134a6e91292886468c4758143026a04fc49e814122b229a4c2e8add1ed23b4468c88b71176537447b9125181a23bc62f8b6f11d650b40cb819f305e608ca65986325822cacb6f96d9270a49cc64493ef222545666448a5922b2468c475893d026a19fc0e29054a2b34564bff809d298a41f45fc92c115e65f247088c491656510c53491a311d604d456e90d530ba3da476881431a3223bc9e4962d21f2213447b9125181a317cb338b6f27462cd4b3e96df203649ccc4e8fa11c063eecabb8163108a2c1484998d109065ac49cc5683ad064e62c4ecf6930ba3b449d1967d166a5a7c94893989c231bbcbdd870f250d444e9cc8c491efe224c9e3962d2cee43e4bde86ef0cfe213429684cd0f2e379caa38edd21264e74a868ee10e2a1c9cb7f91130e914e6667888f718be62cc9b195251e12314c6339398a7df44a49f755478dde38e4271943b2d525ed4391920aa6e754c48db93732da64eea9e4d1a311d64f2447481ef032e551c471813529ba52d2aa3d1a311d64f2447481972b5607bc47788f32a8e22ec84b88f529ba62d2aa3d1a311d64f24474819703de551c09a94dd2969551e9e488e911ee468c475819711e623c4aa388f5062e601ac5ac8eb032e07bc47894b51bb605047bf98b52d65425e43287a91b9a5374a5a5807a9ba22ecc035547909a14b462591a316de510c534985d27922b747b497c128ae59f4b6f901b11d623a40cb81ef11ee107408d95ab1a322d0c47988f105f230344778c5f2cce537445d88b7117252d4c038ddb31c605140a083171ba637349608f7f19b2487cc20954715e601b484b8b2b2a7e55049a490d52f063844a8697a131523a5c99497d32f8e59cc34b9273316659849b195dd24fa538452c8c53313a57a29e4c8ef11e619fcb338797234623ac26693c92c12191c432933f311e229cb0694bd30225014471933103b652eca6e9448a79353749e456b19ed24354b3196b12b7623bc3cb8c0d1c96538460b95dd180259845fc8b410d2663da9e4c8f72cce) (q (ReplayFast.packedGroup 6 0x3b248d68d19077e20d4b29889d2a8a238c428852d269223bc3368f9d1efe47a447185792e6e3f6ca0551e9b05212bc73f990f207a5684a3495a4a6a3603c9438add11de23b47b594cb11d6249c0df940911c614b462f8c4b181a44645fb8b6f22522cac0cb8b411ebe49c4937901b1eda4984c2d967d2db649dc428942d099a22e445b88bb29ba19b43cb953f2a824d24c58847326623b248d6920f1a3239fc744883526a15b0e62f8c6729fa312c60688ef11da44645fb8f5f24e249bc80d92772a4a3c24678884315e634649279323a9a661bcb445251a3462dbc475819716562b747b6926130b659f460688ef279223b488c8bf722522d047af927124de23cc45d94dd11ee050c0a2893d039634649288c5f1896303447788ed22322fdc5b7912911d62cac0cb8b411ebe49c4937901b15ba3db4930985b2cfa5b6c93b88b9116e22eca6e8f6b299662c46448ec8a4a332247bb8f6b299562c6471885118e631d4bfe984f10c21b2440f98b09ea7238c296885128da4d247a984731f8246b273cc8e310a250b426688f1080a08749ff8e7929264a1c2fe875f309e5db4c0b88610d9262c292dd25b24a150963cb959911da214426688f70cda509499184b3274a5b0c2f091e90eae4f1c28498372412551444e88a528d22244a258fdb20c2218499083730ad247f2897cee11cfe44baa21c8f7062e0fac66c90ac9d93303476451d5899a23bc6398c750e6e1cd43b0954b2662431424091d4af2f346447b831707d63364a8390ad18a643aca658af330494566a83900c9d9343ac9cc4ff991de23b433693332c9242ec9c78e7d3206178c2ee93311eb221a44308ff90eb63b22a69ccf1250a23dc856925719b2534c7b853c9acce23bc8d188eb2792456492388e903de065cbcb93c92346599c8ac944314d22dbcc2e88ef248e23ac09a8add1ed25f04a2b967d2dbe23a447981ef032e56ac471909719b623d457990d51176050409f86ef2c8e19fc68c8b4310ca44946068c5f29ba22dc45c8fa71efe322462494e111de191c3cb943527665c5c44c90c0a9c3406cc4c92733166541c9b1952521c253fc6338c5329c22caca2f4fa791de19fc92388e910ca191cb0497d52b863e9cb7b841d20995e5ea6e94b4a09b41348fb5159a34623ac8ac88e903de065cbcb8ed3165645645a1944314d2468c475813515ba3da459a8b4b11d223cc45d94dd16de6174be094572cfa5b7c0a0813f2792599c4778797032e23dc0f786ef0cfe56ac68c841d224a303462f8c8914b25f946e994c520fa485cbac8e0320363eec939816315e62c14aea945f2cbd5f969e4966711ee456447491a311d6065c0f7945911de1e5cb788fc711e61bbcbf294dd117604d4471884d1912224c2968b43288629a456e8f69166a2d2c5b7985d2f82515cb3e96df028204fc0a2841d02364604ad58d19224a303462f921f30824d24a2a94af2de656ec25996d9270a56249398af328be53849cc8c49307e638c393950c9da7468c8ac88e911e622eca6e88eb026a2b740a0813f2792599c4778797032e23dc0f796f11f8e1bbcbf2867f083a046c8c095ab1a324494a218a6918be23d466d83172b8660fc76992191f223124a57945b1912380c7028dff14b2418496e833b1d9e44d4bff943f1b955e5ea6e94b4acbf53849cc55adace64912c76d6752bff579cc86cc531a22319c92d94ff1ee2338cc865159acce133489488f727924494a218a6930ba23bc3cb8c0d18be468c5b788eb29ba45644718adf275e04d40ed8f6928923b44c318b4130b659f4b6f88f30cfe1bbcbde9677117657fca2193c929ba456447988bb0dde23bc33f91a316de29a4c2e88e311d6076ca248adf1ed2618c768985b2cfa5b7c5a093af2cce133489488f7224a1e5c6068c5f2a9a06740cf96d9270a63b459592731a3256b404f97ff298a32245fc8af31802597c60b97972a0a31549b18c672a4a53fc78490e1215a4e6466c95b3189156b647b94dd22b2238c8d188eb033a067cc768d192792449462f88ef16de510c534985d03b6512456f8f6930c63b44c2d967d2dbe3034aa696d9270a49cc595942d11e622ecb3396772f7a2d0401c8135275e1334894879720ca54c4a318c892b5a224cb168edd15e6149486a96612bba53849cc8f81189157fe87a94b5226a027cbff809d298a322487b946325822fe47088e5b15e6312499890d52036598c939969f180262cc60b93632a4a3c24aff88f711d6238c87a809d013e4b04a5a90f72c5a592476e94bf20263e4c773976b1e165a147018dff2c7e484aaffc8f52bfe56d45958d192cbe5e5cb0a55b39efe56ca7c0cf8125565b4c9055159a9ba599c26688f72792510c4778797234623ac8ac88f5062e23cc33f86ef1176576cac994b521ee07bca318f2d007243d491483af226a027cbff809d1db650fc774821b2c9246cca5f8e052ed53cb68d188eb2cce23bc47994dd2bb6456445d9593296a518c0f793c92cee5ef4377867f11ee23d418b8fef19b613346789125288629a4c2e879718be2dbc56e8f691da23cb464492912ffe0274a6294cd17f2312457990d531f2346441e95b51dce3b74af287091d414a469e4966714b23224a218a6930ba537447b91a316de23cc45d915911ea2b747b48f2d11d6576cac994b503de3b44c2d967d2dbe23bca3183171fde) (ReplayFast.packedGroup 6 0x44645fb91a316de44a44758b2b032e2d047af927124de406caa0906714d26174930985b2cfa5b6c93b93af11e622eca6e88f72cce322452c9251299643ac6298e471d820c9cbcb4ec198964f248d18b6f11d6065c595954120ce29a4c2e926130b659f4b6d88ed275e599c47788f311ee23c4a16819f24a2532c8758c5318be319ca7e8c0d22322fdc8948b411ebe49c4937901b24ee3224a928f090a5a076c09a819d099a22e445b88bb29ba33c43cb8ec12cce23bc9e488ed11e623dc478942d234623ac0cb819f2a82322462f8c4b181a44645fb8b6f22522cac5a08f5f24e249bc80d906714d26174930985b2cfa5b6c93b81db026a4ebc0ce88b9116e22eca6e866d27863f6c1f28f7f0576027c01894d72a6244cc0fb932f299e31cc5799061304a51a4a658ec91a3220d4a508f871e1643148d54ec199b242b4af38d19250a583c1df883d106a632c92d90ef1d82447444e934b1f3a3dfc15d809f0062535c899932f03ee31cca7f8ce319f23434ad480f92c9d4d2e29688ed109622e445b866d1d5e63748ba93310bfa15ac74c93bb269640d43b58e769c8f317c63394fd1896303447788ed22322fdc7af927124de406c93b95251e1233c433687971c8a391c9ca966b106a2bcc9248d1926454476266980f22393b0642588eb03b61334477866d0f2e43dc301906b261a1dd415d8ec128d218f499893972a8a22747ce919d31ce24129cbd20f2ef23c2c8408dc523324e5c91898c6a4a361745799824a65f0afc16091b89fb723c4202884b234623ac0ed81352cce13343368797200e4ffc943980f2e6a4cc4835930d241e3e4c3ba821d0c06524c3b290532eda3f6c7449817265d5506478954111ea23dc7f78cdb24a2317c6258c0d11de4f24476911917ee468c5b7912911d62cac0cb8b411ebe49c4937901b15ba3db4930985b2cfa5b6c93b88f311765374678966732222dbc475819716562b747b6926130b659f460688ef11da44645fb912916823d7c938926f1176537447b933b10863464c81533ba81223dc47a8fef19b6317c6258c0d11de23b488c8bf716de44a44758b2b032e2d047af927124de406c56e8f6d24c2616cb3e96db24ee22e445b88bb29ba33c433687971912541c9408f6b299643ac7bb8c531a32319c41a94fd272a5494c52933ab2234e7c5348f69299643ac6298c6729fa49f49408c892a4a2964af38d1124b643bc9e78ce329fe61bc6398c751ec60bb4c88590399123ddcc14cf6b29954ceeaf394ff267555069288c5f1896303447793c911da44645fb91a316de44a44758b2b032e2d047af927124de406c56e8f6d24c2616cb3e96db24ee238ca1688f3117222dc45d94dd19e223dc33696670f2e3224aa087030dfe1c143b790f915e629649278f6b299643ac6298c6729fa61bca9296891e124a14a698d19077e0c9c41e8835272a60a4b3388ef0f2e4e5429691a311d6065ca1684cd2812640c92e888b1f3a5eb42cf8f93241e180cb868fdb23a560a69cf8a6928ce52f49ce9145305248449218ce519f2344c92d90ef2b4a438aaa0cc8924a2317c6258c0d11de4f24476911917ee468c5b7912911d62cac0cb8b411ebe49c4937901b15ba3db4930985b2cfa5b6c93b88e329ba23dcaa0939f14d23da4a6590eb18a6319ca7e95251e123b3418b832720193b369e488ed11c6214429691a316de599ca6e88f3225223ac0cb8b4116562b746258f6d24c2616cb3e96db11de4944aa0939f14d23da4a6590eb18a63b3464488bb2d853b3662f8c6729fa303488c8bf71ebe49c4937901b24ee3224a928f09033a50b426688f1117222dc45d8cf10cda1e5c766924d2a8a22747bf8ee3013e54c4b7f91ad0bfa3f6c579924f30de5a24a698d19106a3e1c9a7946926625ea4a5151ad91da23bc9998c8911c613343368797235a3d4cc9098a525623b24b548f591a32568473f972aa49b312c9e491a316de23ac0cb8b2b15ba3db4930985b2cfa5b6ca6e92512a824e7c5348f69299643ac6298c5f18ce53f460688ef11da44645fb912916823d7c938926f203649dc64495251e12238c2968851285a23c447988b9116e22ec67888f70cda599c3cb8a591d9a551444e8f9d200e336480695e72c1e20f441a928524b63abc8ba939521de3ca42fe8fdb1f0e2bcca34873b249e418463a986f24620e0467190c72ce64932ad2d49f1a195caeb9595a49d9b23b447188510a5a29646258b2b15ba3db4930985b2cfa5b6c62f8c6729fa3034477911917ee44a45a08f5f24e249bc80d92771912549478484cd117222ec67888f70cda1e5c943980f319217f47668e452b364e54b3588352d9a3fbc8064ecd8e8651a46258f6d24c2616cb3e96db18be319ca7e8c0d11de23b488c8bf722522d047af927124de406c93b8c892a4a3c2467888f70cda5cd4998906b240e483c5798f0b249e61bcb4494d31a320efc41e88352e1a37148cc908124624e5c364868d1d996326c07928711c614b442884cd28da4d248b78473266246b49078e7f3191550664488e30a5a494462f8c4b181a23bc9e488ed22322fdc8d18b6f225223ac595819716823d7c938926f20362b747b6926130b659f4b6d927710a20674a169667099a23c447988b9116e22eca6e88f70cda1e5ca0481bf124e3daca6590eb18a65b0ca9f9541269262c49a884731ff2)))) (q (q (ReplayFast.packedGroup 6 0x599ca3190f5285a4bec7f088f5062e44646068bf716de419c534985d16564984932927124de616cb3e88e92f7a13340ed88b9116e22ec3cb911d2662551444e90131e1640d4aa68c89204e3ddc68c83bf107a20bca51973f28d2433478e8533293940d64768851284a17f42b590349fc323b43368893109618a4981909326323c8c86653a191de23cc9e488ed1f2a1ddc8d188eb0cda1bbca6288b9116e22eca6e88f72cce238c42893a11fc223bc9e48f9511c64e84476885111e61ddc8d188eb0cda1bbca6288b9116e537447b96670f2e59dcb1688f5062e5ce48d18add11c6599c47793c911e63e54b3b962d11ea23dc18b942d0dde23aca128f6b29962dbc0cb8f6d16564984c2d967d181a23b488c8bf722522d047ba927124de17f4a0497bd099a1ddc33694c5117222dc45d94dd0f2e4cc46448f771a32050c41a906b2a625cd48098f93113a3c2cb4e94a2ae73487ca0494250b125f4432197389fc323a40f781972b56107481595751bb66104b7881412e063f1c7f094690c8655dc449852d2bfa5d1cc03557791ea0c5cc1f8f8d2aee3e148f0958f2b7e3a149825739a07a3c7441d9702a74323b433693a0ac5b1bbc47687770cda224cb1686292e72424caf293192c924e74a484f9591e622e445b88bb29ba23dc47793c911da44646068c5f23462dbc47588f118963e5447888f329ba23dc9e4966711de1e5c8d188eb099a5504a329067026a076ca5a90f5289243dca319135013e0274a668e5b258223d4bdd981d2c9252fc745931b0ed23d62a32d5412cce133447888f31176537447b88ef279223b43368797234623ac471885128ca1c0c37f87050ed21dbc87c95ef22b2519c8468405296a52f4b2488f521ee07d429087b3273a396c7289485266239dc9dd5465a79223b447188512a82599c26688f111e6537447b88ef0f2e468c475946515ba3db49e488ed11c62144aa09667099a312c47888f329ba23bc88c8bf70f2e303462f91a316de23ac999852d19123dac768926524e249bc80d9159296a43dc0f781f528c6616c53496492cfa5b6c93b921115ba238c47b8c5f16de0c5c1938cd92a0e2cac8065211af764942a32c8f5062e601cbdd981d22b252d487b81f528c65334b2498832e6a52fc27093fa9f2b23a45a181ef032e56acc0394b51bb6346496983170656051409a81411efe23d466c945b20fa238c56e95ef308e212c7728f951ed662c4c208b2b0a5a3db4a3297a115e629a4be094572e364d24a578a5921aa49bcb3e92112652471480d96db21d65774939936318a63f6493e95e8a4a35cd4a5f96ff0ab2501a8accc4b181a23bc9e488ed22322fdc8d18b6f15ba3db4b3388f31ed63b44932927124de406c64488e32a8223c445d94dd11ee1e5c62f88eb0286051409f81411efe60fc66c8b2b2fb64e8c90f967d01320274b6d8a69203249dc8ac5541a252312c47888f31176537467888f711de4f24476866d22322fdc6068c5f2cce468c5b788eb285a065c5a08b2b1ebe49c4937901b2a824ebc833813514d26174930985b2cfa5b6c93b925119122bccc1294cb21d6314c63394fd2a4a3c248ea8c4b2792468c5b788eb032e2cacaa0906714d26174930985b2cfa5b6c9d788ef11e649443b78af3304a532c8758c5318be319ca7e8c0d11da44645fb912916823d7c938926f203649dc64495251e121da40ed8135285a22e445b88bb29ba33c433696670f2e61bc476884b0e0a1bfc38188ef0cda43e4a3394bd212656849ce938918965b6c8758c5318be319ca7e95251e1204d426688f119e223dc47788ed0cda1e5c8a28f591d9253fc77685e11a325a241df92852f5e3364671960f19f2496c8778d0d2c9e48e40bf98d5229d61be56f90d52cc261bcaee96891fb24a14a69929b1a3220d49ca929f19b2338cb078cf92eaa496a8eac8f519b65e147bb8fef2bce34649408d11106a496c87793cf19c653fc63a94ed23aa1cd495f903721023f3abaad0ef2543343495093b12ea94a7e47b8fef2dca3444bc6925b253e43bc67293cea71311d43659130af5f23dc19383bf1e16133480397af1f26552c9c48e68a4a3317c6258c0d11de4f24476911917ee468c5b7912911d62cac0cb8b411ebe49c4937901b2a82419c534985d24c2616cb3e96db24ee4ebc47888f31176537467888f724a2317c6258c0d11de4f24476911917ee468c5b7912911d62cac0cb8b411ebe49c4937901b2a82419c534985d24c2616cb3e96db24ee076c09a88f31176537447b96671d8255348758c531912296472397971a320c9c9e494dd11e622ec62591a311d6550409a81db16de065c595906714d26174930985b2cfa317c60688ef11da44645fb912916823d7c938926f20365b6c93b8ec12a9a22dc45c8adf21d6314c63394fd1912599c52c8e472f2e3464a928f09275e33c495288f7077e468c47581db026a067c0ce8197285a23c47ed8e75073e0f947bf82bb1b7636fca35919129ae05949dc52a599b2579c942960f24b643bc57992a4a4a323d466d97851fde0c5c644950714b24a0492894cb21d63ddc6298d1918ce3f54a7e936f2a4a579c688925b21de4f3c671986f15e64922952cc4b18be4354c378ce319f24a94c248d0caf2f5b6c8758c5318be319ca7e95251e1242b47648cd92dca5e32760cc5f1896303447793c911da) (q (ReplayFast.packedGroup 6 0x37fc909919d1e165584ad096a922be5be479e88b91f363bdc98388eb067e0db488791b31df60a74789932d2a7e3eca983d30732261c74b70588d9dd24894a8c92eb260d50ee3c886ef2d4a1de43b9852d109a3ba487c8893244a546497596ed22c2543498e9093117250ecaf55307912623a4b3b86ef099a1e4447190f9109a14b49e3950d2dda45843d9931d29de5be4a0493071dc145f68d188eb11ee06740cf93c931d623c444988f30dde621411a8ee91b464b04b33884b0c525f4429287b322fa1f4c912837307ca4182c32ca592346599c67888f311d6051409a81431a32619466d88f711ea3fbc62f93c9032e23a48948b6f16562b747b6926130b659f45a08f5f24ce62344768bf72f8624f40a081cb033e516c96094790dde23c42028705043a524c9318c0f1ffe1064a2e8c4b203654f4b0d8c891ed6532c60098af2fae49dc84e94ed29d6609c6ee8de12bba584c7b782fd184642ac534827b04ee5b9a931c8eb032e2cac56e8f6d24c2616c474912916823d7c5b7967d24ce51743778c4b203632244718c5f1ed6532c60098af24ee541c94092571ee2496492a8d112bce54949b1926318ea53b463387670ec2314cac498d92cc22bcc92754798f2223b433a88e310a25f0c475819716562b747b6926130b623a48948b411ebe2dbcb3e926717ee51746448d19033a50b462f9479224a1ddc7b594cb18023b64b0592732a0e4a0492b8f7124b2495468895e72a4a4d8cc578c491efe5302a3cd7c311d6065c5958add1eda4984c2d88e922522d047af8b6f2cfa499ca2e8c891a32067462f88f118963dfc10e84052036524c9ff947911d6065c47493ff250e5feca4988e310a21334a1688b90d621aac45b984f0bbe481c907857b1d1a47f2a3cd287181e3dac17894cb2fad530620293ff250e4e9438c87150e365304a3c588d91ee3fbc64488eb033e516c11a8141258204d456e81431a3224f45958197168206741e58cf116de63acc469225189244941f683e524263dac0b094cb15e62c14aa4924f2cc2406caee92731806541c7bc9486b0cb32248d188eb032e2cac09a8add1eda4984c2d88e922522d047af8b6f2cfa499c0cf945b11ee050496088e3028634640a2819d11e633c49e48c5f2cce22ecc3286ef0e0623c462598eb303e23b45fb945d15e6406c7b5924f29963004c5792771ec961968d188eb028604d4471884d033e516c7748d190396050449e81452cce065c47484cd285a23cc3c893c930ca468c475813511c614b44798143032e23a445d8c8916562b747b6926130b644a45a08f5f16de59f493393c911ee067ca2d82351dd205049608d190382072c0a2819d285a0f2c6788c5f2cce44ac7e198eb11e231248928893278a3daca659549203649cca1f88f10c525c9cbe888b711721eccaf18dcd1d7e4e02a1fcbf9180262bc9b195251e1250fc1f2921302c22bcc582924f2cc2577487496752d9150fe44996770a5a213445d8ee9099a1e4447b92252a32336497590ad2dda54348b08c5321261ecc98e923d09c6120cb7c9331287e4ef47ab586591da19d46d7889330ca1ddcbe89301278e506487d982e9ecb4dac6078c171eca431c70393b3267a58bcb3a93989ecb5984aee96cb273231cc63a94ed213a1d9c7b2536b91da1bbc47887050e062134266942d28ce4daca5e90930ed21ab4358939d2ad244c4a9d954507ba11d4c834daf91d6065c5958add1eda4984c2d88e922522d047af8b6f2cfa499c5fb945d1ed6532c6008ed92c1622ec6448cf111ee317c62598af24ee36bc62f88eb032e2cac56e8f6d24c2616c474912916823d7c5b7967d24ce2fdca2e88ed1ed6532c6008ed92c16312cc579277116e22ec64488f7033e4b0467888b9316223ac0cb88e9117206744788f7f0cea22ec77488e3033e50b47ff821d080a5514a4998c90bfe39e495888e310a25aa494387b3273a613ac58d8b119b24d8ca8390ad2a4a314caf396cb250a577492b949f2bd936be6078c171b5e06744788f7f1896238c0cb88e911762b748948b2b1682067c62f8fef1ffe0874202954529264a1cc0782ed213a5f1caee966115e6493a6d7ccd92a0e42b462994332cea57746d798fb23ae527e56e819716562d04a4f966115e6493ab64cc5318ce5b24a6954d599e242b4a928c532bce5b2c94292572bba3dc47b792591502495491c8d10a6ff50ccb3a937f2bb94d4e9a988e8a483238ca86924129a9485647b8415242a38b48305307aa624c1a7cad6ff1dc16076c0e96492e694f26b3388ef0f2e468c47593c911da19b47ca9609267e23ccaba88e303b64314a6e9448a18b23a4266988f114e4314b885575acce468c47588512c1a23a40f781972b5622ec84b88f529ba376caba809f2ffe0274ab588f0aaeb23ac0cb95ab10ca55d47f093870f7252f27f0c8eb032e56ac0f78865205655d46ed8141270e1ee43db96b72fa223c2823d4fb2c3a48e44828603208d3d9e7b3925aa8cf138ca3353a18b161624b2490f909065d3a903c4cd27fe524c94392072edb180cbb654c59f3a63229a9c58d26a53e5647793c911da19b4b338797234623aca6e88f31f2a1ddc37794c52742419c09a9065205643dc47484cd1fc24e54365932510564c827f0c8f711de4f247ca88f311da1ddc37794dd234623ac33694c5274204d4815906521ee) (ReplayFast.packedGroup 6 0x510e0fb954b1f3a4ffcc8d95f322ea4eec1ff8e2524623f04a078dc6aba7322462591a311d6065c474912916562d047af8b6f310a2fdc9388add1eda4984c2d967d28ba406c47988f7116e22ec4788c5f2cce29647b594cb180262bc93b8f512a8a22948038cd92a0e574c1938d192886314cb6595dd1c8a07d453494d51ede4e6c9b14e45a3462dbc475819711d244a4c428bf715ba599c9e488ed11ee61944798a591ed6532c6008c4b18be2cac5a08f5f24e23db4930985b2cfa517480d98af24ee322447888bb1ea255148038cd92a0e574c1938d192886314cb6595dd07c24b4c452889d11c622dc2968f1f00923b8c42583cb2d1a502472298c3285a3edc47688b70cea065c47484cd16562d043c8933309ea2bccb52924f0eea4fda999d00123565a5cb9d90772cea305c6079333321e501cb548def1f5a454c9fa8e0f1b925d7476f58c394d253547b79363150229fc07d92e72f194e6e5408a7f01f6144cbc64e459e16600aa4fc19711d21334a16900123565a5c7db8ee10b3e509cc0d53f7a9f25982ae9cc5f1896468c475819711d244a45958b411ebe2dbcc428bf724e22b747b6926130b659f4a2e901b2cce4f2447688f730ca23cc33a8a591ed6532cc579277191223c445d8f512a8a401c66c9507114a227460088b71e3e012497b884b099a1e446788f9d27fe100c1ff95d321ee07d40fb8a692a064fdc62f8c4b032e23a48948b2b16823d7c5fb927115ba3db4930985b2cfa517480d92772a0e067447b819f11c622dc45d88f1099a50b41e59141293e346472285df27364004a6a8f0b26c6630c8d753f7aa42505c7898ef71ede5774b658c5318ce53f4a9295e7250a583c92d90ef1d224cd49fb8e5aaba7468c475819711d23d44452889d2a8a2dbc5958add1eda4984c2d967d310a2fdc7b594cb315e300447988f72792619447688e3116e14b478f8049109619d4a1683cb2d1a50249c790bb1cfa5cec83b949f2a423c4c8b891311f5a1dd482d4e91ac9e5e347484ef7ad9e3bdcae9549f98be065c474912916562d047af8bf724e22b747b6926130b659f4a2e901b24ee541c45d819f033a33c48a08d19215a314cb6596752bba305c6078283293e561caaad2812f7e55527a8c8e32792468c4758f1f0092619447b988511da212c47986752cce065c47484cd285a1e441e58f5121ee07d4b9a94bf08ea4cd49fb4f5191d2603c471852d099a5a34a0490511ea2600a9fbd3f709c24cac8b3535d91e223dc18b840527fe5fec943946926ba3b3c9175885a34623ac0ce88f72792067cb3388f30f220f2c6d198851f8663ac960823511e21bbc8be88f5244a086c1f283e3233a0dac1b6925f00720ebca8e988d265a419489a94e92fd65a9292fd1a311d6065c595819d11ee4f240cf986531d623c4b33988522fa23d4912925f24c2616c474912916823d7c5b7967d24ce0f2c6d192c1046a0f948ce836f19120fb4bfc8d191fde336c47986ef224a31243c88cf118be238c56e8f6b2996552480d991924e6303ca83959925025f1c92b8f7124b2495468895e72a4a4d8c7bc8c032bba5984579924eb11b0a7417a8274a2fb23cc8d188eb11ee06740cf93c931d623c437791251892621411a8da325823f0cc32819711d244a45958b412cce1e441e58c5f16de22ec8be8bf92f92322452c925f24c2616cb3e945d203649ccc4690672f6600e45348d192a3244d4b528f3d2eca0f946ff958722f646cc14d83af26de3364795950729963004c5790ad18a648f4acc98d915e6580abb2c8f32a3244d49e488f730ca468c475819f1b464b04c4697b31a32419c534803903b60674c7588f1224a317c624917d17f25f245b781971656599ca16988514b2497c930985b2cfa517480d9273191223a445d82351f8644ac8948b4107964894bb28cd92a0e5a8c4499677099a14b49e393c528755a8e56f954d1bf23004c57936f215a3dbcb515519a79223dcc3291a311d6067c6d192c1311a5ecc68c906714d2076c9d7819d31d623c48928c5f189245f45fc97c916de065c595966711e6621452c925f24c2616cb3e945d203649cc64488e9117608d4266912916820f2c67895312a320f94ac392131e164004579968f304a4924a659661180262bcaee936321d25494c4a9306aa3362348d193c911ee6194475819f1b464b04bd98d1920ce29a401c81db033a63ac478912518be31248be8bf92f922dbc0cb8b2b2cce23ccc428a5924be4984c2d967d28ba406c9398c89112623a445d86ef1f8644a45a092252eca546466c92eb2a0e40fc3a996731e56532c60098af215a314c91e98d91f364712983cf092d913e6e5799248b11b468c47588f7033a067c9e498eb11e2449462f8c4930ca45f45fc97c916de065c595966711e650b46d1988524be4984c2d967d28ba406c9398c89112623a445d96770dde08d477492c11f8613348948b410f220f2c67888e315ba43e4426852d278e4f147b594cb180262bc9b195251e12623489a96a50ee61de4a1d83e52426467478595612b42457cb7c941111722bcca7c924f2cc25774874989518a6319ca7f968929a63464bfc883d21456236471852d234623ac47b819d033e4f24c7588f1285a065c47493c511264f1cc32884d11e6599cb3b98851dd243e46d1917d0dde08d49608fc3099a0f2cc4683e507c6))) (q (ReplayFast.packedGroup 6 0x3b7ac5ecc4b23462dbc475819716565cb48338a6930ba4984c2d967d310a2fdcaa698af180223a489493af16822b7c57990d52cc25774b658c5318be319ca7e93c930ca23dca238f5f24e2517480d927703b623cc45d8cf1191262f270ece1d05315cb647b95d306564f2411a8ee930ca6214476884b189623c48d188eb2cce065c47484cd16562d04a1688f30f220f2c5b788e315ba14b47b6926130b659f4b96870321f22bcc9278f6b29963724840804500965d3c3d995a11e1646646d8920d27ca4bac8b5923108ea5bfca9f95309b633ba438190f9117623b433a8c891ec9372662f8c4b234623ac0cb88e922522cac5a08f5f16de62145fb927115ba3db4930985b2cfa517480d88e30a5a23b4c3288f71096574c774819d2792067c479972d0e0643e452c8f6b299662bc93b8c012cce2bcc927832b117623c433a84cd285a1e446788c891eca48348a08cd92b5e541c6e490f703ea5bfc53498932bba5b2c6298c6729fa5494af392852c1e496c8778e911b62431c9b790df25365d7c6718cf9254137264758fb3300654fc78584731b91624eb30989323893726ad094bc9ecb317c8948f5f17ee49c4a2e901b315e49dc60088f7065623b46788d191ec95cb6471852d11ee574c19593c9046a3ba4c4288ed109623c48d188eb032e50b447983cb2cce5cb468c8dc91b4e05b473e92509b4f4f2447895d32e5a34646e4804b008a420447991a311d623dcc32988511da238c45b852d1b4e3ba442586752cce065c47484cd285a1e441e58fb31b5e50242ac90f9280e5aa4a9a915327ea448c8a78775117220ec9ae860325ce5e0c98e95ea9cfb5514909572dacce4f24c4288ed234623ac47b986511e6238c296832b046a3ba4425819711d21334a168791079648349f292eb10865314a04939f1f9a54c492896ff2a8a3e749ff919d2fd20b3c169972ca98b238c296867511d213343c894c525d6238cb9897e91cfa20fc98e94eeab0f23a426691173005372662f8c4b234623ac0cb88e922522cac5a08f5f16de62145fb927115ba3db4930985b2cfa517480d9667279223b447b88f314b23daca6598af24ee300464488e3116e14b4ae9832b046a3ba442588bb11e21334a1683cb1b9243dc0fa8a6924a2551445290072426561c66c8f0b2a0e40046fc94d49b93599c9e4988511da468c47588f730ca23cc33a88e30a5a574c1958da71dd2212c0cb88e9099a50b43c883cb1f6636bca04855921f2600c7d69407284e454c785977f27ea20ec6e4935d31ba3e74bad4df9af7e4d8a928c1f521ee238c47484cd0f224942ae9d86511ee6214476884b11e6468c475819d2792067c0cb88e91176312c8948b2b16823d7c5b78bf724e250b4b33879119e2317c78f8ee30092574c9d7906703b64194a8f8a6919123464c2e926130b659f4a2e901b1bf21c0ca5e909315e6511cc1294cb180262bc93b98e90dfe1c0c68c90f9273a56fc3b797bf2c5e5c7435a9682b1d32b7c74c4df99896468c475819711d244a45958b411ebe2dbcc428bf724e2574c8338a6930ba4984c2d967d28ba406c0cf819d2792547c68c906503ee3c7c64498652cce076ca98804900624ebc77188f311ee22ec4768675099a50b43c88c5f226629646fc92d3062e3364b86913115be553460098af24ee541c8568c532d965774c7496609bf3296462591a311d6065c474912916562d047af8b6f310a2fdc938906714d26174930985b2cfa517480d8d191912076c9d7986511ee23b442588f3117623c433a8c5f262a2b7caa68c01315e49dc6fc9545200e3364a8390ad18a65b2caee98e92cc137e64789667234623ac0cb88e9099a50b44798791279223dc1e597fb250e447488b8e8b28d24cd49929213233237e48b383dd27c2529274cd0d52cc25774b658c5318ce53f4c5ed5251e1242b4a698cd92d125b94c5e5683981e5a0a898cd192346419cc4288ed109623ac47986752cce065c47484cd0f22645423a93351cb61dac898591599b2468c5b788eb032e2cac8338a6930ba4984c2d967d30ca23dcc4288ed109623cc9e488e9117619d4b3384cd225250b43c883cb322a390430f92cd303654348b59469293e3a647858e83233e4534918817f31a964564758b2b032e2d047af8b6f17ee49c4a2e901b20ce29a4c2e93af11ee23a4a168c5f322a065c474942d1dba4e74579944731e1645676e9661273a2bccaee9145304a49cca659507180262bcc8a570d89c2454c9fa9420a62b322447988b911e6468c47588f72792621447688b71896065c474912916562d047af8b6f17ee49c48338a6930ba4984c2d967d28ba406c68c93af109622ec478942d0796317cb3397792a8a22749ff900708060ffc66c8ef71e56532c60098af24ee541c8568c532d965774b308af324915de647688b70cea23a426687912ff65de4a5f93151d165cec3b590caaba74f248d188eb1e3e0124771986525ee23dcc4288ed109623cc0cb88e91176312c478912916562d047af8b6f17ee49c4b3384cd285a1e441e58c5f11c62b7429688b71eda4984c2d967d28ba406c64495d30e061bfca5e909321f23edc9ce8a591e165c347b59803235e532c0fa81bf180262bc53496ff24ee45149b195251e12510c47688b70cea22e4476973b266218943b49374a887552ca2188a532360c9c66c8d1929a9) (q (ReplayFast.packedGroup 6 0x23cc8d188eb033a4f240cf819711d222ec62588f122522cac5a08f5f16de2fdc93886752cce1334a168791079633c462f972d226a026404f8927039241f46448a6925823ba4579985d1e2a616cb3e945d2036519c9d790d92d02609499e94cb24e63004c5793632a4a3c247b290812246453c301860922a2483487f914127ca3364ad792eb2bce3b7c94297f50e06583c87c81532f4d583e56f90d52cc25774b658c5318ce53fcb078ce324b633e48778e911a1a407c3be9238afeb3bb447686752d4a4fd43be8775107a5fd48b58f13263a605c8b393f31dc145468d188eb2e5a07249e488f7079623cc0ce819f30ca065c47488bb28ce5a0486c933d18be312c5b78b2b15e63c54c2d967d310a2fdc04c8a6930ba4ebcc1294cb315e4d8c8948b411ebe49c4a2e901b24e63224a928f091802027c960907d226a23b467896671a324544b6488f323462bccc2e93af304a532c9e488f707966194b4090d9267a2dbc475819716563c54c2d967d310a2d04474936b2ccd454664488f721b24cf462f93632a4a19d43c88cf127ea45449ae961d26815e9eba797a71fb94d0666c93409ecb468c475972d03924f2447b83cb11e223cc0ce819f30ca065c47488bb28ce5a0486c933d18be312c5b78b2b15e63c54c2d967d310a2fdc04c8a6930ba4ebcc1294cb315e4d8c8948b411ebe49c4a2e901b24e63224a928f091802027c960907d226a23b442586752cce1334a16879119e2600c7d68f0b2ac23d9490690ff27ca33640a992eb2bce2b7c94290d52cc25774b658c5318ce53fcb078ce324b633e48778e911a1a396c80f94fb0c061824bdc4f65acce468c475819711d21334a16972d03924f2447b986511e606740cf88bb30063c2cab0946707965a0486c933d18be312c5b78b2b15e63c54c2d967d310a2fdc04c8a6930ba4ebcc1294cb315e4d8c8948b411ebe49c4a2e901b24e63224a928f091802027c960907d226a23b46788d1922a24dacb64cadf21aa5984aee96cb2d914dae3818d1917ee30048948f5f24e2517480d8c5f24e63ba445d88ed0cea43e49b58f65181e296460b9399249259d46dc936ea2a3322447b90d9267a317c9b195250cea13343c88cf12d4a4fd43be877511724d7466c91512bce180c942890524ae53ecaf65467a79223dc8d188eb033a5cb483e82351dd2067c04f92c1013223cc89a988511da212c47886752cce065c47484cd285a1e441e588e30a5a22dca339081008a448c8a786030c12371c90693e525d65cc438190f92e9e1eccad08ec522d63c2c75e919922ce11d49185731a5d6238c29687912d4a210cb988775107a53147858ec522d63a6c41091989b8f599c47991a311d6067447b93c9033e6194c4288b7032e23a4b969135099a519c89186090f220264840914f2472011462f8c4b22522cac5a08f5f16de2fdc93888f111762bcc78a985b2cfa517480d8a6915ba3da4a6598af24ee300483e8235013e4b0464481c9079633c468c8dc71e1646646f9933d26c65494784928124ae3dc492c92551a22579cb448cd929fe54f4633828918a6303c52c8c1726fd519e471852d279223dc8d188eb033a5cb483e82351dd2067c04f92c111e223ccc32819703926214476884b0cea50b41e5966730063eb47858dc7241a45049f295af25d65cc438190f92b4252f4b7c946708e63fec8b991671b9e4ab42be9622ae634bac471852d11d21334421883d298a43c4b9893ff30d1371e8d188eb2e5a02645348add1ed2532c479819d2792065c47488bb15e643544718b6f16563c54c2d967d20fa3ba46448c4b310a23b433a8b412cce34646e3870321f23d926e3d667234623ac0cb88e9099a50b4ab08c5f189644a45958b411ebe2dbcc428bf724e223c447988f72792067c45d972d15e63c54c2d967d28ba406c04c8a6915ba3da4a6598af24ee300486a88ed11c622dc04f92c1191244d433a879107965a949fa8775117253e4b3095dd2d96314c63394fd2a4a3c248568cd9080a4d749ff8eeb301e5a9ab96d86511e6468c47593c9032e23a4b3384cd2e5a076ca988dc72ba61dbc89155d3a34623ac479819d11ee4f240cf98652ba65cb483281f72cce065c47481db11760cac11a921525ee23c426683cb317a43fc8a093e531960e6c83c95af281e37ac828954527fe46749fe8e231c3962f668c98bd11e6371c38191a316de23ac0cb8b2b2e5a419c534985d24c2616cb3e98652cce23a40ed9531275e574c77488f7310a23b49e488bb189623c433a84cd16820f2c87c8af3288e3224c1294cb1eca453447b832b032e23a4a16968f26de177c80095af1f263c2c700514d94b249226e3d8652cce468c475819711d25cb40ed953120ca419c47b95d306564f2411a988511da23cc33a84cd285a1e441e58dc7210205b4891914d24265514c0797351d163a0c99a932522661dacbf04dc7a79223dc1e588f32cce468c475819711d21334c32819d033e574c11a832b2e5a076c83281f71176485497b88f11b8e468c475972d20ca07dc0ed88f3033a23dc9e4819f30ca22ecae9832b046a485497b988511da0f2c98a90ff2282055483c91331c3e387298ad667234623ac47b98652ba65cb48328a59032e23a40fb81db2a620cac98a4dc7a88e62f468c90ff22824f941cd90792b5e503c6f5905127fe0b4c9fe8dc701e6) (ReplayFast.packedGroup 6 0x5f1c5798f6b249e532cb308c01315e57749b196cb2bfd48368d188eb033e4f240ce92632282621447688f730ca238c42888f12e5a23d4202831711e619d4b33819711d21334a1683cb2a16483483e8f1f1dc60124a90956120a23c4c38186ff297a43e429093f922e650242c2968d2a964cc47588ea32b9d57fea9295fea63b4c74a0c94151d623a8c8f952639896468c475819711d244a45958b411ebe2dbcc428bf724e22b747b6926130b659f4a2e901b11ee5cb447a831719b623c40ce93c930ca23b462f8d1924c60fb41f282bb1efe41f4a0b8f6b2995505e64496eb11ee3fbc1e58cf1234623acc5792772a0e4a0492b8f7124b2495468895e72a4a4d8c6398c7529da4cf415f82c105d20bbcbeb9417209e303c1418287233a4db49be91b8a4c7346462591a311d6065c474912916562d047af8b6f310a2fdc9388add1eda4984c2d967d28ba406c478972d11ea23dc7f78cdb279223cc6788c5f24c6012c0248a691e3e3da4a9e94cb19120a2413d8c01315e303c6119277182e541cb3a928118a6319ca7e95252bce344492a88bb24b5498eb9688f5234623ac0cb88e91a32312c8948b2b16823d7c5b7988517ee49c456e8f6d24c2616cb3e945d203623b447b93c91fde336c4798cf118be5584380926311ee23c4b9688f511e65584380900708321c0c47191a311d64f24c3286ff21f20c5cb0d9667032e23a426683cb080a542c828988511da214433a942d0f2202640fa939f25ee600ca048f0b222e5e1c90784fb26625d3c77894050a4256340c98191281e5d7470a526394d23da4a6598af24ee3224a83928124ae3dc492c92551a22579ca92936318e653b49318c0f2fad4df61b5937caac35cb447a91a311d6065c47488f1080a542cc4288ed11ee4f24471885111e619d4b3384cd285a1e441e5956111e65cb447a91a311d6065c47488f1080a542cb33980f310a23b447b93c930ca19d4266942d0f220f2c0fa98032b0e3c2c27a920f27ea4cc4775935caac3558487b97351dd611d499a935d123e614aab0c8f32e5a23d48d188eb032e23a447884052a16599cc07988511da23dc9e4986511c6214433a84cd285a0f2cc0195871e16180c3049561241e4cc4775847526ba247cc2988b71e4d5cb662588f1234623ac0cb88e922522cac5b79885033a4f240cf986511e622ecb9682bb1efe32240248def20ce547c5348d1930ba4984c2d967d288e468c475819d11e25cb415d907d1bde41940fb98652cce065c47481db2a62067c9e4951f1efe00c483380491dc632241f492b511ee6214476884b189650b447983cb236e1384a14909314b25de489888a52786606ca6795f2aef322e4bbc51b7a34623ac0cf88f12e5a0aec0ce93c91bde547c68c98652cce41f40cb88e903b654c47bf803120ce01247718c8907ca0fa495a8c4b11e662144768675099a50b43c893f51cb645548db947325c22964b8698c521266452a23cadf11d62cac0cb8b411ebe2dbc5fb927128ba406c8338a6930ba076c9d78cf111ee317c5799447304a532c60098af24ee3a626f7c8f12e5a37bc8d188eb033a3dfc9e482bb20fa067c8a095211e2662040cb88e9256a3d44452889d11e623dcc32988511da238c29680491dc60f941f4884b0cea599c266942d0f220f2c77e92a921ee06fc7a984e12126606c78595f3235e484c7068dfb28d23b7c81e92cd1dda3ac44218edd2dfe14cc77052a991d65a34421953e9bdf346462591a311d6065c474912916562d047af8b6f310a2fdc9388add1eda4984c2d967d28ba406c478972d05764ad47a888a5113a238c29693c9033a3dfc0248ee320fa32241f283e930ca23dc476884b11e622ecb3384cd285a1e441e58cf118be2bcc77e8a691ed24354a658c01315e49dc6f790f7037e4aa4270909314b2606c78592131c1a51a4c4992cd2bba43e476e96cb2dfe14cc629914518ce4d8ca7f8f4f22cd4aa653488ed116e322462588f10cea1e4462f91a316de5a949fa91550eea4aa452c94f92cc25774b658c5318ce53f4a928f0929aa3364c62904f01f644ca6f7cc5f189623ac0cb88e922522cac5a08f5f16de2fdc9388add1eda4984c2d967d28ba406c7b494cb315e49dc6008af321aa238c478819d1efe3b8c64482bb256a23dc45d88ed285a5a346f798031f5a3c2ca8884e121263edca03990f259a303c39d8c1718ea46ec9cc551198be312c0cb88e922522cac5a08f5f17ee49c456e8f6d24c2616cb3e945d203649dc452889d11da238c45b88f119124ad445d879119e223dcb5295110eea370ca7c933d2cc24d8caee95252d964c1a7a9d0f711e623b447188b70a5a4ad433a966711d213343c893c911ee0f2c8d188eb2e3a5a949fa8e5b22aa210c3ba8f531d7245cc988905b266263548d554e38f625aa28b3d6891e12534ac0dd09311da22dc33a88e923563edcb9d949d3036187c998847522cd3bf6471852d05764ad47a893c9234623ac0ce8f7f00923b8c1f283e930ca23dcc4288ed109623cc33a9667032e23a4266942d079607d49cf8efd29c6600c7d6940903be3c2cbbf95c52a22138427a909320025a5c7db9790aa23238c29694092efe065c47488a5113a22dc0ce8f7f1dc64ad433a942d0f225a949fa877520b65e748b8883b1e2654447e0950f1e0216c4a4f572db0ca23dcc4288ed1096))))) (q (q (q (ReplayFast.packedGroup 6 0x3abcc3c8f28a5e35f247b692611ed64e8cb3e945d20362cd453488bb1a3244a46788c5f16825a7c60098af24ee541c8568c532cea43a497895dca58b23c447b8f5f11e6468c4759667279244bc47a813511c621342969847127a04fc0a284cd0f224b148d188eb026a2b747b688f111ee3d7c47981432cce4f2489788f5117657bc595926108060ffc66c8d19028204fc0a291291912312c3c88c5f16de5f6c45b921f14b2026404e8f6b14d26424c7592c115e6618459a93a311722d045fb97bb202a5a7ca6492870832552460098af203649dca8394d5215a4d8c6298c7329da5b2c3b282ed279a3bdc91f52c591da52e417c98eb20fa3b9477f8dd1243e6104a87979d2a7e4d248b691b5019a4b14aa298e32f063abc8388e971e523fcc74185890b7640f48aa8e9f1cd94b1647188f5109a4a1cc078e7f258a53bc25d917522c24a4c3d89532abf7622cafd512f91e20c5c202976ea17723d48d188eb03b6238c85d973526625514c7197a0a483162c2c492410c3e43e476e84732a7d4e3ea04938f225d3d7eb3388f30f224f2447b83cb19e2317c8d18b6f11d650b40cb819d033e23a45a08b2b225213347af9865310a23b45fb867524e25cb489286ef2cee1ddc9e3906703b629a4c2e926130b659f4a2e954d07da0fa41f28c8929d2563c8358a59226a4c6487b8fef25fe5bacb9f8d192836312480d9273222e36cc9b78f2b299662bc9b195251e124a0492b8f7124b2495468895e719b6224c84995fd1e4651daaa6d1a311d6065c474912916562d047af8b6f310a2fdc93893c720ce29a4c2e926130b659f4a2e81db11e623b4b9687772cce59dc3779125033a23dc9e4819f30ca19d4a16879119e2317caa691a3278e419c534985d11d6076c479988511da5cb43bb819711d2599cb3b86ef224a067447b93c9033e619433a8bf7285a1e441e58c5f10a2637c18b92ff298234646248c89283e41ac52c88b71172586c87b81f703d63a2caa2889d1f3a4ffc6d996eb206a5bf4200936f181e540c7959612aa9b55346008ed92c1649cc644941f2b1e41ac87b9319062e3fbc97f8d19260660b487b88ed0eee1bbc33a84cd0f224a1cb9a871526694c0e62498af26c65494784928124ae3dc492c92551a22579c66d88932606424c7918f84a22f23dcaa891172e79506e7bf803128354c6647688f51126212c314930321264c649875335a66a4c948ec8f1728f53a2e87b88e9099a55449d297351d164cd486553c791e66214476972d0eee468c475819711d2599cb3b86ef224a44a45958b411ebe2dbc5fb927111ee4f24c328675285a0f2c6788c5f11c62b747b6926130b659f4a2e98df062e3fbc9e383ed07ca5bac83993c7310a23b48d188eb033a238c42888f32e5a1ddc33a819711d250b416382bb059622dc45c94251bbe4c848b4973b26f15096b96912518be468c475819711d244a45958b411ebe2dbcc428bf724e22b747b6926130b659f4a2e819d11ee4f240cf98652cce4f1c7b594cb18023b64b05927311e623b445c88b71efe012415d907d191259dc47198df062e0f94b7583ed1fde21443bb86ef0cea50b46789425260a3a94607962f19b6305ca839675250249ac9b195252bce344492d92551a324504421952127f23c4c7e250739892406c9398c8929d2296445b88b9226a3daca658c01315e4d8ca928f09250241cc6d9936f31da50249cf953114d23dbcaee96cb18a6319ca7f96891a22496c87793cf19c6336c44996fcb1db23dcb3b88e331be3fbc18b88ed10a21bbc892867519e2317ca1293051d4a303cb178cdb182e63b29bcc7270e4a4eea9e3c8f711e6468c47593c930ca6214b96819711d2599cb3b88e331be3fbc18b912916562d047af8b6f17ee49c456e8f6d24c2616cb3e945d11da21443bb86ef224a19d4a1683cb19e2317ca608c49203649cc644941f29d2296489a8f6b29963004c5793632a4a3c2494090731f3a36cc9e39379261659cc9cf953114d25bf47b78cdb2bba6436af396cb321941ce45c88b7189223dc0cb88e92cee238cc6f8fef11da214456e87770dde449433a912916562d04a168cf118be4a1c579913f249e5984aee96cb18a6319ca7f96891a22496c92a90ef1a324f3c4218ce32e06336ca0488932a625bf647688510c525bf47919072a61723b4471885126f250249c78ee120e64c2c30e90f8a98323b43bb86ef0f225302c6fc8ed10a21ddc33a88f531be18a4b7e572da34623ac0ce88f711e25cb447a8317080a498c0ed93c32f0a0aec7bf907d261a00c40fb92ab299e469c16282c928415e16c3291a311d6498cb9688f5032e23a4478906714d2617447b978519b6312c9e488f3310a23b45fb9667099a317c64488bb11d6065c47484052a1606740cf88f7062e4bfc68c912916562d047af8b6f24e24984c2d967d28ba406c9d78fef079633c45799825299662bc93b95072502495c7b8925924aa3444af3952526c631cca7692bf2fae41446078049051254f478f52ffa2824bfa931c8f72e5a23d47f7831719b6312c47891a311d6065c474912916562d047af8b6f310a2fdc938819d2792067c47988ed0cea599c2668791079633c462f88e315ba21447b6926130b659f4a2e901b24c6450490692b507da0f9415d8f7f2dd6322483e98812a424cf48e88f1324e636dca839281263a) (q (ReplayFast.packedGroup 6 0x501cc0e90930c3e45ac902941121423d249478f449c4b238c42681f703ea43dc644971d1fae63549d88e25274e5fdc71494aaa97f40ec89a91232d4a52fc7eb90510b1648147448ebb0b364cacbf44ebb91ea238c4268fe5274e1a5441d916a9dcf23b4c758ee71d76468c5b788eb03ea29a4c2e81ef15ba3da4c318ed130b659f45fc945d203623b4bfd946911ea238c42688bb0a5a33640f581f721ee13343c888f7079633c462f940903be5914a1e8b2b223a2cd42c5969f315e49dca83923709c6501cc0e90931d3e595c8b58c53246242b40228d19049e3c6a91bcbf911da51a40fb81f521ee317cb8e91231fae63543598f1b27623894bfb824f1a3250e275dd03b226a4554b8e8e5b2d4a3aec35988b7246e1e24944928b1e8a38ec7a5512f91d22d0c0f7984d2b5610746ed94b5261a5bc4a2c8d1920fa05140a0945b11c62b747e38079243e61047bf8f6b1eda29a4595912f2f82515c59a88f519b259f45a598470a5a638c426979d28da41c475793491b9a45d4a5794551e523a5cadd96f315e64514b358ff32a92435452c901b238a49ccaee950718063de4c1e8701215a314cb6594330d2e2fe4c6c583d8e921d2c43e86b1307a42b27a6ce9117ee3d32714c8431a315f1e47188f311e24ae495a96671ebe23dc18b97bb301e468c47582bd0576516ca5a81ef099a5d4c78593c907965feca34919f06de5f1c56e8e292cce23cc47892b9256a3d7c47b83172f76603c8d188eb057a0aeca2d94b503de1334ba98f0b27920f2cbfd9469233e0dbcb3981f706d6484c1f38b6f03ea29a4c2e8add1ed23b44c2d967d30c6238c5a090f722523224625879118be0d14296884d067e369483e98eb1db6487cc418bf71dc661fc595927b2c8a5174c0e8d19166a296480d8c0f2d3e3dbc939939918024b12714ca5919b6599c47988f125724ad47af88f7062e5eecc0791a311d60af415d945b296a07bc26697531e164f241e597fb28d2467c1b7967303d607dc1b592131c52503c1f38b6f03ea29a4c2e8f691da2616cb3e9863168243dc4ab91291912312c6788c5f248a5a7caa4901b299a23dc7f78cf116de23ac93d8b2b24e63dbca8395dd2502300c7bc94ab26c63464a9297f93219533681d9135299a41f48918c0f239e2bcc82898b316560cf48738f7324ee3beca1995072a065fdc629961518ce3464a7f97f919c62fdc9e78f4ca58b5774b6552b9a572336447a9129234623ac7af92c5296a07bc5a081f514d261747ba90f72cce13346448c4b11e223cc3c893c911ee0f2c6788c5f16de22ec595915b24c24ebc87a985b226a027c04e967d1cb6448c9608af324ce5eecc129051166a05fcb4f964f2f1a552480d92732a0e4a049208cf111ee054c0a78da531d643fc5fb8d191e05490656f90d52cc257746018f7929564d8c68c95252fce579cb658d1118a6496c6339240a2b723c447b8f5f11e64ae447a88bb1656611c66c91a311d64b14a5a81f514d261740f790f72cce13346448c4b0f224f241e58cf118be2dbc4718add1ed23b44c31985b2cfa14b44268b352d3e552480d915b0e061bfc87c96ff2b7240ec89a809f013a5c7489192c12f764054ba990511d6a238c47a852d109a13343c896ff11ee433c9988f930b124e84b24847322e63a247708f492c0215048588f4a9d6b23b45fc98eb315e3b9c93b94bd2a0e518c727965722e6314c744819118ce4514b2794fd1e9e3a449408eb4a2b7238c95c88f5109a14b447988bb11ee3d7cc2391a311d64b14a5a81f503de43dcb3384cd11e21e449e4915b11da368ca5c8de9257233646448c5f1896468c5b788eb1ebe4b14a5a81ef03ea29a4c2e8add1ed23b44c2d967d30c623c447b88f311ea22ec5958b352d3e552480d915b17f262bc93b9507180223b4471884d0a5a611c5a090f72cce133489487912812543cb2290bb0b1639fcaa297bb31c60c9c75790711a3242b4629923d28c66364b248af31d42622c7f94e7f91ea543c42684cd2ea64a1cc0797fb1cfe3b84b7d8e891d3e43e4bce4de9a07644d404e907d2e3a4b047738de92f765d04ba997fb297e5bec7448e9f0b1643e476e8e4f22e5490674890ee9d6b579c68890ef24b5433e47a8625219e458475a95ceab73238c87c88f5109a14b4a04953f27e2592484995b8a2b7238c95c88f5109a23dc7af9847234623ac96294b503ea07bc87b9667099a23c4479879122b6238c47a884d0a5a468c47581f521ee5024b2292412175456e81d9135013e0274b5292c12f765d4c7eb94bf2df63a242c5932b8d2a4caa95cd1a311d63d7c96294b503d607dc0f79667099a23c44798791279223dc1e58317080a4ae4bdd915b082a5d4c380858d27b63c2cb9a94691dd6467c9ae836b281d4b16b3384cd1912312c4788f5f11e61e4447b93c923462dbc4758143028a04d409f893d11c62b7489788f519b2611c296884d16564b1437f8dd1234623ac09a8add1eda23c447b8f5f11e6050cb3393c9225e23d445d8b2b24c2336468c8141027e05148948c8918961e4462f8b6f2fb6487c52c8099013a3dac534990931d62bccc308b3527462d04b4f94c917ee4354aa48c01315e406c93b9507215a314cb6595dd2cc257ec8e24dd191da2fe489594b905f263ac83e8eff1ba2487cc20979d2a7e4d248b691b5019a4bc420e98e32f06) (ReplayFast.packedGroup 6 0x7dc894912518be487cc418b2b03be3dbca8195dd18063b64b719273257244a452c8add16563dbcaee88e30dde4a1c89f8c89224a33c462f87772b1e5aacb81958b1086303ca198af31a3258849358c5526c6319ca9294ff1e125a24a6990e0a57323b45fc8da32ff243a468c967524d64d8ca928f092e16312495c871b0e3256f48e7570b91ee3fbc8928cf118be314c63394ff2d123d7468892551176496a9c5c7b127154ea647b8119239e0d049d454e3a25e23ccb339677099a1bbc8928f5f0f224f2447b8cf118be468c5b788eb0286051409a813f127a050468c88e315ba3db4a7191a311d604d44718141127a04fc0a2912f11e6599cb3b86ef1ebe1e449e488f707960c5c95c970b309a046c20e99091f76444483e8f8d28d20dcc90f98412ff640f48c2889d114a5dac2dc85c30ea61d446ea938f243a4eec0d985210e1a1c4c8af96a923fe22dc416883120ba4d147328e6123fa3cdcaf1570bacce23dc4798f5f225e468c475813f0282050c95c8c49062e04d456e8f6d11c6346489486ef224a1e449e483cb18be2dbc5a0970b2a8a228444e88a52fde36ccb75936f165632249308a5930b63dacb3e9863166a5a7caa4901b24e6559489a809920fa53a4b528a69046a23b45fc87730ef23dbc830912b315e3004a7c95dd068643a45798cdb2cea437cb0a5565a25e449462f966711ee23cc7af91a311d604fc0a08143257231245b7813515ba3db4b8588a12a8a2cac930985b2cfa0c5c7b59863166a5a7caa4901b24e632247c68fef11c6346449e814519e2487cc20941517f262bc9b195251e124a0492b8f7124b2495468895e72d12336ca7f95652f3a319c62991152cad538e47a8cd931be22ec6448f6b1da2538c44e88a52e4a44d404c809d29d25a94c8498eb17f21dcc3bc985b30c63124a7c967d2506517457993632036493ca9292732cc6579ca83969f250a534c92b8c531ee2595c92c9047298d5c9647188f5109a14b444984cd234623ac90f98412e4a5594b1987b10f665aa4386871d0e965c4c8b054e391c623d4426852d112659dc3778791234623ac9d29287301e1d44a71913520fa5a9477487790e1254348b096ed0f6653bcb7c85fd1172605aa71c8e3234623ac90f984129c5605ec0b8f98ac2b541cb0a541591c61334377879110a21ddcac797032b82505430e97d12c9214847fe570bacce23dc4798f5f225e468c475813f0282050c95c8c491fde04d456e8f6d11c6346449e81450dde44946788c5f16de4a1cc07913f19125f1c5fc8f6b2f923b44c2d967d28ba406c939970b013255e494193632a4a3c2494092571ee2496492a8d112d1253fc6338c5316563822b85d12518be468c4758145026a24f40a186ef250e5f1c5fc97c916de2b747b68f6b1da2616cb3e945d203649cc644980f0f224e944718d19243e61045958b352d3e62bc9b195251e124a04a718cdb2bce3444ab8970a9c1329a45fc8b4122522cd4b4f8c012cae3824c6c528394d23db4768985b2cfa62bcb4f92832cc5538e47188932aca14b44268ffd0e1a1c4ca77858929c61f4abe3c8e30dde53a4b81913530815c0e4718851116e22e4b8152b9862e3dfc202976ea25f3d7cb3388f30f2223dc9e48c5f23462dbc47588f1189632248978c89189623c47af966711e61e449e488f7079633c462f91a316de23ac89484cd25724ad415e82bb28b652d487b81ef03ea07dc0f58b4114d261747ba97c7275e43d4b42913524520cb408c91cf2e3a396c47a8cd916565eec88e92612ea65fec7eb858d30b6635435993b1202a59f4579817f0302053c0a68c0f082a499cc12978d15be5b04b158b3521aa5b3ca81901b2d3e598493998b32bba2964a8394332956314c68c8c672fce3d32be3d7c719b223d48d18b6f11d63d7c47892b9057a0aeca2d94b503de07d4534985d15ba3da4768985b2cfa618c5a081f72252322462588f311ee4f2462f966711763b9c44e88a52f760cb4193907d31d6346490f8bf71656077c45b945d166a406cb4f8a59180262bc93b9507215a535462993632d9631cc63a95dd05de3bdc7b74ee7af8e23d4471884d11e622ec2968cd923462dbc4758f5f11e24ae415e82bb28b652d40f781f514d2617456e8f691da2616cb3e9863168243dc95a9667099a44a46448c4b0f2223dc9e48c5f1dce0cb419392c120fa63ac68c8ee331062fdc595964528ba2cd4c0e901b2d3e303c52c8c01315e305c93b937f2e1d3b9e7af9667234623ac47892b9057a0aeca2d94b503de1334ba98f0b279223dc1e588f3256a5feca34919f301e4a1cbe388bb03ea43dc6448c4b0f22405420a8ee7234623aca5a81ef099a5d4c47a88e30a5a07d487b879111ee0f2ca5f9287234623aca5a81ef099a5d4c47a88e3109a22ec2968cd916de07d4534985d15ba3da4768985b2cfa618c87b8c890f2223dc1e58cf118be50240ef96451656447459a858b0b125a7caa4901b1c4a468c5b788eb03de07d4534985d15ba3da4768985b2cfa618c5958b352d3e552480d90f7099a23d4471884d0f2214b4a049645223a16242c581df14b25feca34980f117607ac0fb9129191223dc1e58c5f287a3f942719407303a424c30f8c0f22d662cc902923124ee4514b3580451ec63c6cc4e824f1a313f96b528fd70d323f92712cbf7315e49dca838e2509c6))) (q (ReplayFast.packedGroup 6 0x49dc9b18c892a4a3c2494092571ee2496492a8d112bce5a2466c94ff22c6101410e8c672ede524c629942d28663c3caee984f2cc2573cacd86410fe65a9a76ecedd2792468c47588f32cce3d7c47188e928065da4a0382bb1b5a36ac29687a910a2229c266879104320934c0990f703ea448c72d97ed0e0643e4c0a903b1e2611cca588ee92a2540ee81d946d285a552c98d859d31ad604e12688a711d63eccc0988eb296a3ecc1f098152efa509ac09d81330293b7676e87030b1654d480e980f2d523c3c9288eb71dc23ecc23a9171a81245c4bbf905d1fba3c2cab15813a6ae5bdabf6c8e9114e5fb4a1858cd91c6468c47588f111e6262c45d94dd1ebe63340f781972b561074be298132056376c969831702823dfc47a9847216614b442687df22e9633647193c9234623ac47888f311765374b3387911ebe23a426688a7319a238c7af88e92806229cb3384cd27920f2c8d188eb11e622e445b885122763b8c0248141297a4144c069059203a5aa43fd87e50fea592475b94312ac6483c82d98cf225d44ee47188511ebe23a4a0188a72cce13349e491a311d623c4479898b117222dc45d94dd0f2244ec47188511ebe23a4a0188a72cce13349e491a311d623cc45c88b729ba1e44bb4852d280e538ca5c8e712ed21ea442888e92806229c266898b0f22468c4758143028a37343fa87f727b25bdca5e8769302a5be4755921f26626132738cedd0e06162ca1395351ce25bdcc0796a924a23c3c75b87fb1f663b84ab1920f28124b9c82e8475314e5cec8ef513b91ea44ec97b88f1080a3d7c47488a72cce13348d188eb11e6050c0a2813f127a3dfcc1f97ab285a08747879493309e573c3f687f52b7d4bde97b90f703ea50c429b87fb1fce52f43b4876f2c025d0a97bd2f711e223d42028317079623ac6ed94b51f663dfc78f81df200e586c10e835b08320d5ca498dc5221641a4710940f25d237b2c66c8ed1b460be4a5c913b1e3e23d43d4852d109a6334ba987fb0fce4f648ba8705308d633647a852d234623ac0a1813f28b637347bf806d0fbe5e0a89dc8f1080a3d7c47488a72cce13349e491a311d623cc3c894b922763c7cbd59753256a3f9a76ed6671ebe238c47494032ed2501c2968851114e262ca6e91a311d6605476e903b1f9a54c4a169251319a4b2c3b49742b09b50b490754e391c614b47af976910a223a44539667234623ac78f921f302a3b94381858b28b64944a5a4f5fa9ba3d7a897c6030c1224127afd66711e61e4447b93c9234623ac7af912f0dde538c47481ef309a376ca5a930d2de25164a2d907d11c63f1c7728dd5243e61047658f5f234623ac9e494e311d261340f78ddb20fa487c47b96f1296a516c6ea8fc728b2107408d912f2cce23cc3c883cb062e4434ae18fbb1f1a3baca3495511fa221f43a98f9928aa4dc2765c8f511263b2c426938b274a3e84969971b096617d4b794fa191ea224c471884d27163e84bc787af2a5a436a9d2c8f5112655449d294692e364b4cab354e3a34623ac7af94e3296a07d40f790f72cce1334479912f0dde1e447f788f51126637c87a91352d4a3f5cc6f93c911ee599c479912f0dde538c7af91a321ea44d4a7488ed31ca3464475809f013a4b043c896a51c2231245fc97c90ef21334a5a90f703ea45549d78fef11ea22ec66c8c8903de44946788b6f114a48e459595b89faf5d4c9438fd70e123a3474391fb291e4582adcca6930ba317c930985b2cfa517480d92732a0e4a0492b8f7124b2495468895e72a4a4d8cc57969f166a2bccc1258df91e63fbc47a88bb225e224c66c96671912468c4758f5f29c652d40fa8a6930ba07bc87b9677099a1bbc892879119e223dc9e48c5f16de238c56e98df0a5a21347b48da31da2618cc2d967d271656e489a809d29d25a948aa92c117f21dcc3bc8e1128ba312480d92732a0e5bec44e88a529f248e4941928126c65494af38d1124b643bc6868cf919c653fc6338c53165629a47b48b351c125a7cbde9656adf713343778791250e5bec7eb55b9a34623acadc921eadf71c24b7d538ba71623d27f7d4e311e644bc3778f5f2cce1e4447b93c9234623ac7f790f5245244d404e907d29d25a944768f3d00723f0c10d92ba9fdf23dc18b912f2cce296464491a311d63d7ca7194b503ea29a4c2e81ef168207ac0fb912911e61bbc89293c90796317c5b788e315ba3da4768986330b659f47f795451b665dacbdd97ef1f1a5bac9b78c4908020ff49d48b2b248a540c7b7969f2bba5524601901b1ef249cc9b195251e125fe4c41913520fa53a411a8e051bfe23b4830943d0676443abfccc49191223dcbfc88e32cee1bbca0a883b21f2187478e873b2b815fe64768bf92ff243a468c96752e153fbe8d18b6f11d63d7ca7194b503de07d4534985d15ba3da4768985b2cfa618c47b8fef225e599c52c8c8921ee133447986ef224a1e449e483cb19e2317cba99551250e3c2ca34919f06de0dc49b792452d3e5524909913529d25c74b528e5b11da2fe4359905f26a65fe46008c0f247a406c68c927328724e6466d5213a3462dbc4758f5f29c652d40f781f514d2617456e8f691da2616cb3e9863225e599c52c88f7099a5d4c78593c9079623cc3c8955128d2467c1b8836f26de4914b4f9549062e484c20a86ef250e238c6448b4103d6) (q (ReplayFast.packedGroup 6 0x540e47a8cdb316a6474ae18f6b17ee29a420d841730c24e8c86a95032cfa4ca493798b31802406c93b9363182e49f4b3a8c5318ce3d3c8708c8929fd61d64768bf9316a5f2447a8cd920da61d4296884d212e5e749a4916d15e662a4bb9880d0fb21f6c96394af09866064ae7967d19123fa4a1c94352b76560c5a554e3832e537447197c511e6262cb5b900303be3dfc45c88b711761e4426688a72806538c47a98750a5a2134a9f979d27b2238c4289403099a53740cb96b71efe262c45d87910a5a5da4c0a9349280e3b94381858b2a6a454c96393f52ad65e0a9ecd3491e265dcc3ed880b258e4f64ae78e9d1fd252f43b786031c9e141abb9c8ed05f223d48ba916b2f065dccc3b92eb00da3704c38917aa9c75accae181a51dfd3dd6c668cef15ba3db447193c9234623ac47988bb29ba599c6258f5f18be2dbc4748b4122521334453940315e63dd4a718ee3009205046d1960d297a23b45fb8c0f20b2603c938940731a6592478790771dc23dac927926f2b363b44b31901b30b65a7ca6498af180249dc60b967518a6319ca7e94ed11c611d442896672792468c47588f311d23d7c82c9403114e133445c88b70a5a4944b548fb30eea45c2a76ccdb24fa3224a9294ed11c611d442883c310865e1c82854ed9a3253b2a71cf5f11c623a4a0188a72cce1334c668cef15ba3db49e491a311d623c4479898b29ba2dbca7188ed1f9623c4a7188ed05f23d7c47188e92806229cc668cef2792468c47588f31316599c0a18145027e24f47bf98b704320934a2798bb11da093447882f90432513c6258bf92f922dbc56e8f6d29ba2cac930985b2cfa517480d8d192256238c474940311e6262c45b88bb18be41b43d4852d109a3734b499003181e5724b6b92772fe223b412688f104323ba45fc97c911d2229c2668add11c653744798c4b18be50b478791c719b2603438196f919124514c149438b01b50b447488a7099a603480e93570fe60f84a18956329261d7c89757f1b0824d24bc693632d4e336493e928124ae3dc492c92551a22579c6449524b17723d4c5d83232fe259fc8e358b791e2468c475813f1efe24f40a2814329c623b417c8f5f11d2229cb3384cd11c64f24479898b117222dca6e8f1f316e516c90f96b7308223d4036979d200651b4296884d1b9a5e0c73187db258e1f74ae7901128613f2e6d688f50f523f2ca16819d033e3c7c7878f7f1f862cac774821924c2616cb3e96f721f25be476e94091f9a54c4aa5969b0b3a5e82a76d0e129fe31cca76900eaf0f5e1c2c2897322e55bdea1396f72efa0f849ab4edd989623b45fc97c928ba406c475819d033e3f0c47882f91e3e0864a278f7f285a238c47a884d0a5a1ea48368cd9099a2b7447988bb29ba317c9a4978d24e63b743818c892a0e4a047b594cb315e4d8ca9295e71a22496c92a90ef1a323a4483d8c6730024ed276ec4cd301a40749ab905307c2524a7e5c84d11d2500c2668791234623ac90f94b51f9607d46d587030dfe52f487c93f12a7d5a9e20283232edd471e12688f104323ba417c84cd238e628c1918fc126ae509cb5395cea023180c7f454e39ebe238c4749403114e599c26693c9234623ac47888f313161e4442894e311ea101480888f129c623d420288e310a23d7c4749403114e599c26691a311d623cc4c588b9116e050c0a2813f127a3dfc76e955f1dd20c8c10e94072ede524ca168f0f309e4074ae794bd0ed25d0ca1587eb0fe656faaafc8e311d2538c47a91a311d6051409f893d11e23dfc76e8c8918962b747b694dd16564984c2d8b4122523dd45b7967d24ce2fdca2e901b028634642028cdb10a23d7ca0188a72cce1334c668cef279223cc4c588bb18be3c7ca2d921f2ede5adc7728eff00da557cadf9003181e525437f94bd0ed25be423990fd1d1e524c6eb90532b9e1f6c7b58d07166a5a7cbeb549591d2229c26688b9116e603482c901d2d521fcca4a976d286140466d690111dd20aec191821d280e5dbca16912321ee07d4aa58dab1cb65ed4a5e87691d55448e47484cd114e3c3ca4988eb11e6238ca01940710a2262c45c88b722461c0ca5e876921f25d3cba1984f2102604a891d49311c621444c588b9116e1e4480e93f5309e48048a990f8a0233d7c4749403114e599c26691a311d623cc4c588bb29ba1e4478f94b52ea63f2c0fa85371b561bfca5e87690ede5d0cb0087f30e061c1487c87eb202256fac09d42b2b9e529c3f587f3108936ae47484cd0f2236aa6d6c8f1080a3d7c4749403114e599c26693c911e6262c17c82271b5a3ba415d8323049a471cbb79357285a5bdcae78f0f21f25a9a6d6c8f1080a599c47484cd29ba4f248d188eb11e61e447af8f1f316e52d47e5832503ea5dbc95a8daaad4f5be48294daba0b2501cbf64edd91e2101447188511ebe23a44539667099a4f248d188eb11e622e445b82f9316e089c8e38323049a4d5cbb795cf285a3c3cc2754e391c621447af88e92806229cb3384cd2792468c47588f111e622e445b94dd0a5a538cbb494071dba23c48d188eb11e65374a7182bb1b56238c7af87a920da2144b338af311d2229c2669129168263346778add1eda262c45c88b71176312c62f8b6f0286051449e8d191b9a400cc9197fd181e2cac7b5924f24c2618c59a93a32d3e5324aa498b32036) (ReplayFast.packedGroup 6 0x29a47b48ed129ba3dd40f78ddb11e23d7c04f81972d6e238cad588f31316249c8ab81452006599c45d809d2ad623d442688b711725c8c57990d514b24a5c88d926516de59f493390972c56406c6078cd9203233bc6449129165641b468c8add11c6317cc3694412ee23ccac59cb432e0e62cc93b95072502495c7b8925924aa3444af3952526c65dc49a498a4acdf23b45fc82f91f860864be4966f1656513c9d1967d2d26447c52c94409e6756ec9398f329eeb468c47598cd013a027c47194dd11e23d7c9e49667256a3dd447698a311ea468c475966727923d7c47198cd013e027447894dd256a3dd447698a305f223a4a0188a7099a02644799135117222dc3c887a90a5a2134a2d855f297a4164b5297ed250e43e4b248eb70c06454c8059782a8b74f248d188eb11e223cc45c8f5f0f52238c296884d116e3dd447682f9319a599ca6e92b5013e0274c51966f20da33645fc8b6f15ba3db404c8a691ed23b44c2d967d11d2500c45384cd30c632244939135131622ec3c88c4b18be516c9e491a311d623c447988b91ebe1ea4471852d109a22dc7ba88ed05f26334b3394dd256a027c04e98a32cde41b466c8c4b16de2b747b6809914d23da4c318ed130b659f45fc945d20362bcc4749403114e44a45a08c89131622ec62f819d1e3e532cc758fc316563ba410c98af180233bcb7b944f24ee5be4bc6950726c64a0452c95251ede579caee8d1121d2496cb0890ef18a6319c748545ba8b652e410c824d19de513c5958b352d3e5a4c0a1907b22ae5d4cb5d935721ee14dc40696011f29516e66c8c4b23462dbc56e8f6d14d23da4c318ed130b659f45fc945d20364f24476912b2cce3d7c57990d511d2229c26688eb11e61e4462f945b2d1a5d4c87b85372dfe5fb48a294bd24e6518ca838c0f14b2572494b96d72d3e4d8cb2b952518a652a463394ff19c63d54688925b24aa43bc68c8d0d2a5633e48468cef0fce45d2b49c8e30a5a41b468c9693200659c2c51c8e92806229c26688f111e6262c202916331465dbc7e0942d1e3e509c7878ee921f2471a7bac8f129ba633495a8f5f11c623a4a0188a72cce13348d188eb013a249c04f93c911e644d44c587911eea5f147af91a311d623ccbb488e30a5a214447498cd013244d4b338ed50abe43e4b2492ce9dab599c9e48f5f234623ac47988e3319a5f14a5387a910a2448429688e92806229c266809914d2322404e8927226a262c45c88b7117653743c88ed511c614b452c8cd91ebe41b456e966715e643548d18b6f1eda3da4768985b2cfa618c5a088e9279223ac4798c4b18be050ca2d8d19324637348018c0f2c565c8c80d92972d3e62cc93b95072f46541c6258add1eda3da4768985b2cfa62cc471852d14b223a48948b4111e244aca5c8cef16564a04c7f92ed24ae314cbb88f7118ce4d8c9a157a397ee300460b961118a6319ca7e95252952495c7b8925924aa3444af38cef2f46611a76ad1572ea643dc29b96ff2fda4554770969b297a142c76a84732aae166ca364f7591ea10148b1976f285a067478f81c91e1e3ba410e8f752f9e5e54a4994830abe43e4a5e915327ea46f2a41c8e9099a229c78788512806262ca4187030ed252f4ba796f92e8642048299812a56b599c47484cd234623ac04e8927013223cc89a87911ebe4ad415d97ed28b64802c23d8472aad529e3d4885122425da429688e92806229c26691a311d6026489a898b285a072c0e492cf21f2529a967c7a911d213344c588b90f221c0c8a996a527ea5fb4bc18603259d529e474974f2df24204998920f1e16529c8bb9694af8b599c47484cd234623acc66809d124e027c04c93c911e223cc89a88e329ba1e447af97c5027e072ca2d8f7f2d4d5f16a1592b505765fb4900d0f72d1950ae04f809d22c623c420288f32ed223a4a0188a7099a44d44c587912ede50b40ce8f1f03923c3c10e94931eea50ac2af90f9297a454c9fa9200a85723a426688a71e1e5da4a01898b29061c0c3b494bd2e9e5be4ba1908120a650acae794a70fe65a52a41c4cd0f225a94943948320a6454cb7c4f7591e208747e191c72dee43e2c66cadd1eda238c9e491a311d623c4479898b117222dc45d94dd2cce312c7af8c5f16de63346778f7503de065cad597c520564bcc6ed921f308234640a08b2b1efe077cb5b92612006538c5a19875234623acb3393c91ebe23c47ba81972b56537481592f303de376c90f88e330820504a7197c511e6262cb5b900315ba3db4595926103be3dfc68c98cd19de22e445b88bb1896317c5b788512ffa648c4228c0f15e6540c7af91a311d6065cad59923181e07bcbfe8b4315ba3db4a6e8b2b24c2346447198411896317c5b7906d0a5a4d247b5924f30c22cd49d196e9265258acc59901b24ee4d8c93e91a311d607bca6e88e3032e61042969349243e54fc815814111e2376c7bf8b2b2b56599c4798c4b1ebe2dbcc5a869719b25c8c890970122d643c477087d90fb6130cae78c89309e61b4a49948114d149f65fb8c01182e49f48d188eb2056050447881ef1bb63dfc595819725e656ac6258f5f18be1014b598fa5323a570c77f806d26c20cdc5348c890836105c0d191cb24022d5ca0794f7324949f666c912124fa52bc94092571ee2496492a8d112bce3d3c6338c53286659d4aee8db93111)))) (q (q (ReplayFast.packedGroup 6 0x1c0c37f90f92b9e494cc25566395be4354b31969f315e49dc87a9135013a3224a83955522ae5d4c87b85370a725fb472d94bd228a518c9b196572a4a314ca548c6729fe338c7aa8d1124b649549298d18aaab468c4758c89013a3d7c9e492bd11ea41b466c88ed05f2076ca2488e9114e599c266813518be50b40ce81c91e1e49e468c9554a1eb3d7c47a87a905f2468c47593c91b46076ca2488e9114e599c266813520ce23cc3c890f52a6243cca1694311dd2086429c949d2eea396c96555cf9cb61fcc3ee95cf2c023f4c8b552cb91ea23a445384cd25965a6c963864122d63ab4ae754b991e24af447a884d11d2500c3d4906d19b223b417c8bf916de29a4c2e8ed130b659f4c3188a7099a23ac0ed88f3131653746258c5f21ea54c4879942d299636ac7748219049a52e4787870325ca33bc87c96f92d7e322468c98509b5b599c8d194dd319a23ac0ed944911d2133409a906711e223cc45c88b70f223d7c6d696e523462dbca6e98cd11d6076ca2493af20ce29a4c2e96671ebe2bccc128dad15be4354b31969f11d2229c2669129168204d49e488f3131622e445b87911896317c83687a910965da489a809f013a32249e18cd922425c746d68f5f20da4f248d188eb11e223cc45b88b913166334425976927863364644809d18962dbca6e81db2892419c534985d275e599c57998251da2616cb3e986315be4354b31969f2a92406c47488a7099a44a45a081351176317ca16819d03923c3c59596612bba300c7bc92772a0e462c4218d192aaa5b2c6298c6729fa5494a5492571ee2496492a8d112bce44dc6778ce3079653fc86c96812679462e6d68f5f20da4f248d188eb11e223cc45b88b9131663344259769278633646448c5f18962dbca6e81db2892419c534985d275e599c57998251da2616cb3e986315be4354b31969f2a92406c474912916822cacb3095dd18063de493b95070f52448426688a7285a3c3cb35809f1e3e07240ce92b5013a44d409a88bb2316623c8d188eb03b651244748f5f2316599c26688a7285a3c3c0ce906d026a4f244798c5f00720be47e1821931d64634b7b8cef2f7e415c94093632612549477095e71dda34447be925b296660ec92a588fad96314c63394fd2a4a52a4c4794bd26124cc48a28ee1241e53fc7768f0b19c63f747aa92bf1a2208bc10a925b24aa34648a09528b11f33648368c8918be29a4c2e8af3304a3b44c2d967d30c64354b31969f2a92406c474912916825984aee8c031ef249dca8396cb18a6319ca7e952529522fdc3d484cd0f22623cb5297ed181e1dd43018a592016437cc63929b184a5d7c79792a2ae3b455cba990f72e3a14dc29c97ed1cb64554b3594bd266245147708e810a163954a3196010a12296496c8c0f0fe61fec7b98f612d2a33bca1992f5078641ec62998d52dde2cac633817f1e995b9647a84052dca419489a809f013a4ad49e191631a0a341c8f796912ede206472d93f31e6a3c7c897821d0eea47743af9492a0cb23c42028f5f2346537447581db289223a44539667099a04d483388f30f2243d48329531285a50c4aa585391b561c143b794bd1cb63b8c99890f30c820874ae7876129255556c75918d19de5552951cce325463d547b3cd131ecd4f0e8d188eb191223c4a6e98cd03b6512495a809d013e312c5b7906714d261749d796671ebe2bccc128ed130b659f4c318adf21aa598cb4f9549203623a445384cd22522d0409a93c911e622ec62f84052786458c7ff976f165650b40ce8f1f2cc23c3c97f821d2bba3464bca949318064b7c7bc817b24ee5efc9b195251e125a240be818102f623c420c98972aa6609cb7a568999de4a0492b8f7124b24954688968929fe319c62996cb05f20ebc7e1967b29655da67af97692346537447581db289223a44539667099a04d4833879121ea54c4a169431259214e4b9d949d1b56396c3b494bd26624fc431286a69b5b468ca6e98cd11d6076ca24813511e23d7c9e496671b5a21447af91a329ba633447581db289223a4a0188a72cce133409a9067279223c4479898b117222dc45d87910f5214b4bb4949d2c4e027c04e92b52856529c89091572ea643dc29b97ed1cb63b84381960121f21fcc3f1984b2a56555ab13d1a311d604d4a6e81db1ebe5da4a4e944911d2229cb3384cd20ce1e4487a90652a6250b4bf68e5b2a965a6cb1387692e76189423986a69b5b23d46d692b5013a23d404f916311e223cc89a840511d2500c45384cd31465dbca1681c91e3e3c3c774821d234e524ca418df327c2157ca5e901c9b5b3d7c8d194dd319a23ac0ed944911d2500c4539667099a04d483388f3131643d4a98942d1b563c3c96587690ede52f47718dad2e8554ae846952ab19b4f248d188eb11e223cc4c588b9116e22eca6e8c4b1ebe317cb338b6f11c62b747b698cd0132027c493809d191229a47b48ed11eea07bc0cb95ab2032376cb5b915719de41f47bf956b028a23d466c852d109a2bcc86a966f234623acc66809914d22b7447188f11eea23cc45d94dd013a027c0f78ddb2ad623d442681972b56262c7af892722ae051457990d5212e303c296906d2d6e400c66c901919de34647b68f691da2499464488b9116e312c62f966716de5c8c52c9297223659f4933962b203662cc6258add1eda468c47598cd0132) (q (ReplayFast.packedGroup 6 0x5b8cb308c012cae49ccaee95f92d0e4d8c62a952518ce3c24a7f90e111265bccc9387270fa54d7e42688f511da44ac7e1956b18925b5c9af9148a52b23d487094ff18ce4a54629526f96de2b747b58f6d28ae59f4377964711c6322468c88eb032e23b45fc97c9224a317cb5494072df21dcc84290252ae25a2ca1c9295a52a3122753c8e30dde1e44b5496f90ee61de49d58527117245bc2bc857b1df13cee8d188eb248e065c0f794b5026a2b74ad598cd2cce29647b58c891eda238c0a28ddb30c623b447986ef0f2234645fc97c9279244ac8928f5f18be2dbc79d901d1d4e303c9378ee51c7238f4a0185211686515cb3e95c92dc649ccb8d913501320274b528a691f861de4385870920be58d4b6b93632a4a55e478495ad1bc6218c42f982aae373d7c8d188eb248e065c77287b91c7a07bca5a813511c6633447986ef2cce591cc20971b234623ac92381972b563d7c0f794b5026a238c772940316862b74c6696671ed62cac59a8b4b3082449462f93c930c623b48958bf92f9223cc3778f3b181e49bc5b78f6d28ae59f4ae496e324e61ee471c901d0eb232240a28ddb1a32368cb35959d26f656ecab78c012cae57e49b195251e12560442690e129fe319cb508c52acd7468c4759247032e3d7c0f794b5026a238c772940316862b74c6696671ed62cacc20986317f223cc3778f3b181e2dbc7b694572cfa5724290901d0ea21e447538145275659ac9a4884d109e211ca0f571b91ea224cb8d56a198923dfcab582f900da5a82b45d5bb117258daa0fd8cd224a317c9e4986311da44ac5fc97c9181e49bcb7192731912336ca8391a311d6491c0cb81ef296a04d456e95ab14b23dac59a8b4b1bb623cc68c8da316de507c45c96372b763004b2b95f926c65494870968b29fe29a46338f63238a5c52772d86311da2fe4be493c9225663348d1924711e61bbc7af8f3b181e49bcb3387911d4e4074475819703de52d409a8add2b5629647b58c891eda238c0a28ddb1a32449462f8b6f2d521c2c384905f0e1a58d480d9273280e3b9497d96771f8616545a194572cfa5724b6b93632a4a3c24936809914d256b490b89730b2e2d645958b35169656ecb2b8c5318ce53fc87087a92b7e39bc3e9521798be449468c88e315ba322452c86ef1e761e4475395ad203a560456e88e3224a317c9d5966b248a2d2c9df9149269149b6471912518be2dbcc208b2b166a2d2c9df909f229245bc9a4926cab5b4f9c8a498592b5a2d2a936ce952755452642693e721c26164a7f97d32292319a9dfc52d31364384add93bea80f1bbcb54870b11c61c24b1a8f3d280e1d443aa88ed11d649b429388b9242e027483e8fc30436480c2fe8fab268e217c409857b22e647f47899526a407238c29387510eaa56049f3934723663ee4901521791c6149c386870b0ea21d54c20909f2b0217b49a352039e26480a84ac8e32a8a227cbea9095242e23d484692d30a5a2134b9756f9a2be5be2ac0c8e30a4e45bc45b88b90af660aa923d4dd319a449462f93c930c623b48958bf92f923d7cb3388e9248e303c93791a316de56048338a6930ba2bcc9d798251da2616cb3e95c92dc649cc47581db026a229c266912916823c3c47987910dde5124b3b928711764eacb1c95310ea243e4b358e5b15be180c30490d52b2a3224b528b2b2cae300452c877920be57e4925961f18a64d8c633952529fe3c247ae8ce51eaa51847b35581a9ba56044718f5f11d2229cb3384cd319a23cc3c886ef289259dc78793ab21f3500c8af90f92df13c3e47485371e1e50b4ba95581a34623acc668f5f2cce23cc47188e92806051445384cd0f221bbca249677250e457c3aa87512df2560429b85272862180c3049347116e60ac409857b2cc9618e8d188eb30c607bc0cb94dd296a04d456e8f6d234623acc3181972b56238c4288f5f319a557485c81ef224a317cb338b6f028a04fc0a088f30f221bbcb23877729ba22ecbe88b4319125aa4ac796a52f8e38f43dc8a592aea44d480e8f6b181e61047e384f109d65f04a2b8af316564fec5348a812cfa60e47b797072c56336cb5696d9180650ccb0595f924e64d8ca839525260a4a567bf92952ad55f4637788e32172500cbe8530596562b747b788eb03de238c0cb98411892214468c912516de2bccb56943318a6319ca7f90e110fe4c14b90586391e663347af90b9234623acc3181db026a23a44539667099a1bbca9894e8b0c7238c7af88e92806633485c966711e61bbcbe8553191d244d4a0395310a7250c2737c7d91cdd512637f9058b19b599c9e491a311d623c4479879118963d7c62f8b6f29ba22ecc6693af20ce04d40ed8a692892617447484cd114e2bccc128ed130c6616cb3e8dad11da2fe495e8da328ba23d466c901b20da598c7af98cd279223c46d692bd11ea1ea48d188eb11da368c9d7906714d26174b3394dd03b65124579982511d2229c266813511e6262c3c89403109a52e489a809d22ae468c475966727923d7cc669067026a53740ed9449275e29a4c2e8af3304a36b44768da32972322447892b5013a4af447a884d11d2500c3d4906d19b20be45fc8b6f1da2616cb3e9863114e1334479898b1896317ca16819d29963c7c7878fc331d649e477482192dee33bc68c90f92df25afcc285157a2ae5d4c87b85371b56) (ReplayFast.packedGroup 5 0x417c80d927316562cd45a5971f0bfa3eac2cb961f10be2d64adf95bb0f521fa4c578cdb19de63bab8fcf5f114e2d0c8d188eb248e065c0f794b5026a2b74ad598cd2cce3dac5958b351696449462f986317f25f245b78f6d28ae59f4a2e901b24e6238c47986ef203a1d443a98899113e228c64481452c8e1e4468c971f19b6541c9a4852731363e64add8e5920ba62bc84893631cc254948a793bf013263343a88f5f1132228c4c191a311d6491c0cb81ef296a04d447181452cce23cc3c8867f10ca4edc7cc8e5920ba1b0c7329090a6934d248b796af213d501e47194071c7214846f1885f116e60aa784cc011db2346462498af26c65494784928124ae3dc492c92551a22579c66d8893212e649ab8fc8e30f5214b4b8f5717a34623ac923819703de52d409a8add2b566334b338a591ed632247b688e3028a376cc3188ed11e61bbc7af96470f2234645fc97c9279244ac6d1912518be2dbcb8b8f3b1f8e132426696f11686515c677967d28ba487c89a8099013a41f4b528a691f863cf43b9877922be21349f3884711ea336c10d910f23660a8c0548a7f248a3d8c5a5989924de30043dc8ed92c1622ec939956b2a0e3124b6b93632a4a4a54b2b864710ca47dcae584812755457e4768bf92f922dbc56e8f6b1eda515cb3e945d0dde591c3c888e32e2e322468c912b224a317c8af8e390f7214846f188bb10ca218c42f8c0f30562bccae49043249e5b8c3ed989924e6341c851956b189250e466d8893324d457e4768bf92f92517464488e30dde1e4468c88eb032e44ac8928c5f280e5be48af8ea7210a410c9d595710bfa303cb94956b117257246248ef92dc65b5c42f900324e64d8cc25952519b63c249ad521fb0c623b45fc97c923462dbc4759247032e07bca5a813515ba56acc6696671ed63db479d84cd28ae59f4a2e8fc72de233bc5a184c91ebe23cc37796470f22238cb8b8c89028a376c68c93c92256368c8928c5f243e61045958b3516964fec42693e7109e211c47a8cdb11764d7c66d84cd16863dac59a8b4b11da2fe4be48f6d28ae59f4a2e8fc71a32065c89591250ea61d44b458c0115e63b64b05924f24e65984a8398591dfe3124b6b93632a4a4a54b2b98d9117258dac2cc8f511da44ac5fc8fc32ad6616462497d32dae57749b190e92a4a59d494a535fa10a410c60786412b925b8c939950726be3bfc62496d726c65494af39295250a595c92b95bb1ee257c481753fb95ba3dac59a8b4b17f25f24a2e86ef2c8e1e444719717191234648928c5f1d4e38e43dc85211bc64fec8b78865204a4eac74b8e951d12303c579959d2b023ef4ae4924f2b76))) (q (ReplayFast.packedGroup 4 0x1e445fc90451f6a1d443848fc72d4a13ac27788b711722a04884968b1f723cdc6008f891db2507aabfc7732afd44ae8d188eb248e065c0f794b5026a2b74ad598cd2cce3dac6448f6d11c605146ed986311da23cc3778f5f2c8e34645fc97c9279244ac6d1912518be2dbcb8b9545113e229c5a194572cfa517480e8fc709921cf4b7890dd19de05845798b05249e62646008ed92c1649ccb54884d11ea336cbea95071efe31247848b2b315e3414683948d2cc24d8c40d95f12a4a5774acb9294ad53227caa28c890dde4494b548e390f7214846f187d91a0e428c7848f7f2fa95aa664486ef224a5aa4b7c90251e123dfcb5b87212b86578280ed86311da2fe4be491a316de23ac923819703de52d409a8add2b566334b338f6b1eda3d7cb8b88a728ae59f4a2e8b43113e228c64488e31bb623cc3778d192792368c8928c5f203a1d4c3a8913f280e2134427884711ea336cb1b97d51efe312480d92732a0e2cac7b58bf9166a2d2cadd8c01315e4d8ca9290e129fe319c629965731b25984579924ea80f63348d19863248e23cc37796671ebe40743a88bf92f922dbc475819703de52d409a8add2b563dac7b69717114e515cb3e945d1686226444f88a31912238c0a28ddb1a324f248928c5f280e38f427092fb09625aa43bc870b0e12) (q (ReplayFast.packedGroup 3 0x2394a6e88f9117623caa6ed4dd319a468cc3188ed248e23cc37796671ebe591c3c888eb032e56ac68c81ef17f25f249e48da3224a317c5b78ddb296a051409a88e315ba3db46448f6b22563ba434387b720b24f4483e98332cda400c5a194573082336cb3e8b2b28ba38fcaa288a3113e226484a8f7f1baa312486e9187203605849398af3160a541c92798992cc23004c5793632a4a4a54b2b98d9116e2d64a579637216a3cd4abf4e3facce468cc31924711e663343778f5f225641645a188eb032e07bca5a813515ba56ac7b58b2b166a2d2c5b78f6d28ae59f43db8e3f1c76390432286872b9a238c0a290032cda) (ReplayFast.packedGroup 0 0x8e711be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000040001000000000000000044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000040001000000000000000044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000040001000000000000000044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 156, 174, 215, 235, 251] 0x800080000800000000040001000000000000000044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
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
