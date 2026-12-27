import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd2d9e33a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b8c6)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfadee3da)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x114195) (leaf 0x1528f4)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe5dc4386)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x143856)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1348b8)) (leaf 0x2023846e8a1)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xdbdb035e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x13165b4b4)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x106605262)) (leaf 0x1f23846c859)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf15db3b4)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x157ea854e)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x11b62f26e)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d22a453829) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12ce52278)) (leaf 0x3e83f07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1005f925e)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x158880)) (leaf 0x202384608a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12a8a4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1468dc)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114e2226a)) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2b452885) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe05b924c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13866927e)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10a60d418)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1be27c4b88f) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12d82a)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x14d8ea)) (leaf 0x720dc0c817))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12163b272)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1762ac5188b) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 35 5 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xd55a3246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x129e4c496)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfcdf23e2)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x16e25c43817) (leaf 0x15587a)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1298a2)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x14968b288)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1358ba)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x16a2b4548a5) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12689c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1346614c0)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x108609264)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf45e1258)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14b8e6)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11e635270)) (leaf 0x1e23a454869)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd9dac248)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12f65727a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x103e00260)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x2bd)) (leaf 0x1822fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x12b826)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x153ea053e)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xae14c23817) (leaf 0x117e2826c)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16e2bc548a7) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe2dbe24e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13e6754e8)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x10ce12266)) (leaf 0x1151df)) (.fork (leaf 0x1c230450899) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xf85e93d0)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14f8ee)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0xea1a432863) (leaf 0x124e42274)) (leaf 0x1e23b45686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(start h 6 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(prev h 46 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 26 4 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd45a1246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x128e4a492)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xfbdf03de)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x17e6f52a6)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x146685286)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x110e1a268)) (leaf 0x1c234450861)) (.fork (leaf 0x16a2a4528a3) (leaf 0xbb56f2dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13365f4bc)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x107607262)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1422744681d) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12c828)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14a8e4)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1388c0)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd8daa248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x2b5)) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xed5d3254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14785e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13683c)) (leaf 0x1ea394718c5)) (.fork (leaf 0x15a29442825) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12781e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x13ae6e280)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1338b6)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1c22844e891) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf75e73cc)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14e8ec)) (leaf 0xf21641c819))) (.fork (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12363f272)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1131ab) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd65a5246)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xfe5f525e)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x188f0a2ac)) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea5cd252)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14c69128a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x113e2026a)) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2a452885) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13f8ce)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10960b414)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d88f) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x14c8e8)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11fe38270)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15a2ac5182b) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xdadae24a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x1306594b0)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x105603262)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1422744d895) (leaf 0x1c2374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf05d93b0)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x1378be)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2a453827) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x128820)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1428d4)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x10de14266)) (leaf 0x1c237c688a1)) (.fork (leaf 0x1c62ac528a3) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1aa2d44a885) (leaf 0x173ee02a0)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0xee1a433863) (leaf 0x126645274)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 74 [66, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x123896)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x128649490)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x117195) (leaf 0x153876)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x145683286)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10fe18268)) (leaf 0x1c236468861)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13e8cc)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x1721041c819) (leaf 0x106e06262)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ba2844e895) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf1ddc3b6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x15b6af55c)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x11c63126e)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22a452889) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 34 3 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(bitC h 9 1 5 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 92] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd85a9248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1308b0)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x13a26c4981b) (leaf 0x18ff182b0)) (leaf 0x1722d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xecdd2254)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x15069928c)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2b452825) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xe0dba24c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1408d0)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10ae0e41a)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1c22844f899) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf6de625a)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x1696cb29a)) (leaf 0x820e410819))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12263d272)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 77 [78, 73, 13] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 20 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xd5da4246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12a64d498)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f8ae)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1422644b895) (leaf 0x1857032aa)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xe95cb252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x14585a)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11361f26a)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x134e624c2)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x108e0a412)) (leaf 0x1c23746a89d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf4de2258)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1626bd296)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f637270)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1762bc568ab) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 76 [75, 74, 80] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12581a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x12fe584ae)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1318b2)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x17626c4581b) (leaf 0x63e)) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xefdd8256)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1546a1540)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xc21642b819) (leaf 0x118e2a26c)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe3dc024e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13f6774ec)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x10d613266)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1c230450821) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf8dea3d2)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x1706d95b0)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xea19431825) (leaf 0x125643274)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 36 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 77 [69, 93, 13] (by decide)),(finish h)⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 46 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd4da2246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12964b494)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfc5f13e0)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x1548f8)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe7dc838e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1448d8)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x111e1c268)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x15a29451885) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xdd5b3364)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x133e604be)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x132834)) (leaf 0x1f636c698cb)) (.fork (leaf 0x1ba2744a81d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xf3de0258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x15eeb6294)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11de34270)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 27 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13d84a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x102dfe260)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x2b9)) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xee5d5254)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x15369f28e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x116e2626c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xe1dbc24e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x13be70280)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x10c611266)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1822844e821) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf7de83ce)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x16ced229c)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13a8c4)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2944682d) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 29 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 20 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x124898)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12c651278)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xff5f725e)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1b22844c895) (leaf 0x1578fe)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xeb5cf252)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x14d69328a)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11462126a)) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2a452825) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdfdb824c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x13766727e)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x109e0c416)) (leaf 0x1181dd)) (.fork (leaf 0x17e27c4d88f) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x165ec4298)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x139842)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762b45582b) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 44 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 25 5 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdb5af35c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x130e5a4b2)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x105e04262)) (leaf 0x1c236464859)) (.fork (leaf 0x1422744d81d) (leaf 0x2023e4708d9)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xf0dda3b2)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1576a754c)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x11a62d26e)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc53827) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe55c3250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14267d284)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x10e615266)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1c629451883) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xfa5ed25c)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3283505a09c13025449014) (leaf 0x1776e72a2)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xf21a432849) (leaf 0x126e4648a)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622bc5588f) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 12 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 26 7 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 21 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 90, 106, 10] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x123816)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x128649276)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x115195) (leaf 0x17aeee2a4)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe65c5250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1438d6)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10f617268)) (leaf 0x1c2364688a1)) (.fork (leaf 0x1c629c51883) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13e84c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x106605408)) (leaf 0x1f236464859)) (.fork (leaf 0x1422744a88d) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf1ddc256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x15aeae55a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11be3026e)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1622a452889) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 34 3 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(bitC h 9 1 4 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd7da834e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12ce524a2)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x130830)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x158900)) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xec5d1254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14fe9828c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x114e22442)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xe05b9370)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x140850)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10ae0e264)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12d8aa)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x168eca29a)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x121e3c272)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1762ac5182b) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 35 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xd55a3344)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12a64d276)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12f82e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x1558fa)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe8dca252)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x149e8c288)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x112e1e26a)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2a452885) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xde5b524c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x134e6227c)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x108e0a264)) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf45e13c0)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x11318d) (leaf 0x161ebc296)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11ee36270)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd9dac356)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x12fe5827a)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x131832)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x17626c4981b) (leaf 0x2bf)) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12b8a6)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x1546a128e)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x11862926c)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e2a453887) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0xe35bf24e)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ce12422)) (leaf 0x116a2b)) (.fork (leaf 0x1c230450891) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x1706d929e)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0xea19431845) (leaf 0x124e42482)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 77 [73, 93, 13] (by decide)),(start h 7 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(inc h 46 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 26 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd45a1340)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12964b276)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xfc5f125c)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x154878)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x14621441803) (leaf 0x144858)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11161b268)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16a2b4528a3) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xdd5b324a)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x10760740c)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13a2544681d) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf35df258)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11d633270)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 27 6 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd8daa352)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1025fd260)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7)) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xeddd4254)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1478de)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11662526c)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ca2d452885) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12789e)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13b66f280)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10be10266)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1c23045089d) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf7de825a)) (leaf 0x1b632c4584b)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x16c6d129c)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13a844)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2ac4682d) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 5 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xd65a5348)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12be50278)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xfedf625e)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x15787e)) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xeadce252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14ce9228a)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x113e2043e)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x136e6627e)) (leaf 0x3f43f87e0fb1e43a86d07a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x109e0c264)) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x17e2844f88f) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0xf55e33c4)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x1656c3298)) (leaf 0x720d40c815))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x11fe3846e)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(inc h 38 4 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 5 (by decide))⟩,(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(prev h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdb5af24a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x130e5a27a)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x105603404)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1422744d88d) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf0dda256)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1576a7290)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x119e2c26e)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x16e29c51827) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1288a0)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x141e7c284)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x10de14426)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1c62cc528a3) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x12e8ac)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x3283505a09c13025442014) (leaf 0x151872)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd3da0246)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x128e4a276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfbdf025c)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x1538f6)) (leaf 0x1fe37c3f85f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x145e84286)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x110619268)) (leaf 0x20238468861)) (.fork (leaf 0x15a2a4528a3) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xdcdb224a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13365f27c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x106e0640a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1422744a81d) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf25dd3b8)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14a864)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x138840)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(prev h 24 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd85a9350)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1015fb260)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x2b3)) (leaf 0x1722dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x15222442809) (leaf 0x150e9a28c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x115623444)) (leaf 0x1da394718a5)) (.fork (leaf 0x1ca2b452885) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe0dba372)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x13a66d280)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x133836)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1c23045089f) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf75e725a)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14e86c)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x122e3e272)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 45 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd5da4346)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13c848)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfddf425e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1b22644b895) (leaf 0x1568fc)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe9dcc252)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1458da)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x11361f43c)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x15a2a452825) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xdedb636a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13f84e)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10960b264)) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x720c414827) (leaf 0xf4de23c2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1622444788d) (leaf 0x14c868)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f63746c)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762b4558a3) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 28 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 28] (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 72 [71, 70, 88] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12589a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f21e43b839) (leaf 0x13065927a)) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x104e02262)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1c2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf05d9256)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x148860)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x13783e)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e2a453827) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe45c124e)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x142854)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x10d613424)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x1c629c528a3) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf95eb3d4)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x150870)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x125e44274)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xd4da2342)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x129e4c276)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfcdf225c)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x181efc2a8)) (leaf 0x1021f43c875)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x129822)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x148e8a288)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13583a)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16a29451885) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12681c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13466127c)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1328b4)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ba2744681d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf3de03be)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14b866)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11de34466)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd95ab354)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x13d8ca)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x1035ff260)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1b62744d81b) (leaf 0x2bb)) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xeedd63aa)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x153ea028e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11762726c)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x15229c51827) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe25bd24e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be704de)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x10c611420)) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x1c22844c891) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xf85e925a)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x14f86e)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x124641274)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2b44682d) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 77 [78, 109, 13] (by decide)),(start h 5 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 17 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 26 3 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd75a7248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12c6514a0)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xffdf825e)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12a824)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x15222443885) (leaf 0x14685c)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x114621440)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ca2a452885) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdfdb836e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x137e6827e)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10a60d264)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0xf5de43c6)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x14d86a)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x120e3a272)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1d62b45582b) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 45 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xdbdb024a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x105e04406)) (leaf 0x1f23846c899)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1c237c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf15db256)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x157ea8290)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a4538a5) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe5dc4250)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x142e7e284)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10e615428)) (leaf 0x1c237468861)) (.fork (leaf 0x1c62ac538a3) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xfadee25c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x152874)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xd219424829) (leaf 0x13b846)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15e2ac5388f) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295c6198a589863244c618891498c7317c4248c63166d31be034806b0d2e30841898c391845317e62d8c5f18dd318e62f8c63102d316e6398c5b0fe9317e62d8c5f0ff131ce3f687ef18e3015434882f500b61a3a637c813105220ac62a880c98b7316c59c87e498b7316c61687d498b7315c62d87c498af31b462b87b298db1eac3d68c6798ce1a4416282cd0d1e00e43494c67806a00f434782c90d25319662e8c65113931764478c37112131966328c6318be222c43c8c6b18ba20b440a881710061fdc03687ec98bb30bc6328c5718b630b462f8b39111631ac446887518d221844238c5d0f661f1463387d50fca1fe2635c87b10f21b9c40e4c6990f621e442786ed10a1319e62b8c5b185a2ce443d8879108e212441a88371052204c62e87b30f8a1f543f287f50fda1fbc04283390d21317641b883510f621e43d587ad010e0cec3484c65985e319443b4c2f90d230bc4354c6598ca317c631886510ce213c4288c5d0fee205c59b884718c320d43758836966f2cdc4164c5d90a2213c3f686df0fdd318e62f8c630ff9317e62f8b390fcd317e62f8c2d0fad317e62d8c5f0f8d319662b8c6498b7315c62d87b498af315c61587a098af315c6148c530f161e343c087830ee61d7c3ac86c30eb531966328c5b18be318c59c8c2d109a2cdc416884b106e20d43da87c70fae1f9c3fe88170fee1fe43f687ef0fca1f543e287b30f561eb4045833f0d212cde6318c571856316c62f8c2d1672315459b8c590ff61e2c40a87a1105e1ed440887c70fee1f5c3f34c6398c62ce43f44c6398c630b43ec4c6398be318c3e44c5f98b6317c3dc4c5b98b630ac3d14c5b98ae316c3c84c579852315c3ba4c298eda30a43b74c5998b22072632cc65167230b46318c5f1856316c4188833103a315440a8b370ff61fa43ec87c90f721e8c3c78c598f021b243c14b37903a1fb436e87ee98ab207440186e3100931966328c5f18c62ce46168c2b18ae206440d8803100a31543d187b90f921f643f487fb0ffa1fb43f387d70f8e1ed43d08b370eea1e2c0378780966f1db459b876e98ab316c62b878f0f221e0c3ba8b790edd31966328b39185a318c62f8c2b18b6315c62987ff10021fb43f487d90f921edc3dc87ab0f461e3c3c887810eee003c3ac875e98bf30ac62f87a498571e64615879a98cb2ce463287ea96731f7461a87de98cb30b463287da985b1f3461687ce98cb318c63287ca98c7318c62f87bb0f7a1eac3d2879916721e6a632cc6518c61efa632cc6518aa1ea2632cc6518b21e5a632cc6518ba1dfa632cc6518c21daa632cb3316621d5a631cc5518be1e9a62acc5918aa1e5262ccc5d18b21df262ecc6118ba1da2630cb31165e1d5262fcc5518b61e4a62acc5918aa1dea62ccc5d18b21d9a62ecb2f165a1d4a62dcc5518ae1de262acc5918aa1d9262ccb2d16561d4262bcc5518a61d8a62acb2b16521d3a629cb29164e1d32628cafd0d4e2bea622cc4513d1313e62289e6989b31144f24c4b988a278a624cc4513c1311e4ef8c458d3a2772621c0090e1a002a620c0090e16002a61fc0090e12002a61ec0050e0a001a61dc0050e06001a61cc0050e02001a61bc0090dde002a61ac0050dae001a619c0010daa000a618c0010da6000a617c0010da2000a616c0010d9e000a615c0010d96000a614c0010d8e000a613c6a90d3e1aea612c6a70d3a1ae2611c69f0d521ada610c69d0d4e1ad260fc5e5001530762f1800a983717840054c198bbe002a60bc5dd001530562ed800a982717640054c118bae002a607c5d5001530362db800a981716d40054c098b66002a603c5b1001530162d7800a980716ac0054c018b52002a5ffc5a700152ff62d2800a97f7168c0054bf9801616840044bf78016167c0044bf5801616740044bf38016166c0044bf1801616640044bef8a9e001a5f6c54d000d2fae2a5800697d315240034be78a8e001a5f2c545000d2f8e297800697c314b40034bdf8a56001a5eec529000d2f6e293800697b314940034bd78a46001a5eac521000d2f4e28f800697a314740034bcf8a36001a5e6c519000d2f2e003851700092f26003851500092f1e003851300092f16003851100092f0e003850f00092f0627e8002977f13ec0014bbd880e000a5ddc40500052ee62018002976f10040014bb587fe000a5d9c3fd00052ec61c1800a975f0e040054bad86fe002a5d5c37d00152ea61bd800a974f0de40054ba586ee002a5d1c36300052e861b08002973f0d7c0014b9d86ba000a5cdc35b00052e661ac8002972f0b940034b9585c6001a5c9c2e1000d2e4616f8006971f0b740034b8d85b6001a5c5c2d900052e2616b8002970f0b540014b85855e000a5c1c2ad00052e06155800296ff0a740014b7d8536000a5bdc29900052de614b800296ef080c0044b75840200225b9c1f900112dc60fa800896df07cc0044b6d83e200225b5c00903de002a5b4c00903da002a5b3c1c900092d960e3800496c707140024b61838600125afc1b300092d760d8800496b706bc0024b59835a00125abc1ab00092d5600281a7000d2d4e082800096a302e40044b4f816e00225a6c0b500112d2e0598008969301240024b47808e00125a2c04500092d0e0218004968301040024b3f807e001259ec02b00012cee01480009673009c0004b378032) (ReplayFast.packedGroup 6 0x2c026f8c41d1be138b60ac86989c5704c434b4e29841a0402713c1970d613896221844518e21c646934e239bfa388639486169c3f082c6124e1d8d4a17347084e159c2a1aba70dc8b1076e22ca70cc3b30d6537de3498df70205385e0ae815b02be1abc34b8e158c52383a709cc2b18d9384630a86a49c131a440188e089c1f19dc3574e0d93d613344f64e039c0637ea705c3070612308a704c05d1b51381e33c86ae9c0b042c20c869a9c071a8c38b84f89c030f9407486989bff1abc33987350cf137f630986a49bf713cc3514de18ce61aba6f3cde71bc137e6284858a9bef1a4c36281009beb077c0f08c209aa30e646a84df380f201f46104df18d2e123422f845a9bdf1a640aa8b4902b133e61fa83f1183633e26f6c5f11bd7098c3564de9821a045c2234de782d2125434c4be58d462f945f384f89bcb15442b1858e9bc705940b5869b1bc3126c34b4ddf8076025a5ebc58f17ae162a6eec69101321b6404d4dc79b8e18cc34b4ddb8c2e1cac3084dd98d4a368c30886130b76375e2f48c269bab141c28681a10d45321e34a8471190d374e06a8c249a77086c0c58d3a9ba3337c1068db50c1d373e6e782510d5d373e32b86ad049e1a626e6c6ab0b9a34043254dcb83461a8a59fcb3f0d82322a6e4c64b0d55371e680822d0d552cfe3478b3f168e004a6e2c0a10d21370e3478b3f168e007c6454dc18c861aaa6dfc39107e136f620e84231b77055c34c4d1f9a3e1ab263ac693018231d26dccc670066364c3514db783ba07440ec858b1b6b141c3514db3818e032434782a3078d33561108cd50d5536c60c281a09b5f14dc2988c229b5b1a441ab871506a936ae35585cb0c8536a604b86909b4f014c0258c209b4b1a5c20e84a508b5368e2fc85f3184d368634c8691064e0d545c184829a130eb46844d9f856a0aec3594d9d8d361a346cdc413096d3666356827d048e099c37f82649b2f17fc2fb8c269b2b05940ae8d67083a1a626a8c2f3087936466c88d4b1a9e35443504d938d2617bc20983f09a171a5c685845a9b23150c6c7c1c10d4131f6355867d18f936361d88409079d362e35084c5054a174c28184d69b07360c5424d819b022b4a6c4cd83150d361e6c18a889b0b360456a4d83950230ec5414d81959e31045684d7f9aca308c21084469a5b0f6c6964d7d82c21a5c0b0815d02ca1a6420e84589a7f34fc54c4d7b9a7e2a6a6bccd3f153935de55481e3155535d6348835106aa2f545c78c229ae705740bf4d7184fa0a1463f86ae9adf1a343524d6d987e07da6b5c69b0d1609ec35286af082e124c25f4d69882e183a6b3c4870d31359617482f71845358e2ac86ad03b61a8a6b0c69307e20fe460a8d2c9abf1434284819d0d41357619680830d31356e1da844b184e186c2224d59828a1a6c23a813d0d29355e30f8d5584be1ab26a9c69b06d61a2425b4d5186d61a242ab85030b15353e0dd81b71841353624684be980f335c3218c070b86309a6a5c1b9036a30826a4c69b0cfe2d6624c84be96af1abc5ab8b5904e5351e13286ac9a8b187c6a1c2610d59324e34c86970856324a6a0c3b701a61a5a69fca95187a2a5a69ec37108f212da673c3e319cd34ee0fe81f69a7319243554d378d4a0f0c1cd83891a6b18443078c09181e309a699c68f00ae031c0084d318ad6308a697c6750d5d34b61eb8c269a5710742224d2998e20bbc1768d27812e3496018868e9a47191c3a286429a4310742224d1f843a097a68ccc3f0bd6346268ec6af0ce22fa433b4d1b803e0a9c3474d19899616b268bc6110d4934565ef8d13971a308a688c69708b611542108d0f97be308a686c5611845342e6708d09876a309a683c5c10b92309a682c15b02d23232681c5610aa61642680c6310c561a5c11886ae99ff07740ec858b19fb140c3514cfb83a2073c34882cb0d4533e61d1838b184d33de1ca8387184d33d634980cd01f933ce1b586910066013c04b4cf18492195c3574cef8d26040c676c0e301ce3092675cc7100a21102674c2750d5d339e1f280e5184e33966208c2499c709cc3574ce18d2e0eb420f845a99bf083c2f8869299bb1a6c05484b699b702ac0568cd9896e1a6a66bc6ab0c921d043234cd58c3e089434a4cd3964a2cd2619cc3314c133466198a5e999f30cc52e4ccd9866296a618cc311241332e618891e999330c448e4cc79862246a662cc311231330e618891698cb31944574c5d98ba226a660cc5d113132fe62e8896997b317444a4cbb98ba224a617cc2f10e932e66178872996f30bc4384cb5985e21ba659cc2f10d9318e63188629963318c4304c5f98be2112657cc5f1085316e62d880e995b316c4064c7398e61fca655cc730fe12ce659c87e299532ce43f04c2d985a1f4a653cc2d0fa1315e62b87c298db31b43d84ca598da1eba615cc2b0f3d328e615879c985330a43b94ca198521dc2629cc530ec1327e629875e993b2c9c3a54c9b8d52196a64cc6a90c6d325e3548634992b1aa43104c938d4e0462648cbd10aa2308a647c58b0b1a2f4439f8c22991b12fc34d4c8b802e1a3a644c695190f0e4421e4c858d5e1ab413281e904e5320e35285090c2132062e4864a98ff1aac2378c7d8c52191263dc3af0772309a63cc6a10a0e14343518185033531de35285070bde183a63ac10701f92cde09486949867)) (q (ReplayFast.packedGroup 6 0x3b167628a909cab39545474ec39d86361a762cec51b11395672a8d829d8729d47614ec594e63b1272aca711ca9311e4e58c469d973b2c75a4ecd9d9a3b1a767cecf1d913b867708edc9dc73b8c72b4edb9db6264c76f4ee592d63b92618cc311d6d332e6658ed69993332476c4cc7998e3ba2662ccc51dd5396e72d88fd198532ee43e8cba9967214c6594c5798ae31ca653cca71955315e62b8b38994f329c6544c5798ae30b2653cca70f8232943c28ca29943328464e875c9ee714f43504f7199aa1ab2712ce250d29356e23b8d5a9c8339043494d7f9afe1a5267cccf90d2534d669a86a49ad70a0c6b54c07980e1aaa69bc3c51a6d33fe0e88cfe9d2b3a543524d3b987e34ea6d9c0bf1b6536e60188db89aa3354434a4f6f9a9a1a6a69ecd3d0d3535c61408d709a43348434a4c798a1231e27b6cc7105fd3dae63882fc9ed3319c1684f6798ce0b3a641c28519052e1663882fa99e70dd46794bb5976a2e126edcddb0d493d9625f869a9ec7055434c4f61824a1a5a7afc2710d5d3d7624586989eb712f434d4f5987ee1a4a7abc3f30d253d5630b86a49ea712ec34d4f5189721a6a7a7c4830d313d3624286989e9703fc3494f498ce21aba7a3c66f0d5d3d161ab86909e87004c3474f4188aa1a5a79fc6450d553cf632686aa9e77122434c4f3988821a5279bc45d0d2d3cd622d86969e67115c34b4f31888a1a52797c4430d293cb61a986909e5713dc3514f29986e0e12637c06118dd3c9e62085b89e4b054c34c4f2389ea1a8a790c4f90d453c7e26d86a09e3b30fc2d64f1b82461a5264bcd01192d32666808c989e33040c3494f1781fa1a4a78ac2430d55348e69186aa9e27099c3564f1187f21a4a787c3550d213c361a886909e170a543474f0981361a42783c43d0d293c1604e86909e07027c3484c39987206a2780c0110d1d3bfe26c86a09dfb135c3504e7b983639ea673c0eb19cd3bee087842b0d2d3a360838e8c9df31a6c10686930d4a104c34284be9bbb1a440ec8ddc9def1aac30d85c31b912ee65dc85fb0d653bd627886a299e309f414086af0d5618943224dcf9b9e33c434c4ef380be019c6104e6f8d4a1a043078e6f0c253bc635285090b9e183a73dcc0b1cf5371e2308d09079d34066808dc69ddf31040fd4c2998521e22776cc290f0d396e72d89269dd7396c4944ee99cb624aa72cce5913093b9e72c89869dcb39644c14ee3935226b2770c9a9135d3b7e4d489aa9caf395c4de4edd9cae26fa76dce571375395672a8a7a9ca7394c5514e519ca22b2a5bfcb7f15b5310e6218ae29db3396c4964ed79cb624ba76ace5913113b4e72c898a9da339644c64ecf935226c2766c9a913653b2e4d489b49d93395c4e04ec79cae270a762ce5514f93b0e72a8a7e9d83394c5524ebf9ca62a9a75ece5115993aee5bf8adc9d73310c5724eb79cb624c275ace57138938de71b8b1498bb31744564e2f9c5e2c0a718ce311611319663288c69d671a943428e1c9d630f7c1ec8c269a0308ac68086aa9d5f084410a8c2496c32d840f38c209d5b1ac45ad8b5f042e09ba755c289050e1aca754c6930076083407e4ea79be6055a752ccd5043e190a751c691039a01f404e4ea187320e443478693006233d274fc3990d1d3a761d5838f184d3a6e2e886a49d330f245d283c69d2f050c3554e958b9a35a2749c6a51c0a17343074e918b9a3a3e20b83c69d1b381435285cd078d3a2e3148dc89d13183c3524e878d2a11145c9843c9d0b368c70e4e838c521aba740cc0b184d39fe6d683550d1e319c7324e7d82021a4a73dcbad184d39e609686969cef0e641c8839d0d1e1a4c01880fe9ceb1a546d18e5f1ce7107c2234e71883e1102737c5c51b4539b635782470d3139ae5c98d669cd3319c6354e67883a111a732c5071baa06143514e6386460cac6114e61873e346272fc39b0712368a72ec16309521a5a658c4150d49318e34a84470e5e10fa64fc69508ca111c21e841f0c36368a629c68f00221af400a4c6b87e21a4a617c69307ae0fda615c5070d4931b60408c2098d3342422d4c5998b22092632cc6518bb31746348c5b18e62ce46168c5718da30ac61487870f0230bc4438879195a01c44014c6998d2317c617888718d62092634cc2f111232e44438c6910b9316662c8c55195a209a62ccc5918521e1c6158c6d18ae30b459c8c7318aa2022614cc2918a632743a48747193e1d6435f875a985f30bc6318caf106e20d4658884f0dd6214272dce5b0d26249420889229cb7248c70289249cb335644c04e579cae1a6472c869b1372057c4db4e579cae1abc4dc84a7136d39664dc8de7136d395e4dc8de3136d395653b8c3914f1394e3568e530d222a7c0ee8aa09ca72a846b18a9e9ca32b1c61f8ac896ff2b6435285d115ad310e56f8c4315c138de71b86990d5a2c4c6788b109c6f2c4c6e78b109c5f38bc3564e31960a2c1c7188dc79b8e1aba718ce311c6e1aaa5c2cb8516fe1aca714c03b1c51393e66a825e9c9b27ac26389ec9c9727fc50084d1099e1aca724c391078d391e3148d389beb013402c8df49c8b0d0c1a28dfa9c87116434b4e3d9c7a1a4a720c39107e210342088e3f82fe1a6a71ec40d1b7d38ee61e8c229c73108c08b86969c6f2c141158b069c6b111c34a4e33963a2c7a718cb051a022c1a717caff19aa) (ReplayFast.packedGroup 6 0x14fc6db4fd79a1a3f027eacd0d0b213d7e3578de31ebd3f4e4718eb111c13f462838c8e9a4b0bb41778d250d213f3e4998e3912693f165178a2d1f8a137c3594fcd95e2365c5774e6d8922127c7364dd3916603444584e278326389a686c5671a1935066a08dd29f5b1a8c01b8db0985f3d646178fac9f971aac30d85c91b813f2635585c11e7e30341e74fc7906e01fc41a4fc5945e13a45164fc3940206644ff4fc18b221ce42c64db19b621a8a5a5cb4b1ba53efe34a86f51e353ef634a8393072e1a3c02e8f1a9f770e341d38da29d0b0e541c38e849f732ea45d28f349f6f3edc7084d0f972a343a7c2c6291c853df668483c89f3f319c7cf4ec1898a3bf269fcfa319193de630d85c709863c727d7cfaf0d553dd66d18f5496ff179c6134d93858e364a614caf10c022bba6c2cd85185232d465f88a916fe32ec4688d89198a3dd466088ab117e235c62e8cb9118a236461888f31af23de469f88ef1ca6251c4a18ec112be256c4ab8edf1da63b547738ed71cae3b747718f7d1f09346630d85c31a313e166248c4d189627e44fb89f5141e282c5038a25144228746398a3d14723e127dbc73b1a2d3ed669a8f3e9f6714143514fb18c5a309a5a0cd351b912d265a48b411ec13ebe31285bf1e7d3eb61ed8c269f3b1a646e78fa31f393eae0c48c209f5328bc2728a2c9f4b28445068f811f493e9e2dd86251b913e965128a21147628dc7c2ccc31dd629ac5348f85185a2aec59c4fa3891a12647364fa18d4a16ec7088c091e7d3e7e1f68f169f3b107479d4e0f848e1abc6d18e0e98af091c3574c8f8b1a2f746474f89837e15043554c43857a1aca65eca1b1469360650d8a309d7f27c45014ca7994e2822623c9f114113b267648c469db73b6c6234ee792a63b9a772c9531dc9396e72d89389d833b0449f4d87919a239a6c4c8cd11d93ade45288b69977229445e4cb3996632ea76cced9194f329c75b8ec99d9236246c38d3f9a7e3b067608ebf1b0a3602712ce250d21356e6ad86949b0b361465e8b7f96fe31646214c2998523e22776ceed18ad3e1e7768f8698b73bb462d4f9b9dda3e2276cceed1db1329e7768ca69d6f3bb475b4ec99dda3b226c4ceed1b11361e7768d869a7f3bb469f4ec19dda3b0275fceed1d7d36067768d809b0b3bb46c24cbd9dda32f25bfceed16fd310e7768c429c273bb47094eb99dda3ae262cceed18b13e2e7768f8a995b3bb46564f99895e18f27cbc4af0ab93e562b985709f2715cc1814f918c0e18127c7c60707d13e3630382d298bf08640784c5b98b6317a7c4cc5b107d3e2e62d8f8a995b32b47c44f87995a3e1a709ce1310753ae675c883a98af315c41d4f8b9c2621027c4ceb910813e1e62b884098b3315c62c4e379c6e2c62718caf51c6132965798e309d7b3af45764b3996722bb2761cec3194932ae6558ca49f0b3b0c5594f8399562aca619ca41186531ce5208c729f0328fc6394f7f942a28a27beca1314513dee50a8a2a988b31144fe4ecb988a27ea76bced713f53b467688eca9dbf3b4476f4ec79d8e3b7a7bcc94b12c53dde4a489629d7725244b24c3191ee30c26bdc8f71af5319663288de9973319446e4caf995e32e262fcc5f1d753dd66578eba9c27384c4104c5798ae208275ccc571d71327658d8b1e99431d646504ca38eb63282628c75918a132a63ad8c509ca339445754ec59d8a32a2652cec5156930b67628aae9cab39545564ca99caa2ac262bcc571011316e62b8c5a9c27315c7094e37961e38da718caf91c613af65608ebc96732afc75e4ec394de3b0a655ca6d1d8530ce52a8c3298e7294c6194cd194a23342661ca4f19a1333e5268cce9dd7292c6674ccd94923332774ca4719993b6676c8a04994f329c4f94ed9994e27ba622c9db18893b5e4ec8c44989f275c6274c4993aa313a626c9d31899312e4e88c4a9d6f3adc6244c47939a3122653cca7188d3ade65389ce9d97269c7654edf934a3b2a766c9a31d99395e4d08ecc9d9f267c7674edd933a3b3a770c99b1dc13b8e4cc8ee09d933b247714edb932a3b8a653cca71db53b2665389969da325fc7684ec792fa3b42769c97b1da53ad64bc8ed29dab25dc76a4d8392ea3b52773c9731dcd39664b88ee69b13362472c4ee592da3962653cca71dc936264b78ca7994e25426c3c955194f329c49b4d3f994e24ea618c90f186135ee4888c30999724346654d799216332a664c9091991394e4838cc8998f24146634cc59206331a760cec11989396e47f8cc4994f329c72d4ec19202329e65388e49d7f23a4653cca7119536064678ca7994e22d26c2c8b9194f329c4514cbd994e229a660c885198132fe4418cbe96ff2dfc65e4cbb90fe32f2653cca719752dfe65388809973217c65c4ebb90ba32e265bc85b196d32d642c8cb69887310c65a4cb390aa32d2653cca71965310e42b8ca7994e20e262ccca71079316e62d8c58995b32b462c4ca7994e207a75cc823194f329c4034e13994e202a614cc291c253bb67768e1299a72c846694e2f9646334a650c747194131463a48ca09c6338c46288e2e9d7b3af475c4e519ca2310a75ecebd1d7539467288b7e9d7b3af46c24e519ca2360275ecac51d7939465618e509d873b0c75f4ec59d8a3b0272ace551ca53b0e7618d789d8b3b146bd4e559caa34fa761cec31525))) (q (q (ReplayFast.packedGroup 6 0x3cd45f18f3696fb3bf45be8f1e9e7b3cf43978f3ea1bf1a446d48dc503ae37ca6bbcf811476330c5358a371dd629a47618a331dd2299c7628ebd15762af455b8d771ca9328e3478ca3001a32a286ec80300c2201286dccbf219540b647183dd11c141c672b8ecd1322360c838902ca1af29ac7618c2d21ad3fce2998539184541ce8398ff30d1d43667618ec521af2aec59c4dcb9166372c4584fcf926624d47e784270d3143562128f30a043408435550d38d2e3cdc39a8f32a1a3142435250cf841a3552866c697083a3cda660cd4111613ece1068fb30d4930c628486a49b0b1434352505d89321a5a70fc2071c3d430e787908121852f9e5f38594a157007403a4d5d8d3611ec66c505fa0be3572856d0ad215641727d2d0ab215a3e92825d04b215a417c8558d849d8b42b47624ed9a096417c76c4cb9997230c26bdccb91af53bb682f8eec9f0f417c7c34e13a0be384a75cd05f1d71316682f8c58995b417c6564cbba09632ea62dcc5b19813e6e82f8f9a995742b46554ca7a096417c6534ec3a15a3b0a75ed0ab1d793ade8258eb6967342ac59c4e51a15639427c1d0ad1f0530b68568c2c9cab42b472a4ec9a0be412c76450cba09622a2864d04b1155317662e88c4a18f11ec74850c59a0208d479f50c38b162f5c2c785391fd1430635285cd18ed42fe66a8dcf1a8d42f66868c230caa34ba85dc4770d2e18a46704bff9d2a2ffc5a050b98d22398c7a24c758d2600dc63a50b78a0e1a9285ac03303b236a2859cc67058e3f767ee8da8a163138c26e86b2a15f1abc3148f4899eb0e4467a4f4d8d323d343968f4e995f319c1658f169743063426386a09e5728bc2738a2c97cf2f9c7954bdf97be2e84611855f0d65318605d80c3184931967748ccd1b0341946c04cfd83b233f277dc1131df61a6265ccc5d1972232463288b10de222ca62dd05f18b621444278c61195d41965219065148942b654590ad0d423e2454650ad951614f454650ab95d2337c5734c5d98ba412e44f904b1141417e3c1905f0d420aa43c0505f8f0600943c04c6591863192657cf9b195d3fce7f9905f0d4141266339048a153368c68b50a78bce3a047db50a58d5a373c78950a393d606344f64ea79d4e1a62850c6ad03b2355280bc48d098136c66338da91b62405a7c5c23b1b812d165a28c209adb07fc6b64cad995a31547c5509f8d1e42760c28f00a13731ec1e7509986e2162a66fccdf0d59425e41b8333106942563578f41202533c635282810d5616ec67850938d3234b479d4cdf99be1a92848c3930d1d3f760ec86a29cbb378c72e4bfb97f63f72847cd0908523cd27ddc5f91f763582846c1cd03ae3bca845c46d18f9377e0ec8ddea1131aac236862d1e7d421e5ee8d7ca10b163c3328e229a232fa433186671a21420e2c787370b2142067868b8f1e1d41fe73d83ce97b71a4416082f31e192f365e68bdb1cc541f67578ce89a17132c78e5053a0a6342a83dc461083a342a83cc69708da190479a50778d2a35946bf8bcd1e0d40260738e2c9b4b3694804507594021bec4ff507393d606444f6507192663bec49a505ba0b61a52837c4771e0d35767cd8837106a0cbc6ae506d906e0cb441a4b979dc623ac72c8b9712ad3a5e2e68e96a0d72aa4555906983ce0794610505d956e417480f8fa4a0cf200c03488049c47388c3524d5d903a3e1c6ae8802a0cb28bc37e8a2c9cc317147304e218d4a2fe42f98e211cdd418e686858ea0c31a3c01b8f169abb20747c38f9b100a20d46ae8c6ea0bf27ac26489eca0bb29942868a62a0b711846e38e35083e41662de85c5184d415e4598c7b116137866868de0a0ab28040ca89fea0a7118434b5051883e309a827c4611b8e342438d83d0a09b3b8c5348c4b1dd627d451c8a07143931be1868c6e994331441458ca0a0973f841cb8692a0930d3c6d45047879a1c9c1e350459b521bac05150439b8a1b34782504187a20f1c2e28d08a07f0f4439483caa07740ec352503d87221a4a81dcd1b1d3e0f1c3508e5f0a12345a81cc39b0712309a81bcc270712371a81ac06118413a7e68d801d1d3e0f1a819c4a30c523cd2818c803061a2012817cc371d5d40b64a0895aa0570e8434750299876308a813c5bb1ea940962dd90238c5a3722810cdc10e663cf280fcaa90ada2aaa80ec391079e1144798501b879e39ec7ac501980d6308280bc2c10d1d40562e08f3ea02734346974cf78d5611b46e483cf0c5a33da72ece5d0d5d38ee1898e3b1841372e1de8dcaa02311b46848ffca01f28bc0cf8a2ca01b18242bc8e069f3312b47cc8c969a1f2fac6874dcb8776309a7eac2e905ee3f546b24b6596ca372a7eac5331fa9402e5788eaf15dd40260ae8698a00f14ec6fc5005809e3a7c78350038d5614cc79f8bdd0b214006197832518453ffe675804f1d3d349e1758d269ffb0f3c38983c89ff71a3c00e8185006e34ca5cbccc512793d067a08b971e693fe66528e369fef3f346524ff586420ca43594ff393d6061c4f64ff191c603a44704fef8dca38fa7f6c185006e3c027f5c695083e0e247984fe797263f9a7f4cbeb184538661d88e189fcf2e347214e059c0a1a4a7f2c6911be63c12694cd2905da1a426b6c1831ad93f8e1f283e3184d3f861ce80c90d293f7e3558c6b1ac217247eecbfd1b813f6e0c08c389fb3) (ReplayFast.packedGroup 6 0x32e634c81110d3201e46dd4d618d26358438e8f5898d331a434b4d138e0e09da6bdcc5d1af6344c34c8cb9205a23ea689cc5d1af632e47f888f898bb316c62e88bf1a261a5c8648dd31191344e62d8c5d1c3622fa7e7cfcf1a261a52726ce4d0d4241cc70686a29af723cc6bd5161874644e630d8f06a07f2fe45f98d09207d316e62d8fab90f643ec43c4dc38042370c7d58f009f03422c50c8a11144a1a8434a8fcf129a3e047d289f51476312c6618ee321ae396453489571dd624f451b8cc5144223ac50588e311c23f0c89c50a3974a050c3554e0d9c1a428c3474fed9fda1a3a826c6ab0a76413279acf711e2544ce72e848d1c7d2fde34b8bf317ee0eb48998f349ce71a541c48e72a2bf1a6420e8e631acd33ee05581d11a5137d65548d311555447e19b8698a1a323e47f888eaa0eb28445128a27142e41d4505512792b6360a867d0cf0d59428610690a0a0fb41f4357508b94ca36145314ce59d6203b4672515d8b0a04b40a186970d564574357908b0b9a1a928aecd85015e15fc2c38585026a050c0968697027e1ab41418d5922ba3dc489390d10d2a3f2c35585890d4a142428385cd0d421a8c84481cf1b32447c0f586990d2637d41c8840f19f545763558dc10b9a1a925edc3cf175e38d2868c1bd21a21a826fac1e11bea369c5ed868e9b63337c8524cfb8d262f8c7ef8cdf0e3a33ec6d8515b8d5617348455159882e119c260508ba1161aaa8abcdff0d2d43fe16191030d25349e3488c711a4d44b6355846b22593f6e0dd81d51fb53f867f090ff0d25455609681430d2e18bc3555153940e3bac5118a36a2a3091c78950938d22013c6d44d8f8a7a363a6d2c1611b4934ae22f8d2a972f1a644c7902d172d446634b8bf5223144ce34c8d2d2266424a8a7c24d1bd53f763488d61185e319c38e8fdca29b373c1238d66a29743ec34185070b1545261c4839b0d4a368c8a3c67b0b9a3eda745c67b1d15451633e8fd6a28714ec350514182b60574741ce830d2d44fe3558ba5227b14fc6e0513b9836305c79d513981ca309289bcc1f1eb93d0e64586c11e8544d66358c151e212f9e5f38c22a2672fbc7ae513199be37aa811c6ab0b82408a897c5cd1b9144466e48453079d38c67798e31222144b635586290cfe34e2895c1691bc61a5c25486aea253029466e4cd588a63e8c6a18cd5043e3722893c6ad048a072c6a34cbfa1f605bc7ad4c4592d2316c45f8c5d11aa23d46bc894512be3ad472b8cb91eee3b1c6248c4513f23e6c65a90db117623444788e531282256c6c18edd189a27dc5088f7b1dda32cc75b8d89198a24f44ab8e591dc6312c4fa8a0d144e31cc65f50fd88d618bc79f4f6f88d63dba7fcc40d08f63232614c6af193a30a47fc4c43856e310a7d9ccdf1f653d1e6ce86929a5f1abc69787431e8d358e6b190fd0d21449666f8f12a247286483a8a169cd339a409d86aaa243337c85050e3a1c636a288fc6ad041a073c6aa511d88261a4a702cda31a393be66e2869121be308403d8d669cd310e42198f710c3604d434d8e6921f61c841b5869100a23be470286a2a237337c8824e058d3604e47024ef98d221ab485081d91df236a288cc62d20a538163529105082e17342f38e04a22f337c8824ef999be1a6c77c84b121c544561528e909cd339a43578135086644546a481290d2d445609a869b082e1a92889cc171a5d44466108ef300d63e12887c6910d5a07347828b671a8944366e78d449cd304d434d86a506d643ec20b86ad0d22014435287110d361a2421c85cd1cd2076435185071d12179c30d8439221938166e38e049cd31ab46a28da919be3744734510d8272371c702c1290d2d32c66588e04a1670b04859510b84fa0a04884cc7d0d5d441e1a48da8a16f42dc74951058d4a141c74a4fb39f663a22881c20d0d4538c60308f8497ff11ec5ff4e7f9cfe1a42728ce511c61317662e88daa193317446c4c5b98b64322637c803100a419c6378696a20315942b486b2a1ff0ea434780cf074a1a5287ec1dd0d5943ee054869106da02c434d4fbb9f761a4a85ed0bd0d5d429e2f590a69d0b1c8c7424d5b875a356a737ce6f0d4942ce8598690a01b18348064fa19f421aaa617cc2f0d2543e67338694a057014481550f782721a526cdcd9b0d3542d685a86909d3f008c74f5033a0661a5a7dec3911f79364e6c986929e7b3cf43555043a0861a427cfcfe11f3d3ede7db86a49a330eac68c4ca199421a3a87ace391c5941366e08ba58d061a925bfc5eb16fd39be2838e6f0bd6179c6d190591f6d3afe50e8a1f1d7e2862865cb0b162e38da65fcf9b196a32fc865869712d2419c6c18eed1dba32cc6268cbb174a27dc4758a0b198a288449e8a3d12ae330c72c904d21ad2f665ec8dc8a0f741ec34b50f3a1e61a6a698c5631a6143ce20b847119b143c6060868e9c9b41cc72686a2a1df0dac2ab858aa1db1a6c2468f5aa1d7395455e50e98d56174c23d8dc0a1cf1a6c1b8847d19b140be8178d96a1cb1abc6f18ce29a2724cc77d89349e6b3cd46898f36a0571a54638804f20563c1a75fca1720ea3afa871cc67007631aa7abcc6700623d5a735cb8f1cd531b603d8c6ca1c3334486b8a691e3f3bac667906514652f8e7e48c2e9f0b3e1434b4d9b8d0a366a5d2c8d111a623246e98eb69807300c5d28c269e6b)) (q (ReplayFast.packedGroup 6 0x43346be8c0d0d2e0eb45bf83b107661ab463882ed05de1a3c87d90b506de0d942c0831b063a107434186ab0502141c17882e7006234a46e281cd03ae2f845e38337216232647ae8dfb0c720fac5c18f8d1ed12f8634780311b8a0eb41d886ad216a1a6420e86af184630ec5f08c6d1df230848a68f5d183e416464d8d091dfe19741cd8b3f1f1e3d1c820811f214a103c79880f507ce30045c18ef49c174404346869b0d061aac0a091010d1a1a6c60286810d5e058434b815d0d32107472e86ad0d061aac28382ef0d1e1c7c17682f118e2382c34985ef081e0e445fb8dbf1eb2319c15c82bf07b60f5482c816d026e36a485a8f311ac62f92705d1010d1a1a6c60286810d5a1a0c177868f0062382c6b180a51a51382e0b68e0a9fa3058434b8beb1fa1382e17382f10e3e141c3578e0b178e058434b815d0d32107472e82ef0d1e0bb46388dc5216a0cdc6ca8f5d17d219645f68593063e0c5c6be90cd181a32641d68d090c722dfc82c839b1f1a37ec82383eb17062e247b44e0b9846382c29a85929c17058434b8c231c16421a880d10118ce349434985ef1b7f36fc34951018a0e301438f82ed05e20b9c63891010d5e378c7ad815d02c21a6434b841d22d243ec18e83151b5237147218d630b2a2f7461183371fa32fa46ca516982ba1a640b08697083a378c283871f05e20b9c8b48c910a6a0c247e8516982c21a5c8b4858f17ae3fa46ca4f5b8d360dc47ad4fd19fa2390a89fc6ab0b9a44fa602cc050d561a0c6f286ad03a21c7c1768c711f021a4c2f78cdb1b52319c67c869b191e390267ccc7105da379435681d10e3e3e043498cdb1b5217bc67c4f818d5a37940e880a71a5130166028c671a4a1a4c2f78dbf881e36fa726ce4d1f01422e8458fcf1f5639346224b979f9e2e5a75fce4d1d7d436e7d590da9aef422c6bb504b9f563934845904a9db33f3c7d58e4d1db132ce7d58cb29d9739347654caba11632aa653cfcf1f56329a623ce4d188d3e0e8458f829d933f3c7d58ec89daf393476b4e5b9f9e396a6bdcd7b1f9e3dda75dcfcf1af63aea8bbcfcf127945d672689f4a2e7422c5334c5d98ba23ca62dcc5b118145c662e88f4a2df3f3c4a04e8d9f9e25127abce4d13ed335e72689f8980f422c5345131a11629aa671cc5b117d30166f28c7105da1ab40e88da901561a6c3468c049e8f3dc410f8f30980b379438f8c0518ce349434985ef19b61ab413f8e409faf2bdc6144c059bca31c417686ad03a236a40558c7105da36a487d90f299b702ac34d841319b537966f2871f180a1aac3418fd71a4a3d1c3498ce3226243ec18d8371180e38fa898cd250d2617bc35586830d5a14fc177868f0e3e0bc417391311fa21abc66b8ef71e7a091c21a85bb0d3234b47ab4fd79bca301435586830d5a1c7c17682f105ce440435787111fae1a4c74690fb06360dc471f869b180f32c437985cd1c913a3634986ab0d061c7c1768c711fb236740528da89faf379460286ab0d061ab417382f105da440435787110a7e1c7c7eb90fb06360dc471f869b216e3a342f38389086a301a7ebc6ab0d060bb46388fd900e636a2880c50718e244047eb8d6321f636a2839ca21140e28f48394f479e8e1a6a898c6811fad3016602868d02861a6a602cde50d5a1c7c60286972262050c34d516d9d123a6485383c8a2630dc47d1841709813016097869b082e34f26f2cde5180a1a6c34181430d55437e0a8898ea23f20dc7e3911e9bcb301434d82ed18e237940558c8f21be36a4694913118ce390286fc1d10d59323e14186ac9bcb301434d8de5191e34943498ce321be029471f503d9ee2351a86fc6ab19624302671c6ad19c645ae13e86ae99c70b9c17886ab0a7e141c8808c910c4e173479e4c8f8d5614fc283869b0e3e0bb417882e718e2323c87d8da91ac644042ca86af1a621ab413e8ce31a02173479e4c8f8a0e31c42c58c8f1ac6335c6d48f7102ee351a6f2cc0502861a6a59fc68f168e2cfa602c2ef0d1e0bb46388c051bca1ab40e8916b015633ec6d48693072236e28b5cc050d561a141b890f29bcb1aac34282e70a0e0dc429f8c8f0b9a3cf2602c68d0d5a30146f2837121e537960e882ef0d1e0bb463880ab19f636a434983911b7130163568c0505de1a3c17682f105ce31c428383711fae37948b58179025e1a5c86f8d25207a36e286fd0df1b521a646b181d7039a123420e91691df145ae1b890f29bcb1abc61d8229184637946714fd78a0e3f5c8314cf998ce349471e4c058d1a1be41b890f29faf324429a8fd69bfb37f47448c0519f145a62c78bd717d2308a7a3c3710e3e34947a351019a1a418c18e859497cb10d438f82f105ce39246e3831f054230042c98be52202308a8a9c1211a41418e34090629f4b1a3c0c580c51e0134fe69f869aa1af422c5088a0d144e28ec6618c3321ae3e94534912322a543a6874853b0d55459e68e8c22a2cb379c7a84dd78bda375a6d5c53b1b55458e2bb8f50998333044594e0d940e41ce50e90e1a11643826e9c36b0d1a1302632ccbd18c93f4e7f88fd30d25432662d8fab1f9e393484588bf11aa23bc729894112b6360c7c38cb521b622ec46888eb198a24f44ab8e591d9e31344fb869913223f1c7718eed189632cc4fa8eb7141a361c5108e5b147a3b946198edb188e2874870ca3921c1) (q (ReplayFast.packedGroup 6 0x6ec6f9805f022a410c7b086a32136179c8824d618d2e44a475186a50b9a1a84778850919be345c6a28c0f181207640eb86a31de635846c58fa10d1e426c0188f61029a3712632cfa50d492fa65f486a499a3330c6689065146d3c7e8988ed9194e287c51c8f1f18ca301c8b990d89f4304c434b509d803a42725f4c69917d21ab4816c6af04f209f4355869b082e11ec66e8c8d091a1a5c29d86a1082e11ec2e6902d02521a52816cd8f18e23a7c5c4c6e100e92fa65f488c91c5e38cc4c786990d5e207463886ad04f209f413d86ab16161a6c4e385cd08f6105c6e08f3f218a33745ea8b890d2623e48168f6f1ff2430466c8d530d2e25a46f38491091e1a8c1b9885120ce076458b8e3702521a544a68fcb072239242178fa11f922f8c1e78fdf1a3634b42f48c7b18ce0a3c82b8c271e061a3c5d88b49195231646598eb71b0e396c7728edb0dc201d47c78b651a9d3e3e4c789690d3240b462e8d791d1a207434b90671f1e436c62d88d511de394c8b789611d6a395c6248cd712b6360c76e8c4d1eae284445d88d1172e312c8ba8a0d144e311c5118a3d1d7e28e466891311d763b1c76b8f7b148a31cc4288ab715ee1abc3508a170a123b246ed8f6d1bea3e4418083051c9616547c68f97180a3d9c628855a97131abc356827d0d36105c13c86ab0b9a374423d8dc11ee21a6466e8f3f0e222fa46388c8d1aa61234248848f1bbe1a5c35191050a0e3edc2f385eb1a8638ec0948695086a10bc1e78e7b1f212fa634c86ad0d5e09e413e869b0d56105c7b781310d2d2d960c28b649f2330243578bc117ba325c31c863b1f223e54301826b0ade2fa45f58f4e9ddf350c66f90e2a23f425c88f4e27996a436a807d00f21ad3e3e7c38f8e97272e3c5c98f5c98a328bc2758a2c9c971a844c78ce311aa45c434c902d11de332c746895f1d6a395c6248cd71f0e32d486d88bb11a223ac664916f12b6360c76e8c4d1eae41d46bd8ec71dae285c7bf8b97189645d45068c9914423b6c51e8ee51866396c6c38eb719663bb441b8835066a0cc47254b9197223142845d0552115404e3578e6b20253ca65c6806b1fe630f45a24b7d8e22350a760cec10d1d43b623590ec9d83008c68d85cd1d821a82856c9910d323f1c7cd8cb521b6316c46a88ef1ca645bc4ad88bb11a223ac662917712ae3b5476e8c4d1eae35ec62e8d791d1a257c76f8ed71da6395c6248cd71efe407c55b8e5921923b8c6378c4b1f5242b28a2c507228a418c2998c909c17382c75b4fa58d5a1a1c35582810d1a1a6a828ce591e4f23ac8668956976b1a6c2398cd89d57356409f8cd89e1713542698f0b1d562ed461386251e4d3ec63558473026204e434b8fa31a8a3ec479885bb20a12cee34780c118e23bfc00d80311e02322c3558cdf0d3611cc20b8cd9068e2e6c6ef8da91b8a1a8c0e681d716762d1c2f785eb0e760dcc6108f4b1e2e04c45a98b5101b6042406b86970932123424b86af0d3201dc07480e71f4a1a842e5853b1b56131c7db8f3d1c762df421a842f1a6a114c5e08f29051a1aca7d2c68f00363e946a78c2500ea389c11780651dde084c35850478d3611cc64650ada2ea42b2818c803100a01ac8184fb18d563cc46e4841f1f61340e1a683471a063f5272ac6291a5d2d165a28ea6a013092c8044e518c4e3cf2714ce290d253b0e28486ab0b9614ec30c86691e793b268988ce311aa23bc729916f12b6360c76e8c4d1eae283451082eb1722425c6548ec91db2329c75f8cbd18ca28e46679173180e3b147618abb1d7a39446528ab915de39541358aa897cb31c47f087191fd936ae6d586aa97ef3e54834856e96bb2d746f94e31885e35140eb8e30a1070d1c8414cfd99fa38ee6b181d10b29420e17482f7069a343484150e383b2438a818c803100a40c486e8e3a98031a640b38f689b7f36fc76d4f479d6e36fe6df8ee49f1f32d465b885120db41b47764d619ac21a4a775ceeb180d31b66598eb69f43337c7d08c2ea0530cdc8148c6ca1eb43d434c51019962105c71f4eff9dfe0bbc34791010d4600cc1768c710d5a07640528da89b3b367434d4fd79fae1a9259fcd430e1e37aa77fc69b06e21a9460fc69b0d1a43ca8a6c68d0d4936761b88d9c9d03303c7405101a2021a927b4c6991ed23a9a6fdd175141a37ea77ccb6f1e0135866968d609ed304546104cc7a2ee331466388f91fe2361a5a7c6991be62d3a6fdca271933311c5118ebf21c328f461990e0969f3a9c5a78f62a23f20d4606911f205142c688f8c229dd33ba48b94be1989a3d5a706c8e31fc62382725c6a1142e392c7064c0d906e31b441a4e0d94423832866ccc522ed34a66268c4b1eae34a2705ceed196543561c490d4a23b312c8ba4d29a2ea435a65fd11f10693b867718ee1131e3b947f88dbf9b0e396a7a1cf430d1d33ee0188f16980b311c5118ebf146e3c7c5198c071dd230b48b98abb1caa2ae4728caf71ca144061768c712202301405586ad03a233ec6d4869318ce17bc6df4c05a202301434d86ad03a21a3434d8de70e3e32fc6468d292239440688086830d1a1aac34d81410e3e4404346869b180a1a04357815d0d3239740b08e0b062a43346be8c0d06361a5c1d68b7f17c21a4c20783911eb20f6c8204be18e3e4404346869b180a1a04357815d0d3239740b08e0b062a) (ReplayFast.packedGroup 6 0x352c64684170d49352e34d8d4b082e1a926a5cfa51a961a6c0988c711bbe1a8c88b84351dde1a926a5cb171a953bbe5fd8fa51ad631c4751847b0b9a3a4468d8b891b1e3cf43358eef04a63c146d480791b72353c77e868e9ddf3dc46a28eef1b6a38ea6a5c69b17f63e9423d8693081a323424e849f1a921a5c6ae8d6b18e2352c0948e849a971a942e6869307221034751847b03a23c146d4807918ce36e46a58f1118d644d43478b890bda346c74f83d30d4239ec5d68ddb184e2e2c27f8f0b1f5d3a164a686a515ee1a6c23d8bfb0d2610346a4869720ce3e94646849312d20e4447c8d6b18e2214458589c71f8e38bc40e8ab721821a8c0ec8e85216a410c66f85e90bda1a3c82b82f91f623514388814f026230a447088c9222a28646684fb18d4a173434d847b1f6237027d2cfa50d49340e3558dc90c5204a434b4c6f966e1a5a6b5c69917f61ab46b5869b014a0a0414186ab0d4a173488f8c6f069a0d1c80386a11a0604d434a4d03868e0d34355869918e211dc17982f71a063f54801868f1b1e19548af801d1ab531be6b5869b18de04d434a4c6f98de1ab46b5869b05061a940528ff917f61a64140911f0d56173423b8bd51b9218a4096869697ab11dc6388ddf0d462fec5ea91451796349c129825b039a36dc7188fba98df35ac34d8c6f026a1a52637cd6b0d3604d43568d6b0d361a945fd8ff904fa0a041418699223e31bc63880a51bbe1a8c2838b0b162e38bc3558c9d1c6e27245e88cdf04b6388c6d480310d1e34646d1812d21752f464a686ab08ee32c46388ddf14861a8c35285cd0d323a845e88de11b5643547988dc90d421074312869716fe438a6f0c6ab08ee1a9420788fb0a0e173455b8af717aa186c6f08e2120ae443c73590131a1a18fc2ca4de18d56186c5ea8477081e23ec2e685e70c16415c8878e6b1bc131be63880a51bbe1a8c3558e6f026a1a5409690baa23f1a6c251812d0d2d443e35586990caa0d1c638910f1b9e38c47dd8d450c362f54428881d223d3eee6388fbaa23f1a640eb911f0caa31bc80f86ab131e3cfc63e86250c4e198433186971c1a308c5788cfd026230d465286a1143223248458c20a1c71a8c35590e31b8237246c785830c4a2e2400e868f1c0613846858c2697a31aac6b18bd10afa349c64886271a72443480950e3a1c61aaa7ddcd8f0a763fcc03a86a105d6007434750e39a463a1c7f94d6b82f61a9420b869917f6124c6ac8c8c9ff32fec34c86930d4a103c7d286ad1ff20a0434d84931ab232327fccff90d2a35ac09a869a9d0b1a4c352840f18e23a14635834b21c535ae7fc86950d4a1aac349840f1f4a2fec249847b026a32327fcc6a50d5617345fd8ff90d26103c7d28c7108ee44a46b590c10d463eec34d8c830d423a7c7ee8bcf1b1e14cc5c486970c52128c7f3cfe721793f7635584770d260e442078fa518e23f2c6818cf11fb9320e34983910d4a103c7d28c7119063bc484185f90bda3f727ddc1d908ee1a4c1c8840f1f4a31c424990471ba6438c6d490b50bda319c3478fdd1f760bac67886251a3a3fca7fcc6930d4a3e94356827904fa1aac34d84931ff12fee3578bfb0d5609e43564bfb8d5e2fec34d827d0d5933ee34980c719f533464c88d7b18ba35e4746895f1dbe3b5c7cd8cb521b6316c46a88ef1ca645bc4ad8ed31cae312466b8d831dba31347ab8a111ef622ec46888eb198a45dc4ab8e591dc6312c8ba8a0d144e288451e8c3319a2432478f8b911be93bf62e6847b0d42142488a82a505263bf25fdcbfb0d593d1e6598f46a13f0f3c7fe83c91fc21a3c68d909e97f71a942e686af04f2319423d8bfb1b8214cc6e490c504fa105c5f48d6118e244a46468cd91aa604e46f38b9b0b0640b474a8d1719be30246078bbd1f32114c1e78ffd19ee3f8434786931c1200c412c8dc51e96052478d4bfba18a1abc13e8c651ac22cdc34b8bfb17aa3dc435284170b9a11ec66c8d530272160c74a8d1717fa303c64a90110c463e4c5c2509f8066427a5fdd0c50d5e1c4413e82790d4a105c632847b191a33646a98b9b0d4a105c23d91291ee217346388bfb220a1a8c6ef90b51dde42443494bfb97aa3dc435286af19be2fec6a18c9503b2075c31186a31f263e542838fb71ed638ec5e48bcb186a2f045b0856ea18b1abc13e82790d4a105c2e68d6108f63194638843b086e43148948c8d1b5637246c781390d420f3c74f84531ab72e2434b4d618d5a35843578c6518e209e413e87111ab63ec623d86a50b9a372434a84170a761a8474f8d8f183e44a4646858317121a5c7f5844f17fe3cc26adc69508f61a9420b853b0d42173474f8d8f18e23dc431f84350c3610bc60f9129191a354c7778583171201d46f386a31d2a1a5c2f38cdf091a356c6e38fb11e66075c7944d618d2a431635686af18ca11ec35285cd218a105c5f48c7104f209f413d87111f96370479f8f7117aa10d48948c8d19b2354c7518de7173635846c58e9f18021a5c87e8453079e0f4c77786a3220a43042838cdf0d26351459d8d6305d60a3c1488be69ddf07647774c01971206dc0dd8c009b1710d435285cd0d423bc42848cdf1a2e35146078c09177a076467e86a317ba43046c586931676413c7cccf99095535866f386a5082e11ec8948ea30b9a123434b8d611d3e04c45c481b71a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e946d98bfd0d2e11ac61990fb19b12ff609486949973170c2f58e889d33337c7114b37986636cc59b86970d4a3a6435686a522621abc13c913e9d3312642348fa5082e0dc47a850738d42286482a9072976f255c4688bb6966f04a434a4c3382f636ca89fc6ab08fe44fa6d9c69b026a1a5283aca2520ea2862898d1310d5604ec34a5131a26236cc20b86a49bb3376479b4c7fa1f602947a84db39b6631fc898847b1f4a1ab413e8f649b671a942e68db31ee21a548988c33091a1a6459b8de718fe3a6468d8bb521ee014423d8fa50d5a1c446e88cb91a8607340eb81d918421a8c860910517fa179c8088d090d1e031c0188f1b1e963bec0a491291b8a0dac6c88db700ea18fc0358f3298672cdc34b4c7fa26231fc20b86a4a06b376481a4eb19a1a444a6ecc1b71bb131fe63f86a322621abc63790f708f63e943528e6f0b9a3ac434b8629075a3ee41e74eb182521a5263fcc7f0d4931be24c8c6e98ff1a54028913108f6105c59b86af0d2e12646e986ad176a3e947b2817d1bbd3a668988e99082e1a9274cce99226211ec7d2817b19193efe7df86a49d332cdc898869721ee1a5423d8bb51f4a1ab435285cd082e37441e48e9919aa07643518fbfa14e4412889c6af0c52444c8574db38d4a1ab434a8051226211ec7b88bb51f4a173420b8db304823efc63f86af0e220dc46e88fd91a8531fe34b8fa50b9a14fc63f51318d2a04d434d50158c4a4052661ccc322613ae66248cd6a1c3287487050b18932130284bc835212e42c262acc6d1b0d384e7098c551d71385635786531c2930be3498f59185e3ac270ac6af09463852723c4651c8d2ed65da8c330df21aaa619cc33176a1a4c63281350d2a0e448374c3398661a4c20786a498671ab45da8135176a0a0435586950c361cbc13e86af0d263e946328c330d2e04fc34a86a522c20e442f4905a986704b45dac6931f4a1a6c2068bb498e731cc61990651475403e3518a45201d2ed63528bb50d2635646ce4eb19d6238b25dacbb502762ed46b8869516b204cc34b4bb791d643325dacbb50d5635c434d847b1a9204a434b51618d4a1a548b083910b9a38745ed8da2976b35c434a8b590d2e04c4349869b0d2a1aac5da837308e6354c6b890470d5a43ec5ac869718ca45845db86a509261a6424f8de70d5611cc7618e910b9a1a843478e9f009e3f945c44b598d36117c5ac4bb7976e04ec6794c4b9422312c7bd8dfa9bb301ac03a4cf3976e35646798d709b2717348084cf38d5635240948696976f2edc6ac869b1ae2323424c81330d2d2ede35586ad0d261a942f786a303b21a6c6b8869508e6352434b8c6522c22ed45db8cf30d1e0e846c98dcf1bb217340988bda9bb31a942f48dd9184e18948064bb78d261a6c34a86ad1ae2319413482790d561a942398bb50bde1a8c0ec8d9319e61a3a6b8c6af1ae209e43564f538e623d4a6b8c69b0d5611ec6b84e918d260e4c2e68f5918d63a447fe8bb705660a7c73d86b30a0218626b8cd710d561abc63286ad0e221a946c990e70d26337402890b3072631aa873cc650d561ab438886a51b261a4c66f85ef0d4607646a186ab0d361a4c8738c8d19ba014409c8f710d560e4c2e68e911d4a444468d8d8f1ab5364e356869b0d261a5482383a122c2379c7838c631b263dc435181d91a86337c10482051eb2120434c8ce521e935c66ac86ad0d1e35c4355805d0d2633746a990b521821a8a6b8c6930d561a6c34a84730d1e013c6a98cdd0d5a42d486086a29a97402c61b8fcc98cb319437c8d4b0d563bfc34a8c650d5a1a942e6853f1ae2049c34b50499ac6412286fd0df132141468288ee298cb352c632869b0d4a105c69e4d4b9a961aac37c8bfa996b31746bc8e8d12be35ec75a8ed11dae338c7cd8cb521b622ec46b88ef1ca645bc4ad8d831dba31347ab8a111ef623444758cc522ee255c72c8ee3189645d450690d7144e326476d8ee51cb6361c75b8cb31dda200c402830f06223f125fdcd4b0d562fec09d869497f72fec7d28d6b0d2e1a6c24c84710d4a105c6464d6b9a9604cc3554d4b8d5a352c6b581350d2935ae6a586a50b9a0a0c14080a517f63e946b58c7108ee3bbc34b8629221637245e78d8f0a763dc43508c29069a0d1c17982e90d1e4514831801d0d4601d40ec80331fb606140518b5d1abd30a65fd8fa51a961a942e6847705023bbc34b86291b9210ec4a68b0b04fa2bdc7178b1718520a0c885853b143214cc5e78e1b19c6259c0528d6b1f8e3e6c40e8c7110a23a8c65a90db1176235c8b88f69082e103c4e4869311f63fc46ef8d7911de1a8c5218e8d1ca6257c8b78eb512b6360c7668c4919ae04fc46488d111d633148bb89571cb23b3c6268f5714222894856911f1fcd3da66a584770d4a1734777869717f63e9414086291b9210d477b8d6b02e604fc1e78dc7075a17cc7378e110d46337c2f48f689ddf04b46a5c2411a962fec34d869708f61a9420b8d489a972cdc7d28d4b21f643cc3524f698d26076401d8ddd1c52053c6a24d4b9f4a352c1a390f30d49352e34d847b17f6352c34b8d49082e1a926a5c69b1a963da420b86a49ed32fec7d28d6b18e21a6c87486a108f6323468284931fca2e2474f85cd0d49352e34d847b17f6352c34b8d49082e1a927f2cea3037606dc7f282531ed1352e34d847b1f4a) (ReplayFast.packedGroup 6 0x9e471b8f131ee208cc80290dd072210346438f311dfe108c2258dbb1d4d43766f384990d5a3e8c6748feb200a076452186a303ae073486e81d1156e123434c8fc71f361abc4c888c91c36338c4a689c71d4a1a4c47d8ff1180e1a9457b88ef12be1a3460f84171ca63ad469e90fb06d6256c72b881d10a2360c75c8eed1c4e3b746598c6d17c223446c38a1111d6396c86689591dce3b947718edb223a311c5068a23144e28f46618ef116aa3cc4211844b1d4f3a9c1e88d1b16ad2d566718c0712be3ad472b8eb91af63b1c76b88ef1ca6256c6c18edd17c228447bd8a0d144e31cc752839907362d547fb4ef18d4a141c77885cf16fe17fc68b4f5f872210347af4e9599be3a52883cc67220d38260e88e0899170e247384cfb891a4562704cd6303b236d42c751678d5e107c2108da322cd399e733841d21ef39a42244f079ee204847834b5f9f5239327dccfb91b45382e7058d86a03308cc7b04c879ee204846434e2f9fc20e6484e4f4798e201447834dcb8616308a802cea518e201448024f2b81ee43d286bc42d077e3cca62ace591dce25a472d8e1b18a9313e62e895f1d6a395c65d88ef1ca6256c6c18edd189e35ec7638ecb17c228447bd8cb311a223ac86689571cb23b8c88e8a0d21ae289c64c8f2b1db6372c7a34cbd988233b2653c0bd019630927d3cfa70d553b666f381711919409681286aaa093319c07d8c6a96af2d5c8244e6788be399a651c1330d2d37f66fe8dc49be337c434b4dfd98ce37f2606c01d18f13a3e2388399054a3a3a71cce390d312d6e5ad8b449ebf1aac8889046a0932d6c03a4d5b9d3e356a747c5cf1d1d3c8e79190491e41334e35286851d293dbe09a869b02521a5c2068f6e9faf3f5c6694e339c66334a813c6a5184e368c8134eaf9d5e3d7a5aaca1914422d546108c0d19463b646538a1f147232f2669ccd31f4a38ba784c8ef22e1316e45d8c5aa0d707341228d469d4b1a547528ccf827604d435586890d3532f665e8cce9d4b1a54752813b0d5537466e886a4a24344842f786a296cf2d9c8358f08a0e713b4277858aa0d7319c6354dbb8112095c6dd508f8d2e423c6134b5596aa41ac83950dd9006201486e901896b72d6c5af90e49c3338641e7508d869631aa752c6951d4a04d434d4ea58d2a3a943528417026a3572855d0ab0d413a9634a8ea506e204d434d4ea58d2a3a9409a869a9d4b3a94347869500a243ec84686a50b9a1ab487b841708f60dac85a86a30a0e31dc8828fb7197245b43498cdf181e346c70480c7006233ec64581cd03ae3d2c6e28b3d168e2d4c5a88c21027604a434b8d09079e3af412b814f16ee3e8c78d869919263bec08d8c6918be30247f180ee9d7b1a5c68486a5082e43ec7898f7104463af46e68b411a0641f43508ba91bce3762752c6951d4a04d434d4ea58d2a014484686a50b9a1ab420b847b1ffa3a9488486a31f7e0eb40948696a21311ec35285cd082e3ff41b590fb1bbe1a4c09d813502521a5c1da83ad1ede375c34c8e95048e160c8844ea58d5a43dc7528ded0d4644948824ded83b2351a752c36b211a11ec35284170d2a014487d85cd0d5a43dc7b88ea50b063a5468b8c0f1bda1a8c7308d9302521a5a6f6c1d91bbe37b4349514f9a1e3d32807ca19142228946398a0d20d6403a846c1390d293bce779908d229d3b0600d8ec0995710346ae4ebf988e3afa7bec4171ab9403e839900ea0b341647be513d8d5611fc89e516582b645927a9c69b21f63d4c89450898d5617048444ccf999e32ac55d8ec51dd236046664fc58d46290c7e28eea9f133e247b95069a0d230d4698500f984241ac807509da13a1a3a775ceeb146630b477490eb1f0543de34a81390d2a2ed435290f70d4636cc356820d082e07640288bfd0d2e30cc8988fa508ce3d9424c86af04f21aac87485cd0d42335484f4ebd8d5611ac6d54f839f063af2655ccab167133366669172a2e345c46654c5d98ba35e2603d1711af1316e62d88d69977316c46a4ce399c62352659ccb31975333e6678c06989f313c66b4ccb99963a326bccd791d193326664916e9ca7394c8b74cb7996e436a5ffcbff0d55446e344911a9bf337e4352516da2da1a9288bc689222d429e85386a4997332e43524f6f9ede1a6a876d0ed0d35344e6898ce897e32fc488c515184fa454285bcba5216d44163449104966f04d434d4b3f967e1ab2678cfa519e1377e6ef86909c9f358c72750f78d4a36cc20b869521ee04ec35550f7a1ee2ff434b86a50d2a36cc89886ad166e1abc13d8d90966f17342358fa50c5204ec6e44d91956e3e946d98bb50d5a445c352850711922ff434b8e1b19c623548b885cd08d636444b38695166e014440e8c33138e44c44a78d7b1c5e1abc7198279161636ac8108af719724414860916d0d4228646c785330a722d042f388fb1a3630dc1d68b171b2635e403a909f079e38dc3478e8d14863f845d38bab0062257c4718ca91e963d0c6998eb511de32b45a1818b03123b44729900b20d640c476b916f20e2329462c895b189232dc6c18cd721b63dfc45d88d111d633148bb89571cb23b3c6268f571422289463788511c12371486481cd1b86437c84b9055209531be6d98bfd0d2e11ac6198d529b231a946d984170d5a2ff434b8db31f4a364435582790d5e31bc2338c7e9b23)) (q (ReplayFast.packedGroup 6 0x3a941c88d850d4a1a5c75286ad178e40cc140827d0d561abc23285cb0a7631f2876c6f322653d7e7af90ed1de12fce5f98bf920ad40de50690369b0b1a4c5e390331b0a050c35590330d4a173c75287250d261ab48268683214a41747d94d859d4a0e64347804f014a00c435285cf07360e2439286ad1b0a1a6434b841d20d6424c6e281d71f6a359c81481430d561874826506b9d4a0e64052839b07121c943568d850d321a5c20e906b1f6a359c191832b067a36bc67f8ba502861aaa7dac6a50b9e397488081430d5614ec3418fb4a0d71a3c02780a500621a942e786ad0d323a9420e90451ace397488081430d5641343418dd11aad40ce5e3903302861aaa819c6a1206641aa69dc6af1b463852819cea507320074347506b8d422f1c34986ad1b0a1a9434c906b0d061ab45e386991d4a361481986af04fa1a4c1cc868f00620e6c1c486a50b9a1a5c232841d1fc23d5482e8e891a6a337c6078f3f0c9e39dc6848d3b0c3a355c8528ce71e66453c71d505d8d262f1c0528ea51b0a1ab435285cd07321a3c0188f5519621a6481986af04fa1a5c20e9133227641727aac3990d1e345c7aa8cb119be33d2819c6a50b9a1a5c232841d2066397c33d83bf1a2d41ae75283990d4a173434b841d1fc20294835905d0d1e00c43528ba5009e427478086a31742179c7aa8c191e4541ae0528ea507360e2435285cd0d2e397425186af04fa44cc8808ba51d26345c60781431a6a09f42e6869720d644ba5e3c6990d2e1a9434d8d590d1a105c7b24fada06a01d2760c02322863b026c2cd850d5936d60ec8db49b0b1a946c28ea50a12141c35086a303b20e447d64e679ab2399a723ce470d55405e6ac9016978b2f145e34b678d3635641b88cd89ecb1a6c2468f64a16b0dac348804f21f642d43564c9b8d5a373c64d5171a0da45c25b1cb6316cd416682c90409f3319a47cc50d78e4a435a723c67d1c8d3c9e793868ea16335648584c8b99161a52745ce8b0d55405680a86aaa02f103480b4fff9ffe3a92675cceb1d4939c67388694a0530ccc8144cab99561a6a883d0fb220d412666f90489db33e9476c50a59ee24292695cd2b0d2945468a886ac9d433a847524e779cee3a9265fcf5f19b93bc6778869a978f2f1c65f4fad8d263eb41cc868ea0d702947c48ea50d2e11947f0841d1ee2186c8358c0b1be23ccc71f86f320224164625868f00420c643498031009e3c0403a81892069302e6058c02a2d71a5c752841d206645ac3564d4d8d3635646a64ea7825a1a6a62dce1b18b539c677f8e70988f0a0413e8c550d5d32fe65f90010d2132de7c38e27196e311c4284c4b881e0e446e34eff85da3bfc3484e7188c639c26dfc1211e7137e629d8df89983264434c8ff118ba257c7cd8e27197623bc729895b1da6395c75c881d1d763b7c76b869712d2419c6608d831dda3b745db8c6d17c23b8c6df8c4a98ab1aac314912e976f32cc5db8c54988f40047764fad8d4608347d65137a26e359a82ecbf120713c367278f0c9ad31a442ab90c29c8f187429c8e46985f1a446cf8f0c9ebf1a6c3448ef0a19f048486750ff858243fa7decc6705823c5a64ccdbf1931344635584651c8e14e4688512f8d5611b48974d29929e04844a65001906e400441a4f27831e0164780506d9f0e389c45d88d111d636247f88c6d20da1a62767cedd1d9e263c72c8ff11e4d43865078a07144a43828b8cce31f0e389c45d88d111e245c44af8eb51992256c6c18ecd1d7243344ab8e591d9e3b846944c3980b230e281bca231442448c50351039ac6155c8818dea9c17358c6e78d46a1e30b2c16190f10d253b567cd8e27197623bc72988bb11a223ac866895d1b063b544b389591cb6419c7054ccf999e408e81181351ab21a9420b8cd8a047408c1b586909b7f1a644c88ff11b7d408e87d813902521a5c09a8d590d563a94090811d1cd21c841b59023206e408c3568ea50d561a4c5da8fbd081a3d7c8238d3f0b92379c7898cdf185d40de356813902521a5c36d8ddf0d461a9488284170b9a17ac2f3903696fb1ab45be8d54a1bb3554867911ba22e1a8a69ec6a3034a34f27cccbbd18123e62858c67f2161402680486989a7b1a8c0e78fac9dc33b8c770899120da31b283aca1120e941661c4839b20b136ee77886891d4a1ab411e824102661a5c6dd8d3d1f46351c0ec911b0d4536ee09986971de2090411e86890d5a3c4c7d18dbb0d493bc6778868d0d493bc67788e9b21ba337c35586ad1d4a04cc11f82390d2e34f47d18d4703b21a8c35285071ad13bc6778868d0d493bc635586ad1de209e435286af026641746dd4ef1a1ba1ab47528ef10d2e311c7b8812104ba09547538ea51a7a12346f3845f200a337c7a98cd906d6441c6d48e3d1e563892623cef1188e1a5c77390dd19be1aac3568ea50dd23c5469e8de71f4612646a386af039a07640eb8229044e369c61086a31be62d3c6f78b750d4a309420b90f30a0e082c7a9836b1bf93bc609986aa9dcf3b9c34686a49dcf1a647528ee70d2e123469e4c479d4a1a5c2468d3c9dcf04cc3554d3d88e23234753c4170d49437686e868d0d4936ee6ac84171919437686e8ea51b761a5c22f8c8d082e1a926ddc1330d5543766f38b0d0d562c5c3568ea51ab2051c09d81330d2e259c2468fa309322cfc3578e3303ae) (q (ReplayFast.packedGroup 6 0x17cc7d28d16a25b45ac20b869a9e933a94623861b22d61a6c34b84990c523e947a490bb1b45311e8b5869b0d2e12647d28ea508ca311c20b8f50988f311c8b5869b0d2e12643148c651f4a3a9423282411c8e3bdc89685330aee459c7a48fb91e71311e8b5869b0482333a8b5c6ad050645ac09a8ea50d2e09f435782811c8e34342108bb518ca311c31486a51f4a119471a8c030b9a456c1cc85750d1e00c47aa4c038d5e17e42f986650cda300c84a516b9d4a1a5c632827d05021a942328fa50d5e18a477b916b182239d48b5902717f23a9434b86a508ca3e94140827d0d5e18a477b86970c523a942328c6909322cda608d0271d4a1a5c5da8c4704fa1a947d284651bfe373c70a8c111cd2382474c8d44982331947398696a04f3a9434b8bb5188e09f414086a508ca3e9435786291dee368c6ff8dcf1c2a409c6088e20a04f09f435786a51b4631947d28c27204e16ec66f8d17196204d47508e34a2d73a9434b8bb5188e3dc413e828116161a9458b8fd708ca3e9435786291dee407c7238ab722d626446318ff11f8e259c20f84311b4625346ff90af1b9e44ac24c844d1c2a36f44e488051a32309c8138cf10b76337c29f85331bb6350c40e8cb711f607640488eed0d46290c428813f1192313a68cc6a51b9e38546088e20988f1a947d28c469ebf19446ff4e159d4a141c6da86a3041a3512847c6a50b9a1abc2f98e1d1a2e30442ba8dfea2d71a5c8b586a51f4a311c356516b8d2e3a942328fa50c361ab413e86a522d61abc8478e151a11423e34b8629094617e42f9908e9b7f3dc46df4c6398c643ec34b8699014a3d7a6c2c6830b9a3742631cc630d56050c7784c638d4a318c6c28ea50d2e1a642328d192142454c86786a31f0a128c24690ed0d5e1a6c6f191330b9a44041e783b5075a2dfc85b50cf9d4a10748678f30a2a73a948a991209f0b1a5c6c290a11a321a946318f850d5a141c75284650d32107479884491e763d740908b931b9e2fbc6a386831fe6343c5e18ceb0c5217343274f859d4a1a5c34c841d08ca3e14721862f18c61a948508d191b0a3d747528699083a3cec675c6af0d5a141c75284650d3210746758dcf17de3cc4224812117260d048908e0b1b62351c6118ddf03a2075c5e782f917a61a3c77a8f210d0600c48398c1d1c7637145cc8c9b177e01ec5fb865ea143346434b8ea508ca1a9463186ad1b0a1a6420e8f710c3a448485086a3191a12343428f9d1e763d742838d4717de343c721862f0c7e308c6db8b8f1ccd343e6878b951fe638ea646c6ad0d2e361463186a51a323dc489090a10d461a6c34c8f7122423a9430e861b08ca10746468e3518e22f1c6ab90bf1e763d3c89980f920892f1e7528d3b0b9a1a6c3418bc7196244ec6e34bc78d361a6420e8bc722663cec7ae8b9317de308c7f991551e79323609a869aa277179c7528699083a36d434190b70c3244cc89d51218d2644842078f589a331a5c75284650d4a318c3568d850d32107468c8c8d1ef21a4c6908d2d1c6a3dc431685bb18e23d1c7b786851be2103489090171cf631ac8838db50c313dbe09f869a9ef3323434b8d850d323de47b78d2b1a7543b624690ed0d3534ee09f869a9edf318c7b890a10d4634643528ea50d2e1a6420e8f6f0d5e19ec2518629217634ec82950a1a1421ab27b7cf790d2e1a646c28c630d4a34647b78ea5083a2ecc60a8de317e234b47f180d91e32337c7144c15a20204fc6a64e298d4a3de42838cd3027e1a6a5d9c6830d493de635286831d4a1a5c34c86a51a3217347a38d8518c632347b786ad08ca10747bc8bb3082e440434d8e5d17e23f8c71486a3182a309c6348d0907c240fc79b85071d96075c0e68bdf1e7239c46388d1b028637046d58f891f5a1a825efc41b0d2e3a942328699083a3cdc5bc86ad1b0a187431f8e3b17be2e3487c4ecb98c61a9434b8ea508ca1ab42e686991b0a34646468f6f1ef244047a3841d082e1a6c72e8bf11fc638a460a8c2721761abc6848f37207e2de47198c690c5e263c4b3894d1192386c67188fb180e257c75a8e5713923ae46bd8ec71d9638344778e5312b6360c76e8be114223dec83a841b1766306c7b8861d1aae42fc83c8d47212e082c8af90cb04da2bdc7cd8d4b10a22aa46528e271176234447590cd12ae3964771911d206e330c75f8edb1dca396c6c38c6d1c26328401890929987290c51e8cc318e61a8c51c8d771f8a3ea46e54c1b9d4a1a5c34c841d1b0a3cc260acf6f1d4a17347a386ad1c521a8c60a8c1b0a0e388a7bccea50b9a3d1c6e38c1507ca306c71486190a0e1a8a7b7cea519623dbc2e68dc7182a306c3418e1c9edf041c7b786850d353d1e1ed8c4a9edf32c40838d4c991b1a946468417026a1a6a646cc8d026a1a6a646c6a50d2e1a642468ea50d0a119409a8c8c9a331a5c75286a51b0a1a6430d8d190d0a34ac7b78f469a331a6c09a8d18a19f1ab475281d9219d3466752861b08ca10747984f478d263a9430d869708ca1a946c28699083a123434284491e8e0d1c8ac4f479d4a186c34b84651b0a1a647a38d2b0d4a170c3568ddf0d4634642f5868f1ef23c746dc86a1031a105c74f8d32a1ef43dc71a4c639b0a1a6434b8c6518c63a9434d8e671ebd318e63286ad1b0a3a9434b8699083a0a04355813518c52f1e0a1869a9b0b) (ReplayFast.packedGroup 6 0x2df435686a50d361a346da81d11ac642640ec86a31d82105c5ad82471b7e334c2f38cdf197235642e681d7039a1a5c7978d4d1a123c4c79a8f8b18fe3be45a0914298ff1a6c6ac86a51de21a343568b7d1b6a334c66f81d11ac60764351841716b6091c7978f350d2e075c87d8c7f2296382424c853920d2439411b8dcc96831a5c7528d590d4a01d40a390351d162d046f3841f1e6d36fe352869b0d1a1ab46da81d90d46105c5ad8cd319be43043498cb90b9a3a946ac8c71011a0144027868f073204c434b8f2f1a9a3c4c79a8dbf191638e45a08b7f1e4a086c65e4b5b8262318a6f3cde716b53be60a38f351b812df65be8ef9176a40aa5bec6ad0e2240aa77ccef10d4a1a6c3468ea51ab23be45be8deb167e35146328f2f1b5604c435084171dee1a8c01d8fff1cca0e6c7834fff9d4a35647ff8e2f1b7d3996752869b1ab21a943468ef11df22df459f8d451bd631947978131082e3bdc351803b0b9a36ac3508baf1682399434783991e0d2ebe1c48bae9def1a942e68dc91d4a141c8b68cb9168234dc77b83ce9df31a6c77886ad041a445c3514f079e0e3a926ddcdbb0d353f068638b7b079d344e6748d130cfa3f025b8cb711df142ae7c4853b0a7e42aa84cc53f21313ac6357867d1d6140ae81586ab02863bc4815d02b18ce40147528d47207a1a4c1c89049200a40ac6338d47207a1a4c20786a4a07b1a6c815900501f21a94052869b207a38fa6a3ccdf0d5a3a9471e911b841a446a815d00519be3a9423b86ad2056351c741869b0d1243743498391081a32ac6a99129208e3d6469f83671b522d8c8468de721ee369c24086a51c3a334c61d8ca30b9a3e642c18f3e9d070294352903d22021ab435285cd2056351c8028cdf1d4a361434186931c3a0e448468e830d2e318c12386af026a327a741c693072211dc093812b203644e623b839b227140f635691130dee1abc81e8c62a0571a94815869b014a3a0c349840f1d4a0e448028cdf08ee3c1c846cc71211a36a2741c6ad200a1a9410686a320561a6c7b88cdf0a0e1a0c05286a50286173475284771b923a24880812d22263a0a815d0050d5a337c75284772056083488286a2a0573dc47528693081a0e448158c8718d60d2c6d480a5197d40166f586ad200a1a6412386af214619fc6e78ea51aae11dc35285cd082e34147d1862918aa193c697814322c53416682807322ca04c434b5165a14634140538ab7200a1a6435284170d2e37ac35682470d5e19fc752847721f645940968d9b18fe354c4e385cd1aae355469486a3228e19a411e8dc89a53232447d869310a237ac3568699048e1abc34b901f04963f1c6aa8d29162e00ec6ee814f029639dc7a583cf16e22d2c6608fd71616347c77990189a0b401434c8deb0d5a091c35790a30d4a1a5c7528477082e19fc6828d22975f2ebc1e74d23a00a1a646f586ad048e1abc85186a50d2e3a9423b8d551aae173469184170cfe092c11e81310dc237246e6913d207601d4027902b1ffe1a3c3498e391ffa3d845d78d411cde30fc5b786a31a6a00ec6ea50a39bd61ab48028699048e1abc7528d570d361a9433d814318aa04b434b4d239f12348a802d0050d4944fe75283911cee03cc34950059d4a11dc80280a50d061a6c20b8cdca00b3a946ab8d551bd617347528477200a08f489f90a30d361a1420b90e91f1635346ad86a0a1471ab4096869718c6428c62a8c56a07b397475281430d5611dc33d815b0d2e42ec3148c551902383c81e4ef7975e36fa780c0e71bed40462f38dc69d531a9428386810712397c7378e231962337c7504c0f891a105c6e94d3d8d46083469e50d19ca643446644f759eea1a9263bcd590981408e09d90229f4f1aac33d8fa697b32f646e04f8b9ee23e2a7dfc6a50a023efc68b4e39884e38e2707cdcf1c1d311e8a886ae9f7f2f042c7509586d642d4348868f07323a92688c5f50bf640e27c5cf891f15348e11d8d22a22705840ae8c629a0f3a940a386af0d2e391c35790bb0d2e18a42328dc91a0e0f048898d112129352634d840d1a913cbe79786a49903186c6404e9d984e3a7489c4f2fa2d61a6c20b8fa50d2e3a942328f2f0d46141c7df8d1b0b9a3b048b64fbf8b9a3efc7d28f2f0d46141c3568c470d5e32e45da8dd118ee3edc7448c0f1d5203747504ea9a2d61a6c3568fa5176a37447f0827918c61a5c7528ea9202240e473b868f188242240798ced009e14ec780818b0d413efe7d2916b1e5e1a8c283869b19721a5c7528fbf0b9a44147db8c0f1b8d3efe7df85cd1f4a45ac79786a30a0e1ab462386af1972318c77b912b1d4a1a5c6a6824704f22ed463284651ba23edc7ec841f1b7a2d040478d449fb300b4017912b0d5a1abc1238ea51b7e43dc5be8fd91b6e075c0e68093011e02547c48f6300ea03845a2806300ca3ab27dfcfa51e5e1a8c3568bb50b9a374463b8fbe9e5f173434b8ea508ca3e943568c470d5e09e46318bb5048e08340ec8d4516fa048477b8c651b92113c7974ef7a2d63e948238ea49f7f037406c8f169d531ab475284651d423aa41e786a3075a3efa623c5cd22d61a6c3568c470d2e3a942328fa50c5209e477b8c63048e2ed46e48e150d2e126420b90bb2151311e8b5869b0d2e12643148fa51d4a1194623861b0c3a3d242b39167225a3d442bc85cd18d2)))) (q (q (ReplayFast.packedGroup 6 0x3f841cc839107120e6c3478f17006e1a8c3528fb71b46365c357827d19d204b434b4ce99f461234674869916e633bc5b68f1296b3446c74d86a5082e1a943468dd0a237050c355911b0d4a050c355868916b2105c7558e2b02ea400c5ac90ef02861aac6e684170b9a3e7c3518fbd0d1e00dc78b8d591ba61a246158ccf02f61a5467a8e49079e2dec5dd90070aa615547278bd91d0e308a803ce2b222605d47cf86a30d1e00dc78b8d591ba61a248038e6d0d4200747f68c711f7e30ba7dece2b2226400c0a18b591ab205d47de8ccf02f61a546a882f31e19400e71581430d56105c2e68d591ba61a247f080d9200644440968696a007400c0bd8e4ea0070364715911316b230ac87781430d5637346ac84171ba617347cf86a31cda1a248018fe102ea431c1e78bbb16f62e1c84090c31e1e14042858ff51fe635d46e04b878b9a2e1c6cf4e6da2261a2480386a1093e39b45d18b9d0d5e163c2c88dad04fa39fc29c868f03a6440a6cfd1131c563efc63390070d421acc6cf82b1170239f43478f45169a00740658c79018e163c2c58d170d2a14e433682e90d5e34c413e8eae9f3f444c7158d591ba61a240ba85070aae430c2c78f9f195e2e8c87890c7079e2eec5bd8fbf188537368898e2b21de050c355868916b235640ba86a5082e374c2e68d851b9a1a8c2838fb70aae430c2c78bbd17823e7c6578ba3188643c47e04dcd9c5635643528dcd181e04b434b4dcd9c56050c3558d590d121a9420b8dcd1ee2374c34c8d990d5e12640968696a20738ac357868d220643946fc90690d4230342c74d698a0e35a2877d0ef02861aaa877c14321de105c35250efa1de333c8ae8e951e5e0a0c5ac8d59098204b434b813f1f463cd47f58bff222143be34286a4985730ac096869698572d6461586a3041a43bc0a186a50d56356420b8cfb0b9a42c434c8f8b188d43be5d281430d5530ae6158143174a1aaa615cc2b1c563e24877915902861aaa8accf891ab23cbc74a9159028637028acc28316b23cd47d191590d492d661b58e2a9e5f17343524bc99c562f245e58d7e9de3444c4274e2b8d22444e8898e2b1de21aac0988f2e9de3051c8894e2b9c561aac0a18ef09c5738ac5ac86930d5a3a9469d86a303b208346ab8d071a921a6a69dcd3b222e1a947158d071d4a186c5be86af0d2e126433e8c630c521ab479a90bb1c1d341e5be86af0cfa1a5c88984991a0d34ee69d91129c5704c48894d49827e444a5accb59222604fc6ac911316fa1abc6a48e2a96b31aac0a18ef0a2272df435791130d021a92889cea522261a6c5be86af0d4a105c5ac88c922261a6c6ac86a5082e45ac6a98851208e1a647e38f9b1c4e32ec4c88b7d0d5e405480f89c7162e1ab434b896920ce307c8158d6303a207646da9099156e1a8c669881d218239bc2f58eed0d2623ec5f98fd3196631b462e8ed511de23446c48d87198e3aec76e8e531cb625747638be112c225647698ed71cb2395c7718eb9223a41d45088a0d1ef604cc8118b0b129a32647eb4c1f8d4a444c34d8b7d0d5e3a9460f8c7d1d5242543514c7d98fa444c4e3869b0d4a105c8b59047132225a44648ea51ab2354c42886991f8e3e6c7138cbb176a3fc478488ef0d2e419c5b3881d1dda32cc46890d112c23ad472b8eb91db232fc60f8ebb1d8e3b5c58b8b7d1d822c2c7eb86ad1b0a31942e690150d5e407c87b8de9175e402473786a3148a07646ef90b500a21a3c4a691391d1e3a744ad8da30d4228646c18eb31a2e3dfc76e8dd7182616246ea8be111f628bc55b81831c9931f675291130d4a307c6328bb522d6173434d84171ab22df4357803100761a3c351839918fa39ba823c69b16fa1abc7528493208d3b06120916ba2263bc280ad1131de21ab435285bd22261a6c20b8b7d0d5e17e468b8db52056356466c86af0b06090480a4f7596fe3dd2889c6ad22260a04355812d22d531f65d790f6a227444c0a186aaa2271a94356902b03b21a8c8898693081e4302889c5cd0d5a050c75284772056076435180a516fa1abc75491131b9e04b434b8c6318fa3a2c30d8ec12202385c89590bb1b453b065be8ea5211f423c6e35113814a050c09685cd0d5a40ac6da8ea508ee2df4357869718c63a2c314861b1e6a337c6c28f75220244ac6704b7d8d5a3a943528b7d222609f40a186ab1d82346c81585cd08ee07646da86a30d0602948808e8922da32e466f85e71e6a372469b8dc71cf1346e09f8b7c9d831ab41238c63025a2df635286ad1d4a1a6c6ac868d1de22df46b181d103b2075c6da90990d463b042e6841722da32e468b8d1b1ffa2d6c6e782470d32318c7b28cdd1712307c8238dbb1f120d9c2498e3b1b823cf45e0861d17ba302469a8d3720d2325c5d783cf0c7639ec7ca8f4f17d615ba7fec6a50d363b0420b86ad16fa07643518ef10d1a36d47528d5919a617346388051009e1a3c1cc8ffd17b6429a5adc69b0d4a1a347528d590d5a2df46da81d90d463b0420b8ef10b9a45b468d8cd30bce337c860869319722d6c34b8c631e5e371c6c98f131d4239dc89f903916e232f25adc69b0d4a1a346ac841719ba1a6c5be86ad0d4a1a347528d591b6a07643518ec1082e3bc42e6916d1a36334c66f8cb903a2358c84c8b891f121ba47c590231e7a3c4c69a8d3718ca2f6a760c1311de2) (ReplayFast.packedGroup 6 0x43cc5d286ad04fa42ec72e8e55132235644b3907b1af63b1c76b86991fe214e429990011f36389c34b8c5b1e12257c75a8e571d723dec88d8f710c52386c5b6853b0d4214fc40e8283156e3f5c80f88fb1dba1a3c64f8e071b9e2fbc5f68651145e39cc6138c411c6a43d42268b731e5a33b440286a3148a43fc5b591709c6b11dc71a4e738d2e11dc7394c9f993e1a5a85dcd590d2e18a485d8e049dbb2d6409f8b5921e61ab413e8e55132235644b386991fe214e429990011f36389c34b8c5b11de23ec729895b1b063b745f08d7b1d8e3b5c784895f1d6a395c75c8f7b1c3622ec29d8283156e3f5c2e68ba51192423c4688cb120a23c0488e8c5d041a082c3518a4316bd3b7e5ac90f31dbe1aac356903704fa0a0c7eb85cd08ee2e946388eff19d2365c74d8d651a1a1a3c61e8bc51ab22db472a8f9b0d2e259c7d286991322389c70d8629225e456c35088bb19023dc483d911b085e10d47c490ab003a3d7c684813f1792434c46488fb206a23440c490511872447412d8c5c9dbf3b7c81b50619fc20e641c89060a06f2d6435585cd174a1ab481b8cdf041a37443518cb119de141c7118e3f1c4204b434b4e219e6a2d6487d8e230bf2388435585cd08ee18a470f8e47190234240578fef1e8242146d1ce5d22bd38fe79a8b5919621aac23b91011c7e397434b90bb0c52368a81bcb59206e1aac2e68477174a3a2c8708dff0d2e33a43148e1f225e320421a911b214a3f0c8a88e17027e3d7c8808dc69bff1aac5d290371d16173423b90e10d2e18a470f912f22b6391c640911b214a39d47e18e171bfe44042ba8d169f871a64251915ea1c304b45ac4e8b96b21aac2e684771ee23a2c0968696a06f1b945ac4dff96b21aac23b8629225e320488d90a522a239d46ff4edf82ee2d6262ecb5921e635ec47d86931fe231744af8edf1dae3ad472b8eb91ef63e6c7138c5b11de394c4ad8d831dba2f8470d86a10a7e20743568283156e1734357901f174a286481b90e11f8605cc09f8df71e02232484780e30836102c65380370d46290c65a4e1796b21aac23b8e5d02b6450470b8ce11b4732046d150f39e6a27225acc69b1e6b3cd434686a4a2e323248b850518d3226447f890509e6b3cd43568b5921e61aac7be86a49cab1abc6ac85610caa395434b4e1988da386287cce9b1ff53f4634a815d02c23f4434c90f90d2d40c65d286ad21e640c2740ccb11d263a0468b503182861a6a6b9cd730d35419e83390310d2d3c3e2ba857b0e7a3c3c8408d6f17de455a6b2cd971aca3fcc7285081a1023fca69ac6a50a121aac2e5853b1a6a3cf285ccb591d4d35666ac90b90d5a43cc097869a9ab304b434d8d590d5643bc20b86a4a1731a9485c86830d5542e685c812f0d3542e634686a49adf04b434d840d1ade1aac6ac90b89ba7374c3574d6f825e1a6c3568d6f21e5374e31285f91c0d395635784a31ca93e967d28dd3186216527ebc28104fa2c2c58b8fd69e031a4c1038f0096e72dcc74d8f2c9de323247784ccfa23643e25accb59199d3f466748fd11a2a421c6b24b6b96d62da46308d6ca0f7446c4a64e3f8dee38fa89bc697083a44dc83d4f7b9ef63dfc8918a0e9e8339740ad815d22821a5c7a08ce10d5e391c7588c269f0f3e1c71388bb20da23444788ecf1992449a7bec6851ef9333e35286ad0d1a43cc66786a51c221a4c356868d21e61aac75585cd081a3cd46ae85ed0bd21a54625812d0d2d3aae349840d0d4a1a3479a8eaa9c23384434686a49c231a4c70883910d2610347ac86a51ab23cd466c8e11176e38f46448e9720fd32262068f351d5538f630d86ab21e61ab25dbce11176e38f488d86931ab232247d1840d229a1aac3448c770722354c35285cd222239e28a6d14d21e61ab25dbc1470d561a4c2068f350d123aaa708d11b0d293fbe7f7869a9c3f1aac31785331e7d42062bd9080a03b398c34c50f39e6a43cc3498d5902864072879d11b0d2a2d6479a90f30d49329e6538e1f1e2d41fe83f8e109b9f373c356501d8d36103466c4bc9979204b434b4bc982861aac2e686831ab2103c5e4912f026a407434a4bc9881e446c7b881430d5617343418d590d2a186c30e83911b8e2f242f48f5f176e36346bf8ff30c5e3cf26c6cd590d5a050c35585cd07220f3c1d98dc70bd236343418e2b1cf6406c2fa83fb1ba2400c8a88ff51e9938ae2e683911b8e17a43418e1c976f305c70e4f5f97921aac34186af22b617cc68685331ebe41da778cef1176d43fe87f8e2a9aa7354c71551719c563bc48b84ee19c563bc4770506d9c563bc48365001a00238aa85ccd531c55389e7788e26996b3bc465a515fa2be38aa621cc431c55444e88990b8979b2f34715505fa0be38aa83bd0771c55420688990809feb3fd47154e459c8a38aa731ce631c5536868898da09aff35fc71550ef9aa638aa6b2cd651c55400e15d8e2a9e5b444c7964f1386d238aa5b6c5531c5533be2ab8e2a96e70b0c7154ce985ee38aa79ac36b1c553e8e1a18e2a9b2f0ba47154e9b85e638aa787d1131e1d31d61068c74a23704ec09a8ccf0d35374e140853b0d5535a68898d6896b32d6420b86a496b338ac5ac8d591ba61a925acc4b509662d6434a8137199d2d665ac911b1d3635646cb814302f6037c09686971f463cd48884d979cba2d6488d8e9b02ea)) (q (ReplayFast.packedGroup 5 0x5840ae8d7d0d322f3489b4e1f9e6a2d647f086a30a0e1aac5d285cd08ee387c71986ad206e1abc13e8fcb1e7e37046808f710c3a446c8528cdf0416388c749902f19de1a646b99141048e43ec6428d1299df3cd45ac86a319de333c7318d7f1fde3f446ca859717da3912852cf3516b218747b886ad04fa11dc852915122be39742298fef1962041c1e74fe19e6a2d643558ba50b9a11dc70f8e330d5a40dc357827d041a3f8487c8dc11ee218748528d991b463fba87ccf3516b21ab4106827d0a7214ec3508fef1cba057434c915f083a333c85290f89fc32d6435586ad041a38cc81b86af0b9a11dc5d28cb1020e0f3c7f0853b0d42393c6e48451089243e687c8f309c9f2d643558ba508ee173481b86af0d5a0834719810719620f3c7f08539075a387c13e8f710c36393c8528d991d021a648af850b0b06140420e84a11b4238627f0cb591c3e1aac356827d1e7e37042298f710c3a42946cc915e9c672d6435586ad206e1abc13e8e330b9a11dc5d28fe107120e6c1cc839121721a3c47d869712ce386c70f8fb70d46083463a803720c23d2c6588d350d42061400e8ffb17ca314c7938bf52072380447190f31b823dc430e90a51b3240747a650f3a1e623246718c07129a257c75a8ebb1da23b5c4778e5312b6360c7668eb91ef61aac3568ba51a6a1a8469e8ab715ee387c7e68b0b0a7e14e440e905f2002419c7138eed1f0e3bc45f08ee1223a403c6528b171c6d2fd65ac86ab0d5a173423b90b90d2e387c1cd827d17ea42241da862d204a416429c8f711c9e10b48528d9920a63ccc34c8b9f16f22f348898f4f1e5a160c7898b8317723d527dbcb590a0e1aac5d285cd08ee1ab481b86af21721a5c70f8fb71b82422430e86e516fd3ede5ac86ab0a72141c6778ba50b9a11dc35690370d5e42e434b8e1f073609f4372813f1f6e34445bf8bf5076a30242fe90251b4a3dc421a842d2202414c7998d8522da2e7c5bc915118861a645e68f2c96ff3cd45ac827d21721a5c7db83890b9a40e45bf8c171d123a4c8808d731b453ede5ac83890b9a11dc7db8e2322020efc5bf862d1b4940de5ac86ab0b9a11dc5d286ad206e0a0c13e8edf1a1a0e241cd8e5f22b63c5c3518cef0a0e45247ba8f551f4e18946338d691e5a15dc6e98bef1fe62e5409690d69e2f2d641cc868f07223f84356820d006e05cc78b515b96b2456c09686969eeb141c7ba4d0d96b234348ad812d0d2d34365ac8d0d223604b43558533179611dc83b86969a1b2d6435585391dbe1ab481b827d0b9a11dc5d28ff31a1a356434b8629225e320488d90bb081e39d468b8e1d0b060fbc78750bb96b2) (q (ReplayFast.packedGroup 2 0x40c45e48e330d252f265ac86a5027e2f22719c6a51c661a5c79a8ea69c673cd45ac8e330d561ab481b86af04fa173423b8fe10d46387c72e8ba51fde057434c841d026a3cc25d2cb590a0e2e946588107216e32e48084e5d9e6a2d64356827d0b9a11dc30d863f1cba3fbc6588107202242da72ecb591cba) (ReplayFast.packedGroup 0 0x16b240c488d869496b32d640a186aaa063))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000200000000100002000000000000010000000000001200000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000200000000100002000000000000010000000000001200000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000200000000100002000000000000010000000000001200000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 57, 60, 112, 169, 188, 225, 252] 0x1000000200000000100002000000000000010000000000001200000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
